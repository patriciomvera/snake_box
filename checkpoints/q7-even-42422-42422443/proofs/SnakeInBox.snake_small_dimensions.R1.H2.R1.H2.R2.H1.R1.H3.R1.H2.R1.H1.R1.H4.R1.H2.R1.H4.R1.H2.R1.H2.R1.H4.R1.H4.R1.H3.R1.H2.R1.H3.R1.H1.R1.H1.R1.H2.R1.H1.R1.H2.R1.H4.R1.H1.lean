import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s38886 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 8707854076080038838292) (lf 57349)) (node (lf 303139) (lf 927820693310210064) (lf 303139) (lf 303139)) (node (lf 1089988771729391762) (lf 109963242799148) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332403) (lf 129757338239032) (lf 8255332403) (lf 8255332403))) (node (node (lf 79174032212100) (lf 1135014318145765392) (lf 8707854084876131860516) (lf 79174032212100)) (node (lf 16040452267) (lf 10469212184) (lf 16040452267) (lf 16040452267)) (node (lf 104575551798932480008470554) (lf 113263389507662) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905708437720) (lf 1099008066416705644) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 9731956877) (lf 14631329882) (lf 891810588123512882) (lf 9731956877)) (node (lf 100617260679318) (lf 117658213859356) (lf 100617260679318) (lf 100617260679318)) (node (lf 876647) (lf 1004393985495842824) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 666609716033650700) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 927843788759089210) (lf 9003002010946742485066) (lf 1269787)) (node (lf 14497161352) (lf 138550143057966) (lf 14497161352) (lf 14497161352)) (node (lf 15906726091) (lf 1062972117538930708) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 6567779561946705330196) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1204363) (lf 3375481) (lf 765702101975515172) (lf 1204363)) (node (lf 125355399856260) (lf 113259361976336) (lf 125355399856260) (lf 125355399856260)) (node (lf 7852498965) (lf 119860458373164) (lf 7852498965) (lf 7852498965)) (node (lf 8389599349) (lf 1098987168514957382) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624270987) (lf 117660831105048) (lf 1098969576328593446) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 15033171992) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956933029609626) (lf 1008926176720978010) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 8707529810309797806088) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 13691805740) (lf 909835981346619448) (lf 14161240211)) (node (lf 12550824091) (lf 7600896313666168111132) (lf 12550824091) (lf 12550824091)) (node (lf 1990851) (lf 1004384090159480844) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 8707601870102859120652) (lf 3408145) (lf 3408145))) (node (node (lf 14698373275) (lf 131954818703472) (lf 8117540285406610391122) (lf 14698373275)) (node (lf 8634058124478226456770) (lf 123157516910646) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788191944845590572) (lf 972867685841567780) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3547567) (lf 9002758786880050085908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3441023) (lf 9002812838871671652388) (lf 303109)) (node (lf 1400875) (lf 918833289694183440) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 8855256909476329340980) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982748852) (lf 122610042732624) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 112709673787525) (lf 109964250284060) (lf 891806189405798442) (lf 112709673787525)) (node (lf 31339638579221) (lf 1080963973643681816) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103053766861) (lf 1008926176989413466) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599005) (lf 7969759126551875895304) (lf 16980599005) (lf 16980599005))) (node (node (lf 99516339626117) (lf 963877534318641198) (lf 972892974139195448) (lf 99516339626117)) (node (lf 16980025501) (lf 9150512887853136592924) (lf 16980025501) (lf 16980025501)) (node (lf 15906676901) (lf 1004421473555382284) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 801717703244398604) (lf 3522845) (lf 3522845))) (node (node (lf 14832345243) (lf 1008919579315667022) (lf 14832345243) (lf 14832345243)) (node (lf 44535523139655) (lf 14631370842) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 972868785353195558) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 8707664924895688933396) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208302727) (lf 819744752043212816) (lf 945846087204864036) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 981894679593959440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510288921) (lf 8043744285419708792884) (lf 6510288921) (lf 6510288921)) (node (lf 16577650871) (lf 1098993765584617535) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 13087653934) (lf 1098971775352045610) (lf 13892722831)) (node (lf 134702322573461) (lf 1080977167783411736) (lf 134702322573461) (lf 134702322573461)) (node (lf 778319) (lf 9298140915524447191126) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 972852292208951304) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 1008905283517022260) (lf 945864778902536262) (lf 14429642899)) (node (lf 127007486189767) (lf 13825065004) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642341) (lf 122605479067668) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326247) (lf 972854491232206860) (lf 3326247) (lf 3326247))) (node (node (lf 516111) (lf 1135026965952036954) (lf 516111) (lf 516111)) (node (lf 53331750412305) (lf 138552290541646) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 122607492333618) (lf 62129856913489) (lf 62129856913489)) (node (lf 3391835) (lf 945837291111841812) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3195245) (lf 9003074038853966594068) (lf 155655)) (node (lf 1351843) (lf 85771570872336) (lf 1351843) (lf 1351843)) (node (lf 761939) (lf 1080962874132037676) (lf 761939) (lf 761939)) (node (lf 16443662547) (lf 1004413780866187334) (lf 16443662547) (lf 16443662547))) (node (node (lf 109960827576454) (lf 1597464) (lf 9003074047650059616292) (lf 109960827576454)) (node (lf 131403384971431) (lf 112160655245336) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 131955087179888) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615731) (lf 630578718380752904) (lf 8389615731) (lf 8389615731))) (node (node (lf 1204243) (lf 16107462768) (lf 945853783786258482) (lf 1204243)) (node (lf 1107986125593821334) (lf 136349911810076) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892581) (lf 1004411577682149384) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 8707529812508821061644) (lf 3318163) (lf 3318163))) (node (node (lf 6107144219) (lf 1080971125435793466) (lf 1062964968028782672) (lf 6107144219)) (node (lf 1486246157188972619) (lf 13691682868) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16846250187) (lf 765702102982148132) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 7748371182666264117268) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3187075) (lf 765702103586127908) (lf 1597587)) (node (lf 56628540137479) (lf 131951059927056) (lf 56628540137479) (lf 56628540137479)) (node (lf 48934106587207) (lf 1080977167783411756) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329300533) (lf 1004418179181199434) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7453250302387237781643) (lf 136352529055768) (lf 1062940778772955174) (lf 7453250302387237781643)) (node (lf 102816619602099) (lf 98959536521240) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725987057755) (lf 1117015866312949856) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 738665109437841416) (lf 2072701) (lf 2072701))) (node (node (lf 15944596496403) (lf 119857706909740) (lf 108858631045176) (lf 15944596496403)) (node (lf 16845856923) (lf 1008916278163537948) (lf 16845856923) (lf 16845856923)) (node (lf 1876069) (lf 1004393985764278284) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 747674509326467084) (lf 3522833) (lf 3522833))) (node (node (lf 51129237020685) (lf 113263389466702) (lf 9003002015344788996178) (lf 51129237020685)) (node (lf 8634058124478159274122) (lf 13423296570) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091621) (lf 90166933577764) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293509) (lf 7748398204264028389396) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 117660831105059) (lf 945846087204667428) (lf 10000375941)) (node (lf 58827831877675) (lf 8264952072126085890064) (lf 58827831877675) (lf 58827831877675)) (node (lf 8191327264458147414166) (lf 981894682009878580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 129749620613200) (lf 8121147479) (lf 8121147479))) (node (node (lf 918813498284261508) (lf 963877533110681628) (lf 990885382684344362) (lf 918813498284261508)) (node (lf 64324987412501) (lf 119860189937688) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709890863261) (lf 1135030265090900064) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980484317) (lf 7969795155348894924808) (lf 16980484317) (lf 16980484317))) (node (node (lf 98966046916740) (lf 1135014320159031342) (lf 1098993765584617528) (lf 98966046916740)) (node (lf 516143) (lf 8855446047466539712540) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 122604942589964) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 909804095509299212) (lf 3473695) (lf 3473695))) (node (node (lf 14832345229) (lf 1135020366734786638) (lf 14832345229) (lf 14832345229)) (node (lf 100949364644900102929465358) (lf 16913072252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 1099000915765919782) (lf 16175194347) (lf 16175194347)) (node (lf 3211601) (lf 81369229623316) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208417415) (lf 109964250185744) (lf 1062939679261327396) (lf 11208417415)) (node (lf 59926403915789) (lf 1008918476381487120) (lf 59926403915789) (lf 59926403915789)) (node (lf 136904298930391) (lf 8855419039062914973748) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440295481) (lf 1062968266563772504) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892706439) (lf 13087719478) (lf 8707854088174666743850) (lf 13892706439)) (node (lf 134702322458773) (lf 1008926169741606936) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827023) (lf 9150593986731289870426) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 8707809033486695284744) (lf 1958111) (lf 1958111))) (node (node (lf 963870385950048390) (lf 878304194132918326) (lf 972886378143219782) (lf 963870385950048390)) (node (lf 127008023109831) (lf 16107044908) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361844068098150) (lf 1004413777510744084) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375405) (lf 1098955282677628940) (lf 3375405) (lf 3375405))) (node (node (lf 1826971) (lf 1135030262339436640) (lf 1826971) (lf 1826971)) (node (lf 1513262256791076880) (lf 138552827412566) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 111225898279995991999184976) (lf 1062972119552196658) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3375457) (lf 1062930883168305172) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 747687703466000420) (lf 1138821)) (node (lf 1351717) (lf 8264843985735028801552) (lf 1351717) (lf 1351717)) (node (lf 679957) (lf 113263120072748) (lf 679957) (lf 679957)) (node (lf 16846315731) (lf 1004418178912763974) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 107214463729688) (lf 801731996895559718) (lf 5033271307)) (node (lf 1433745) (lf 12080021528) (lf 1433745) (lf 1433745)) (node (lf 138003542139035) (lf 1008919579651211342) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255332411) (lf 8707493781512778776584) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570453523) (lf 16912769148) (lf 9002956961756329164850) (lf 5570453523)) (node (lf 66524279119897) (lf 6715425576528734748700) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 972852292678778888) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 6567779557548658819084) (lf 3211529) (lf 3211529))) (node (node (lf 10537361555) (lf 13691846851) (lf 1062968266563715152) (lf 10537361555)) (node (lf 12175328519692063694858) (lf 123157382692916) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1941613) (lf 891802892548751396) (lf 1941613) (lf 1941613)) (node (lf 3522871) (lf 8707601874500905631764) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 7305712384087305895972) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 112159850070032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 103367511432038939215052822) (lf 1117012562409111596) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028069) (lf 111057654505546) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 24740957921293) (lf 89620667007004) (lf 972868785957175334) (lf 24740957921293)) (node (lf 133603213631667) (lf 123151745122328) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 1135043458961997944) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227619420) (lf 7969732104954111623176) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 29139004497941) (lf 131954482479148) (lf 972888576092618808) (lf 29139004497941)) (node (lf 1532085) (lf 927853683893977116) (lf 1532085) (lf 1532085)) (node (lf 7047258149) (lf 891789698409218060) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 765688906225369100) (lf 3424537) (lf 3424537))) (node (node (lf 10478164982626875817996) (lf 123158994116704) (lf 990910672257384536) (lf 10478164982626875817996)) (node (lf 130306960629901) (lf 119859250413626) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167116) (lf 1004400584578973734) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3227975) (lf 9002776801278559600660) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 878287698908119056) (lf 1062939679261130788) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 900822189719633936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1777753) (lf 1135017069340753972) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 972892974609006674) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 1008913529384468508) (lf 891806190077001770) (lf 1171471)) (node (lf 64324987297813) (lf 138551887888408) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008927827197264028) (lf 8265105228598277226574) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1056879) (lf 909801896486043656) (lf 1056879) (lf 1056879))) (node (node (lf 1677910035) (lf 112162266964020) (lf 1098997064119550008) (lf 1677910035)) (node (lf 21744091140) (lf 9298239962830412316700) (lf 21744091140) (lf 21744091140)) (node (lf 6912794663) (lf 1099000914021089292) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 76972793724940) (lf 3195173) (lf 3195173))) (node (node (lf 270351) (lf 1008923977362178134) (lf 270351) (lf 270351)) (node (lf 131405532717199) (lf 15034056800) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 122606955659306) (lf 16040943823) (lf 16040943823)) (node (lf 3424597) (lf 81370840236052) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 963859940119330832) (lf 945846088681275428) (lf 1122313)) (node (lf 1351139264859242508) (lf 9150512881256066826256) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 136354476007638) (lf 981894682144096310) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528305946681) (lf 122610311299164) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 44531361898505) (lf 1638563) (lf 891810587452309554) (lf 44531361898505)) (node (lf 65424767508519) (lf 10469343260) (lf 65424767508519) (lf 65424767508519)) (node (lf 106390194929471084095537184) (lf 9150666047623862812768) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067553) (lf 9002983960264349253640) (lf 8658067553) (lf 8658067553))) (node (node (lf 48932092846101) (lf 963877534855512118) (lf 9003074066341757288518) (lf 48932092846101)) (node (lf 8486430125394151096454) (lf 13423198254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 1004418175557320724) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 8707836057283482812428) (lf 3359023) (lf 3359023))) (node (node (lf 122056126677134) (lf 1135043456478969976) (lf 122056126677134) (lf 122056126677134)) (node (lf 6107619411) (lf 138553095848026) (lf 6107619411) (lf 6107619411)) (node (lf 13577380161132323209296) (lf 122608834625592) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3490145) (lf 945837292588253204) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 9002758795676143108132) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 100065222246416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 958553) (lf 136352864600108) (lf 958553) (lf 958553)) (node (lf 2007157) (lf 1004423676470984774) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 13691543576) (lf 945847186716295206) (lf 10403029131)) (node (lf 16107552912) (lf 1671192) (lf 16107552912) (lf 16107552912)) (node (lf 138003407790235) (lf 981902379933450326) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 666607515399782408) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161191059) (lf 102265520603180) (lf 990889781536456754) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 8043591149838238384156) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892515) (lf 74773770788872) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 7748371178268217606156) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 119860190535770) (lf 1098999263142838352) (lf 12550627475)) (node (lf 120410282221707) (lf 13423263798) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930605) (lf 90166329475108) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473723) (lf 747678907372978196) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 7969795170742057713700) (lf 2483134469)) (node (lf 1035927981531652258) (lf 900815592649768976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 135804250415303) (lf 1135043453861691436) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513076) (lf 1099000918181838922) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 86321394720907) (lf 878300893853155356) (lf 9003074048749571244070) (lf 86321394720907)) (node (lf 8929061900174174208146) (lf 1008905279020367896) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8389369885) (lf 981902380201885782) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245805) (lf 747672308692598792) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29139004465157) (lf 878304193596047406) (lf 120952453726264) (lf 29139004465157)) (node (lf 16980074653) (lf 1135019266753396764) (lf 16980074653) (lf 16980074653)) (node (lf 958565) (lf 122604942393356) (lf 958565) (lf 958565)) (node (lf 3391773) (lf 7969759128750899150860) (lf 3391773) (lf 3391773))) (node (node (lf 10537361557) (lf 963883583041880142) (lf 9003074078436385194076) (lf 10537361557)) (node (lf 1062970472097464460) (lf 138550948364346) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135037413930598604) (lf 1004413778718703654) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3195211) (lf 7748434233061047418900) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764803079) (lf 89619861700624) (lf 8707755005684329529380) (lf 4764803079)) (node (lf 837765199679471754) (lf 9297996761853464100880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 66526963769431) (lf 1080976072835465268) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 115455701016658) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 360483) (lf 972870983906623530) (lf 5301985295)) (node (lf 12148170901) (lf 131955086458904) (lf 12148170901) (lf 12148170901)) (node (lf 1826911) (lf 9150666037728258162766) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 990866690986672136) (lf 1007711) (lf 1007711))) (node (node (lf 3691175955) (lf 963869287243235380) (lf 134148204068920) (lf 3691175955)) (node (lf 1468220762757849094) (lf 12214255660) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16577781927) (lf 765693306889125908) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 8707754992490189996044) (lf 3326245) (lf 3326245))) (node (node (lf 516123) (lf 1008926174237950042) (lf 516123) (lf 516123)) (node (lf 1071978770998050958) (lf 119860592590926) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 990885382885965866) (lf 16040714415) (lf 16040714415)) (node (lf 3424599) (lf 7748524305053594992660) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188963496839159814) (lf 1008895936393117712) (lf 972867686445547556) (lf 1188963496839159814)) (node (lf 11142328850567594852366) (lf 9298167898639304491024) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1794139) (lf 112163609329722) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445145505848) (lf 129749620686943) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10035389073414974177288) (lf 13825761358) (lf 990889780730855474) (lf 10035389073414974177288)) (node (lf 100617327796375) (lf 102265050841116) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101313244) (lf 122605479125012) (lf 15101313244) (lf 15101313244)) (node (lf 3162371) (lf 6051198665889813790732) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107210772) (lf 1080971125167358006) (lf 7969939306820854759498) (lf 84628054252200188107210772)) (node (lf 14497161414) (lf 119858445107246) (lf 14497161414) (lf 14497161414)) (node (lf 8255266859) (lf 1004423673115541524) (lf 8255266859) (lf 8255266859)) (node (lf 3522863) (lf 1098955282677825548) (lf 3522863) (lf 3522863))) (node (node (lf 2214797329) (lf 810727101253746704) (lf 2214797329) (lf 2214797329)) (node (lf 133605361377491) (lf 136355548954736) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 14965932088) (lf 1990771) (lf 1990771)) (node (lf 3195235) (lf 972858890352525332) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 9003001981259928535060) (lf 90117)) (node (lf 319523) (lf 1008885487810838544) (lf 319523) (lf 319523)) (node (lf 1089990970752647314) (lf 112162266054700) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 134148203995192) (lf 7718199347) (lf 7718199347))) (node (node (lf 900799099506311300) (lf 89620666875928) (lf 9003001990056021557284) (lf 900799099506311300)) (node (lf 11745419407) (lf 85764859985944) (lf 11745419407) (lf 11745419407)) (node (lf 104576584825608357357961242) (lf 117661436018774) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712122584) (lf 5460866824533992112136) (lf 16712122584) (lf 16712122584))) (node (node (lf 9731956873) (lf 15033172003) (lf 8117459203021131530290) (lf 9731956873)) (node (lf 135252212596902) (lf 119857237147676) (lf 135252212596902) (lf 135252212596902)) (node (lf 942183) (lf 1004396184519131144) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 7748299120674179547148) (lf 3260675) (lf 3260675))) (node (node (lf 1946378259) (lf 927848738104918074) (lf 9003074068540780544074) (lf 1946378259)) (node (lf 1663051) (lf 100067638165556) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1098959680724262932) (lf 15906726059) (lf 15906726059)) (node (lf 3375413) (lf 738671706507608084) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3424633) (lf 7748398213060121411620) (lf 1335435)) (node (lf 1026919682161262724) (lf 117657408552976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 958485) (lf 123158993305644) (lf 958485) (lf 958485)) (node (lf 68727597867061) (lf 1099000917913403462) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 119859854393368) (lf 891803991053746214) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 16107044888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 1117012567778066522) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 9002677715489687502856) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 113260637044780) (lf 108857020432440) (lf 14161436819)) (node (lf 16845856947) (lf 112163609083932) (lf 16845856947) (lf 16845856947)) (node (lf 1990819) (lf 738667311078342668) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 9002749775282748817420) (lf 3440913) (lf 3440913))) (node (node (lf 8043618171440365453450) (lf 136352865214584) (lf 972892975212986450) (lf 8043618171440365453450)) (node (lf 8043708269824413548682) (lf 131953610063926) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104396091627) (lf 1004421475165995044) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178821) (lf 6567806583544469602324) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 891802890870915108) (lf 9463472261)) (node (lf 32438747504683) (lf 7600869285471334072336) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804116164759) (lf 8264979113515059462196) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 120952655151184) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 112163273539612) (lf 909820588183715882) (lf 112710479126669)) (node (lf 64325255864371) (lf 13691846680) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733389981) (lf 1135026966556016730) (lf 121510733389981) (lf 121510733389981)) (node (lf 139104664527069) (lf 8707628889501600137224) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 810733704834072708) (lf 981891932828155950) (lf 990907372917112888) (lf 810733704834072708)) (node (lf 138550948823196) (lf 8265123215508996046876) (lf 138550948823196) (lf 138550948823196)) (node (lf 16443547813) (lf 990868890211549196) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 801717704855011340) (lf 3359007) (lf 3359007))) (node (node (lf 10537312397) (lf 1080977167783411747) (lf 10537312397) (lf 10537312397)) (node (lf 61028331806795) (lf 15034024032) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449960495) (lf 1004421475300212774) (lf 7449960495) (lf 7449960495)) (node (lf 3457359) (lf 9002812830075578630164) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355786375) (lf 878301992559493136) (lf 972867685371740196) (lf 13355786375)) (node (lf 24741897609229) (lf 1117002668415320080) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901657) (lf 8265105214304626065460) (lf 8120901657) (lf 8120901657)) (node (lf 9150697582724241866934) (lf 1099000918718709842) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 12080930868) (lf 9002956957358282653738) (lf 11745222795)) (node (lf 12148056213) (lf 981902372551442456) (lf 12148056213) (lf 12148056213)) (node (lf 1843423) (lf 9150593984532266614870) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 990866690986868744) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 1008913530995081268) (lf 1062958370958999622) (lf 12282159239)) (node (lf 113812943986823) (lf 14362001452) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044900) (lf 891794096455729172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 990868890010124300) (lf 3162411) (lf 3162411))) (node (node (lf 86441664369572614215221262) (lf 1080987068958376032) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62127843434513) (lf 123159664394326) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186217) (lf 1004411580500721714) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490139) (lf 972858889278717972) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3244397) (lf 6272640672762163413028) (lf 155659)) (node (lf 1368227) (lf 6641530507245635469328) (lf 1368227) (lf 1368227)) (node (lf 7852499027) (lf 1135006070465789996) (lf 7852499027) (lf 7852499027)) (node (lf 16443662515) (lf 108858027147334) (lf 16443662515) (lf 16443662515))) (node (node (lf 109960827576452) (lf 10939105304) (lf 765703199876530214) (lf 109960827576452)) (node (lf 131403384971407) (lf 1008892084880637976) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 136353133691000) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615723) (lf 630578719991365640) (lf 8389615723) (lf 8389615723))) (node (node (lf 1812111379) (lf 16107724912) (lf 1098976173398556722) (lf 1812111379)) (node (lf 31339772813337) (lf 138548935098396) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925349) (lf 909801897895477256) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 9002677717688710758412) (lf 3326211) (lf 3326211))) (node (node (lf 3959644179) (lf 1135009371618508858) (lf 1098993765584617552) (lf 3959644179)) (node (lf 1486237360290619402) (lf 113261777895476) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16846250155) (lf 1004396186398179364) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 7969732111551181389844) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 8707628904894762926116) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 136349106503696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 65426915254343) (lf 1008923970718318636) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 972888576562495562) (lf 8389566517) (lf 8389566517))) (node (node (lf 1155085) (lf 138551552344088) (lf 1098969576328790054) (lf 1155085)) (node (lf 100617462112403) (lf 13422133272) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332555816989) (lf 1135030264822464608) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 7305649318299359805448) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29138736029715) (lf 119859854393388) (lf 1062958370958917688) (lf 29138736029715)) (node (lf 138001260109995) (lf 1080973872201596956) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 765688908842614796) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 7969741114352389636108) (lf 3326229) (lf 3326229))) (node (node (lf 10477894764999764770828) (lf 117661435977814) (lf 1062964968028962898) (lf 10477894764999764770828)) (node (lf 130306960629963) (lf 13691732026) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057823949) (lf 1062972118612672548) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342661) (lf 7969759133148945661972) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 119859854393379) (lf 972867685371543588) (lf 11074117765)) (node (lf 32438747488267) (lf 8855247882485865283600) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798002144061571222) (lf 1008916279774150708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 134148203872319) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095555379338) (lf 981874339434151964) (lf 93465468141610) (lf 918820095555379338)) (node (lf 31339638464533) (lf 123158724870168) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103322218653) (lf 1117024662674407536) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 8117369107938839773192) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 810733704834072708) (lf 878301994975412276) (lf 990910671452045368) (lf 810733704834072708)) (node (lf 1630403) (lf 9150593952646429409308) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1062926485121916940) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 76971183112204) (lf 3490079) (lf 3490079))) (node (node (lf 990878240020267148) (lf 1135020368882270286) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 100949364644900102929432590) (lf 13826097230) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 122606955462698) (lf 16175194343) (lf 16175194343)) (node (lf 3244369) (lf 945837291111645204) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355901063) (lf 112163273441296) (lf 1098968476817162276) (lf 13355901063)) (node (lf 1351104630041640972) (lf 1080976070419546128) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 136903762043081) (lf 9298140896832749518900) (lf 136903762043081) (lf 136903762043081)) (node (lf 70926621122665) (lf 1062972122102333528) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892968591) (lf 12483584058) (lf 9003001993354556440618) (lf 13892968591)) (node (lf 1098977826827436180) (lf 1080987063388209176) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843297) (lf 9298167939321234718810) (lf 1843297) (lf 1843297)) (node (lf 137455464202462) (lf 9002956938666584981512) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 31337759301641) (lf 109964250497078) (lf 9002983994349209714758) (lf 31337759301641)) (node (lf 118211393151111) (lf 16643981356) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361844068098148) (lf 81370236452884) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391789) (lf 9002956940865608237068) (lf 3391789) (lf 3391789))) (node (node (lf 1237135) (lf 1135030264486920288) (lf 1237135) (lf 1237135)) (node (lf 1513271052884099088) (lf 123159932829786) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13577380161132323242088) (lf 1098976173398417458) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408225) (lf 1098959680724140052) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 7748380198661611896868) (lf 1204357)) (node (lf 10773348927599370608674) (lf 8855139796094808195088) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7852417045) (lf 117661166649388) (lf 7852417045) (lf 7852417045)) (node (lf 16846315699) (lf 972886377539240006) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033385995) (lf 107214597963800) (lf 9002812839971183280166) (lf 5033385995)) (node (lf 1974447) (lf 12214255640) (lf 1974447) (lf 1974447)) (node (lf 138003407855819) (lf 1080977173689270350) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266875) (lf 9002641686692668473352) (lf 8255266875) (lf 8255266875))) (node (node (lf 10134659219) (lf 16913031292) (lf 8117540267814424346674) (lf 10134659219)) (node (lf 11511308765289750364184) (lf 900818891990007836) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1925351) (lf 1004421473286946824) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 738667308461096972) (lf 3293449) (lf 3293449))) (node (node (lf 10537361547) (lf 113263120769102) (lf 1098997064119550032) (lf 10537361547)) (node (lf 120410416455883) (lf 131953475846196) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722712109) (lf 1004411579561197604) (lf 62129722712109) (lf 62129722712109)) (node (lf 3277113) (lf 9002749779680795328532) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 7453286336677250744356) (lf 2483101701)) (node (lf 100617059360903) (lf 927820693310373904) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311441748167) (lf 1080987063388209196) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028021) (lf 1062960569982378058) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9887580933094851559428) (lf 107212853051420) (lf 8707836071577133973542) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 136347495268376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389402717) (lf 1008919579919646798) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025499227553884) (lf 738665112659066888) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1946361877) (lf 138549404860460) (lf 111057654333496) (lf 1946361877)) (node (lf 1532061) (lf 963882480913006620) (lf 1532061) (lf 1532061)) (node (lf 7852630117) (lf 1004411577950584844) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 7305676342096147333132) (lf 3490073) (lf 3490073))) (node (node (lf 10478164980977407000588) (lf 131955087138928) (lf 9003002018643323879512) (lf 10478164980977407000588)) (node (lf 129757137707210) (lf 123157785346106) (lf 129757137707210) (lf 129757137707210)) (node (lf 1135039063399416036) (lf 122606687027238) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293511) (lf 801722101290909716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 9663963152) (lf 1098968476816965668) (lf 1006706695)) (node (lf 90068884532267569981440010) (lf 918836588229115920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510288983) (lf 963882482523619380) (lf 6510288983) (lf 6510288983)) (node (lf 16712130791) (lf 1004421478253002834) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 1080971123422527516) (lf 8707755008982864412714) (lf 1140973575)) (node (lf 11363716797751741530132) (lf 113263388508184) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1135030266232520860) (lf 8265123242996786741326) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 74772159856648) (lf 1056863) (lf 1056863))) (node (node (lf 1677910023) (lf 112163273736244) (lf 1062970465587003448) (lf 1677910023)) (node (lf 1630279) (lf 9298275991627431346204) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 738671709124853780) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 1062926485121597452) (lf 3227941) (lf 3227941))) (node (node (lf 778273) (lf 1080981571400237142) (lf 778273) (lf 778273)) (node (lf 131405532684431) (lf 16107798640) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 945849386612178986) (lf 16040943791) (lf 16040943791)) (node (lf 3539285) (lf 1062930883168108564) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13745036271623) (lf 963877532305375248) (lf 8707809048879858073636) (lf 13745036271623)) (node (lf 1433647) (lf 9298086833846011674640) (lf 1433647) (lf 1433647)) (node (lf 136354006221000) (lf 1008918478931623990) (lf 136354006221000) (lf 136354006221000)) (node (lf 66527500640313) (lf 1062970465587028060) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 44531361882121) (lf 1638595) (lf 909824986230226994) (lf 44531361882121)) (node (lf 65424633258023) (lf 95667980976156) (lf 65424633258023) (lf 65424633258023)) (node (lf 106390194929471084095471648) (lf 9298240000213807661152) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 9003001974662858768392) (lf 8658034801) (lf 8658034801))) (node (node (lf 31338296188937) (lf 981891933365026870) (lf 945866977925791818) (lf 31338296188937)) (node (lf 8486466154191170060422) (lf 13691633710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960523) (lf 972858889748545556) (lf 7449960523) (lf 7449960523)) (node (lf 3408175) (lf 8707854071681992327180) (lf 3408175) (lf 3408175))) (node (node (lf 2214830105) (lf 1135043458626453624) (lf 2214830105) (lf 2214830105)) (node (lf 7718232147) (lf 131956428636256) (lf 7718232147) (lf 7718232147)) (node (lf 13577380161132188991568) (lf 122609103093816) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3514795) (lf 8707809040083765051412) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 6567806592340562624548) (lf 1204359)) (node (lf 125906229436549) (lf 102264245534736) (lf 125906229436549) (lf 125906229436549)) (node (lf 729109) (lf 138551887888428) (lf 729109) (lf 729109)) (node (lf 68727597867123) (lf 108858631249990) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476770955) (lf 13691805720) (lf 972868784883171366) (lf 11476770955)) (node (lf 1466419) (lf 13825064984) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1008923977697722454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 666607517010395144) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013723795) (lf 13423108140) (lf 9003001997752602951730) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 8264952078723155656732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990891) (lf 1062972116733624328) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 7969732107153134878732) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 119860190797914) (lf 129749620686928) (lf 14698111123)) (node (lf 129207314800843) (lf 13691699254) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792429613) (lf 122606553006116) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506491) (lf 7748380189865518874644) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106501) (lf 3359103) (lf 8117369123332002562084) (lf 106501)) (node (lf 1035923583015338118) (lf 6715425569931664982032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311441649815) (lf 1008916279371497518) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982863540) (lf 115455096930384) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 112709673787531) (lf 878301993364799516) (lf 801734195918815274) (lf 112709673787531)) (node (lf 8929061901273685835922) (lf 1080962874132037656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709890977997) (lf 1008923977966157910) (lf 123709890977997) (lf 123709890977997)) (node (lf 139105067245789) (lf 7969741112153366380552) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3557007381) (lf 109964250431534) (lf 6979977272) (lf 3557007381)) (node (lf 1482909) (lf 8043708243428550230044) (lf 1482909) (lf 1482909)) (node (lf 7852564517) (lf 945832893937762316) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 8117333081340843999244) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230805) (lf 981897979403911246) (lf 1099008059235991656) (lf 121506572230805)) (node (lf 1062970472097464460) (lf 1671368) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135039063399366860) (lf 122606687223846) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3244363) (lf 7969795161945964691476) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4765048839) (lf 878297594512916496) (lf 9002902910864219226148) (lf 4765048839)) (node (lf 1053944579064422562) (lf 112163608985616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53332287348761) (lf 1135019268364009524) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 122609640210514) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 1335340) (lf 990885382684540970) (lf 9731956875)) (node (lf 16443154611) (lf 136353133035544) (lf 16443154611) (lf 16443154611)) (node (lf 794719) (lf 9298239990318203011150) (lf 794719) (lf 794719)) (node (lf 974943) (lf 74773770469384) (lf 974943) (lf 974943))) (node (node (lf 5838659603) (lf 963877534721294388) (lf 1099008059235991608) (lf 5838659603)) (node (lf 1468229558850871302) (lf 12482723884) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15503777959) (lf 1004396185324437524) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 9002902897670079692812) (lf 3162407) (lf 3162407))) (node (node (lf 778267) (lf 1008926176385433690) (lf 778267) (lf 778267)) (node (lf 1071978770998018190) (lf 123159127523406) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 1004423674591936554) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490135) (lf 9002902902068126203924) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188963496839159812) (lf 1008913528579162128) (lf 8707836070477622345764) (lf 1188963496839159812)) (node (lf 11142328850567594819598) (lf 9150666003643397701648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398278219) (lf 1008916280176803898) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 134148204068959) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10035389081661512728588) (lf 13826023502) (lf 97863514652722) (lf 10035389081661512728588)) (node (lf 135801968418983) (lf 13423050780) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101313240) (lf 630578720997998600) (lf 15101313240) (lf 15101313240)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252196339615170568) (lf 1135014320695902262) (lf 8117513259410799607882) (lf 84628054252196339615170568)) (node (lf 118760746303624) (lf 123156980039726) (lf 118760746303624) (lf 118760746303624)) (node (lf 7181262891) (lf 81370840555540) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 9003074034455920082956) (lf 3162419) (lf 3162419))) (node (node (lf 6509830169) (lf 819734300642705424) (lf 6509830169) (lf 6509830169)) (node (lf 120410953375891) (lf 138554572243056) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 122609640030264) (lf 7852679251) (lf 7852679251)) (node (lf 3309923) (lf 8707836061681529323540) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 1062930883168501780) (lf 286725)) (node (lf 352291) (lf 1080943082922508304) (lf 352291) (lf 352291)) (node (lf 8929206034056095482002) (lf 981883680853491756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 134155384815672) (lf 16577896691) (lf 16577896691))) (node (node (lf 900799099506311300) (lf 107212852920344) (lf 1062939679261524004) (lf 900799099506311300)) (node (lf 16040452263) (lf 810733698323546136) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357895706) (lf 119860459274330) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712106200) (lf 6051162634893771505672) (lf 16712106200) (lf 16712106200))) (node (node (lf 9731940489) (lf 15033720928) (lf 9002902918560800620594) (lf 9731940489)) (node (lf 135252212596886) (lf 123155772080156) (lf 135252212596886) (lf 135252212596886)) (node (lf 942187) (lf 1004400582565707784) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 7969660049559096819724) (lf 3285391) (lf 3285391))) (node (node (lf 1946378251) (lf 1008908582051905594) (lf 972892974139195472) (lf 1946378251)) (node (lf 58829979639883) (lf 102266661453876) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 1099000914557960212) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 7305649324896429572116) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3449251) (lf 7969759141945038684196) (lf 1597579)) (node (lf 1026919682161262724) (lf 119856431841296) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12544308438262711205908) (lf 131955086458924) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8121131109) (lf 111057050402890) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624369291) (lf 123156241842200) (lf 7969885243834116915238) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 16643981336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810525) (lf 1135026966287581274) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 6272631650169745866760) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 113262784528428) (lf 945864778902454328) (lf 7748434236364146507923)) (node (lf 12550758555) (lf 927851484870721564) (lf 12550758555) (lf 12550758555)) (node (lf 1597603) (lf 1004392886252634124) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 6272640659568023879692) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 138551888207996) (lf 9002984000946279481426) (lf 1286173)) (node (lf 8634004080183119200394) (lf 136351656640566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057873101) (lf 990882084351082532) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195205) (lf 765693304271880212) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 909817289648832548) (lf 10000343173)) (node (lf 25841543503883) (lf 7896017190651223769104) (lf 25841543503883) (lf 25841543503883)) (node (lf 135804116066455) (lf 112163609280564) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147507) (lf 122610311200848) (lf 8121147507) (lf 8121147507))) (node (node (lf 112710479093893) (lf 927831143905607708) (lf 93463857528874) (lf 112710479093893)) (node (lf 29140480991253) (lf 113263120072728) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103053766813) (lf 1080987069562355808) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549869) (lf 801715505831755784) (lf 16980549869) (lf 16980549869))) (node (node (lf 85771907383428) (lf 1008913530592428078) (lf 115455700910136) (lf 85771907383428)) (node (lf 516155) (lf 8855419025868775440412) (lf 516155) (lf 516155)) (node (lf 134156258156708) (lf 1004423672578670604) (lf 134156258156708) (lf 134156258156708)) (node (lf 3408159) (lf 9002812825677532119052) (lf 3408159) (lf 3408159))) (node (node (lf 121506572181645) (lf 1080977173353726030) (lf 121506572181645) (lf 121506572181645)) (node (lf 61028331806791) (lf 16107765872) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449927727) (lf 1004423674323501094) (lf 7449927727) (lf 7449927727)) (node (lf 3490127) (lf 891794094777892884) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 837759150552727568) (lf 990882084149657636) (lf 11208351879)) (node (lf 59926403964965) (lf 1135017066924834832) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526963769369) (lf 8855401024664405458996) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 990910671653404760) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 13087703092) (lf 8117540263416377835562) (lf 13892706443)) (node (lf 16443154597) (lf 1008923970718318616) (lf 16443154597) (lf 16443154597)) (node (lf 1827035) (lf 9298167937122211463254) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 1062924286098538504) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 1135006073083625524) (lf 1098987168514834502) (lf 14429642887)) (node (lf 127008023060679) (lf 14630469676) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551800420) (lf 1004411578487455764) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195179) (lf 76972793921548) (lf 3195179) (lf 3195179))) (node (node (lf 1269911) (lf 1117015863829921888) (lf 1269911) (lf 1269911)) (node (lf 62128917192721) (lf 131955757547606) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 97862910869554) (lf 62129722695761) (lf 62129722695761)) (node (lf 3539291) (lf 990873288056635412) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 9518673074317735018500) (lf 3309933) (lf 6567788577942053109796) (lf 9518673074317735018500)) (node (lf 1400995) (lf 7600761199080276983824) (lf 1400995) (lf 1400995)) (node (lf 6241804309) (lf 109963645501484) (lf 6241804309) (lf 6241804309)) (node (lf 16577880275) (lf 122608834707526) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 13086588952) (lf 765703201487142950) (lf 1138699)) (node (lf 131403384938639) (lf 360472) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 138552156946556) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 7969624018563054534664) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 16644333688) (lf 8117513246216660074546) (lf 3422724115)) (node (lf 66524279136309) (lf 810733698323677212) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990885) (lf 945830694914506760) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 6125057699778824273932) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 1135014320964337722) (lf 990910671452045392) (lf 6107389979)) (node (lf 1486246156383641610) (lf 117659824472116) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 15772246187) (lf 1004400584444756004) (lf 15772246187) (lf 15772246187)) (node (lf 3473719) (lf 8117306064141126238228) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1089541) (lf 3375485) (lf 9002776810074652622884) (lf 1089541)) (node (lf 10847144912193109418018) (lf 138548129792016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 65426781003847) (lf 1117010363385823276) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028083) (lf 990902975072010314) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944059559947) (lf 10940022812) (lf 9002956955159259398182) (lf 15944059559947)) (node (lf 133602945179827) (lf 13690568728) (lf 133602945179827) (lf 133602945179827)) (node (lf 8389369947) (lf 1117024662405972080) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 738665111048454152) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29139004465171) (lf 123156241842220) (lf 1098987168514752568) (lf 29139004465171)) (node (lf 138001260109979) (lf 1117002669220626460) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852597349) (lf 1004396184787566604) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 8707610877302113878028) (lf 3375385) (lf 3375385))) (node (node (lf 85837127537679366701088780) (lf 119860459233370) (lf 1098993765584797778) (lf 85837127537679366701088780)) (node (lf 121509793849485) (lf 113262180548666) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 1098968476817285156) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162439) (lf 8117333085738890510356) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 107212047581200) (lf 990882084149461028) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 9297969740255699828752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9076798002144061472918) (lf 1080973873812209716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 134148203995216) (lf 7986798647) (lf 7986798647))) (node (node (lf 918820095354028164) (lf 981891931620196380) (lf 1062942977796014122) (lf 918820095354028164)) (node (lf 64325255864357) (lf 131954818023448) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103053652125) (lf 1135043459230433400) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056891) (lf 9002812823478508863496) (lf 1056891) (lf 1056891))) (node (node (lf 98966516703364) (lf 837768497676632116) (lf 118754235842616) (lf 98966516703364)) (node (lf 1663171) (lf 9298167905236374257692) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 1062972117002059788) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 972854491232010252) (lf 3522847) (lf 3522847))) (node (node (lf 270363) (lf 981902379597906006) (lf 270363) (lf 270363)) (node (lf 131405532717255) (lf 14362968150) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 891806191083634730) (lf 16175194319) (lf 16175194319)) (node (lf 3342673) (lf 972858889278521364) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13356032135) (lf 927831143100301328) (lf 7969939285930133831716) (lf 13356032135)) (node (lf 1351139264859291684) (lf 1117004867438575632) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 136904298930377) (lf 8855446060660679245876) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528306077785) (lf 1099000919121363032) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7600842263877932630150) (lf 13087752250) (lf 1062942977796407338) (lf 7600842263877932630150)) (node (lf 1499191) (lf 1117015860944044056) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095537232) (lf 9150666044325327929434) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067577) (lf 972852293282758664) (lf 8658067577) (lf 8658067577))) (node (node (lf 31337759285257) (lf 112163273752630) (lf 9003002008747719229510) (lf 31337759285257)) (node (lf 8486466157489772093634) (lf 16912449580) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 122605479264276) (lf 1925227) (lf 1925227)) (node (lf 3457325) (lf 8117540246923703418892) (lf 3457325) (lf 3457325))) (node (node (lf 1826967) (lf 1117024662070427760) (lf 1826967) (lf 1826967)) (node (lf 1513271053890756624) (lf 131956025983066) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13577312605488510992464) (lf 1098976173398679602) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3440993) (lf 7969939277134040809492) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 7969741127546529169444) (lf 1335429)) (node (lf 10773348923200854310916) (lf 9664036880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 761945) (lf 119860189937708) (lf 761945) (lf 761945)) (node (lf 16309182643) (lf 1004421477447696454) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 107214866432024) (lf 891803990382542886) (lf 5033517067)) (node (lf 16174669969) (lf 12482723864) (lf 16174669969) (lf 16174669969)) (node (lf 120410684874907) (lf 1117005970708299854) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 6051198663690790535176) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403094675) (lf 98966985670700) (lf 972875383026942002) (lf 10403094675)) (node (lf 1531963) (lf 7600869292068403839004) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 990866691188293640) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 7305649320498383061004) (lf 3326217) (lf 3326217))) (node (node (lf 12550643867) (lf 113263121031246) (lf 120953259130960) (lf 12550643867)) (node (lf 129206509478091) (lf 136351522422836) (lf 129206509478091) (lf 129206509478091)) (node (lf 68726792478765) (lf 909817291058266148) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359035) (lf 6567788569145960087572) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73733) (lf 3473789) (lf 801730898994544676) (lf 73733)) (node (lf 127005875364007) (lf 1008885487811002384) (lf 127005875364007) (lf 127005875364007)) (node (lf 135804250415315) (lf 1117015860944044076) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641205941) (lf 1062972121162809418) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9887652990688889487364) (lf 878297595318222876) (lf 9002983976757023670310) (lf 9887652990688889487364)) (node (lf 8929061901273753084066) (lf 112162266054680) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510321693) (lf 1080977173957705806) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 8707601867903835865096) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 29138736029701) (lf 138551552344108) (lf 1062960569982206008) (lf 29138736029701)) (node (lf 2072763) (lf 1008918477186793500) (lf 2072763) (lf 2072763)) (node (lf 893029) (lf 909804096918732812) (lf 893029) (lf 893029)) (node (lf 3244315) (lf 765688907835981836) (lf 3244315) (lf 3244315))) (node (node (lf 10478164982626875768844) (lf 136353133387896) (lf 1098997064119681112) (lf 10478164982626875768844)) (node (lf 120960038027404) (lf 131953878499386) (lf 120960038027404) (lf 120960038027404)) (node (lf 1080994218402152652) (lf 891803992060379174) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3342663) (lf 7305712375291212873748) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 10939924496) (lf 891802891542118436) (lf 1543577607)) (node (lf 102816082649227) (lf 7600896307069098344464) (lf 102816082649227) (lf 102816082649227)) (node (lf 8120901719) (lf 981896881033134132) (lf 8120901719) (lf 8120901719)) (node (lf 16712130775) (lf 990907373118521426) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 1134996726765027356) (lf 9002920928561263624234) (lf 3154255887)) (node (lf 11363716796102272647188) (lf 117661435084824) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1135028616763637916) (lf 9150593980134220103758) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007735) (lf 945830694041878536) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 927840490224205876) (lf 1098999263142838328) (lf 3691192343)) (node (lf 56630687948871) (lf 11677319212) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 1004392886789505044) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 1098955282677432332) (lf 3260709) (lf 3260709))) (node (node (lf 221207) (lf 1117010368419266646) (lf 221207) (lf 221207)) (node (lf 1071978770998051014) (lf 16644669560) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 1004418177033715754) (lf 16040911055) (lf 16040911055)) (node (lf 3359063) (lf 1098959680723943444) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188959098322862084) (lf 981874338628845584) (lf 9002956954059747770404) (lf 1188959098322862084)) (node (lf 61026049810471) (lf 8265123208911926280208) (lf 61026049810471) (lf 61026049810471)) (node (lf 1117015867454570696) (lf 8265123229802647207990) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113643749955258445950943320) (lf 1062972122370768988) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 44532435656713) (lf 1671331) (lf 97861904039986) (lf 44532435656713)) (node (lf 93696104730989123407855638) (lf 98966515908636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471083827036192) (lf 9298276029010826690656) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034785) (lf 1062924286098735112) (lf 8658034785) (lf 8658034785))) (node (node (lf 48932092846089) (lf 1008906383028650038) (lf 111057654382666) (lf 48932092846089)) (node (lf 8486466157489704943750) (lf 113261375242286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 1004421474092253204) (lf 7449960491) (lf 7449960491)) (node (lf 3457327) (lf 9003001976861882023948) (lf 3457327) (lf 3457327))) (node (node (lf 2214830097) (lf 702640708586242064) (lf 2214830097) (lf 2214830097)) (node (lf 7718264915) (lf 136354475212896) (lf 7718264915) (lf 7718264915)) (node (lf 16175194349) (lf 5369225272) (lf 16175194349) (lf 16175194349)) (node (lf 3539297) (lf 9002956945263654748180) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 765702100364902436) (lf 1335431)) (node (lf 98967120789636) (lf 13422952464) (lf 98967120789636) (lf 98967120789636)) (node (lf 958557) (lf 113263388508204) (lf 958557) (lf 958557)) (node (lf 8121131123) (lf 1062958370959122502) (lf 8121131123) (lf 8121131123))) (node (node (lf 13624254603) (lf 113262784528408) (lf 91266444886054) (lf 13624254603)) (node (lf 32439284441139) (lf 14362001432) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191345281055680184474) (lf 1080981571735781462) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 7748299118475156291592) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161207443) (lf 13423370284) (lf 1098976173398753330) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 8855247889082935050268) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925315) (lf 1098953083654496264) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 8117306059743079727116) (lf 3326221) (lf 3326221))) (node (node (lf 12550627467) (lf 123158725419104) (lf 134148204068944) (lf 12550627467)) (node (lf 120410416439435) (lf 113261912113206) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 945846088077295652) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522875) (lf 8117315071340380995604) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 801730900605157412) (lf 2483200005)) (node (lf 1035927981061849222) (lf 6862999522521609830416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804250415255) (lf 1135017068938100782) (lf 135804250415255) (lf 135804250415255)) (node (lf 1117027414004498612) (lf 122609640030288) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 112710479093899) (lf 837759151358033948) (lf 801734197529428010) (lf 112710479093899)) (node (lf 1482805) (lf 1135006070465789976) (lf 1482805) (lf 1482805)) (node (lf 139103322218715) (lf 1117010369023246422) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599029) (lf 765686707202113544) (lf 16980599029) (lf 16980599029))) (node (node (lf 83417800140907063963435012) (lf 112163273687086) (lf 129749620490296) (lf 83417800140907063963435012)) (node (lf 2072757) (lf 8265069172313467502620) (lf 2072757) (lf 2072757)) (node (lf 827429) (lf 1004418175020449804) (lf 827429) (lf 827429)) (node (lf 3473693) (lf 765688909446594572) (lf 3473693) (lf 3473693))) (node (node (lf 10537361549) (lf 981897981551394894) (lf 10537361549) (lf 10537361549)) (node (lf 129757137707148) (lf 13826064462) (lf 129757137707148) (lf 129757137707148)) (node (lf 1957999) (lf 945847187588923430) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 8117369114535909539860) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9597689991) (lf 810737552788455440) (lf 909817290051633188) (lf 9597689991)) (node (lf 1053937981793255562) (lf 927851484065415184) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526426882073) (lf 8265069185507607035956) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 1062964968028889170) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 1597484) (lf 93465468338218) (lf 9731956871)) (node (lf 99517816152213) (lf 138552156323864) (lf 99517816152213) (lf 99517816152213)) (node (lf 778331) (lf 8265123247394833252438) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 1062924286098341896) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 981883685752750132) (lf 7748542346939895201862) (lf 5838921751)) (node (lf 1468229559387742214) (lf 1638444) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1108016365720617126) (lf 1004400583371014164) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211559) (lf 7748542315054057996300) (lf 3211559) (lf 3211559))) (node (node (lf 188431) (lf 1080983770423492698) (lf 188431) (lf 188431)) (node (lf 8781650092016033906830) (lf 131955220676686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 1062972119015325738) (lf 1974385) (lf 1974385)) (node (lf 3539287) (lf 7748542319452104507412) (lf 3539287) (lf 3539287)))) (node (node (node (lf 110510650499207) (lf 1080971122617221136) (lf 9002983975657512042532) (lf 110510650499207)) (node (lf 11745452199) (lf 9298239956233342550032) (lf 11745452199) (lf 11745452199)) (node (lf 67626072694859) (lf 9150666026733141884986) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905708437720) (lf 134155384815720) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10035389081661512728584) (lf 14362632278) (lf 1062947375842525234) (lf 10035389081661512728584)) (node (lf 135801968418967) (lf 13691486236) (lf 135801968418967) (lf 135801968418967)) (node (lf 843877) (lf 1004384089891045384) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 6567707499954620760076) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210760) (lf 109964250529850) (lf 9002956974950468698186) (lf 84628054252200188107210760)) (node (lf 13490503816) (lf 131953073193006) (lf 13490503816) (lf 13490503816)) (node (lf 16040960235) (lf 122605479460884) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 6125057704176870785044) (lf 3277107) (lf 3277107))) (node (node (lf 6509830161) (lf 109960826650640) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113218) (lf 138555109113976) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 122610042732600) (lf 7852679219) (lf 7852679219)) (node (lf 3342691) (lf 9002983966861419020308) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90119) (lf 3178861) (lf 1098959680724336660) (lf 90119)) (node (lf 417827) (lf 1116971880478343184) (lf 417827) (lf 417827)) (node (lf 729171) (lf 1008905279020367916) (lf 729171) (lf 729171)) (node (lf 16846332147) (lf 909835982755938374) (lf 16846332147) (lf 16846332147))) (node (node (lf 109960357789828) (lf 1335320) (lf 1098968476817358884) (lf 109960357789828)) (node (lf 96218744414351) (lf 109961631989784) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 123158994157664) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 6272523563778688778248) (lf 2056315) (lf 2056315))) (node (node (lf 79724123619464) (lf 15033983072) (lf 9002920932959310135346) (lf 79724123619464)) (node (lf 135252212498582) (lf 131951865233436) (lf 135252212498582) (lf 135252212498582)) (node (lf 13060808272824844976162) (lf 122604673761288) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3293443) (lf 8117234002149041668108) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 1008913531397734458) (lf 990907372917112912) (lf 3959660571)) (node (lf 50033081278475) (lf 13423247412) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 1004393987374891044) (lf 16040943787) (lf 16040943787)) (node (lf 3522869) (lf 738671708118220820) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3506553) (lf 8117333094534983532580) (lf 1335443)) (node (lf 1368103) (lf 123154966773776) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 1008919572671741996) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 945866978798223434) (lf 8121131061) (lf 8121131061))) (node (node (lf 13624500363) (lf 123158389325848) (lf 91266445082662) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 16912449560) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6510321755) (lf 1080987069293920352) (lf 6510321755) (lf 6510321755)) (node (lf 9298289549712696230074) (lf 6567779555349635563528) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 117660831105068) (lf 972886377069330488) (lf 1220629)) (node (lf 16845856939) (lf 981894680399265820) (lf 16845856939) (lf 16845856939)) (node (lf 8929278100447367282850) (lf 747674510333100044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 747674507715854348) (lf 3490065) (lf 3490065))) (node (node (lf 51129237069837) (lf 113263389204558) (lf 990907373722501202) (lf 51129237069837)) (node (lf 8634058123378647646346) (lf 138550679928886) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127639757) (lf 1004423674189283364) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227973) (lf 765693305882492948) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 90165322645540) (lf 11074084997)) (node (lf 58827026571307) (lf 8043591143241168617488) (lf 58827026571307) (lf 58827026571307)) (node (lf 9076798002144061571270) (lf 927851486481334324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 6980100176) (lf 8121147495) (lf 8121147495))) (node (node (lf 702640716170477700) (lf 927848736091652124) (lf 972870983906426922) (lf 702640716170477700)) (node (lf 64324987412517) (lf 117661166649368) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103322218701) (lf 1117015866581385312) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980549853) (lf 7748434226463977652232) (lf 16980549853) (lf 16980549853))) (node (node (lf 98966516703378) (lf 1080971124630487086) (lf 1062964968028782648) (lf 98966516703378)) (node (lf 516151) (lf 9298140883638609985564) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 76972794044428) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 891789696731381772) (lf 3440927) (lf 3440927))) (node (node (lf 14832345237) (lf 1117005968225271886) (lf 14832345237) (lf 14832345237)) (node (lf 61028197556295) (lf 16644636792) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 1062972118746890278) (lf 7449731119) (lf 7449731119)) (node (lf 3178833) (lf 909808493555810324) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355835527) (lf 878304191582781456) (lf 90166933454884) (lf 13355835527)) (node (lf 59926403964941) (lf 927853683088670736) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709622509769) (lf 8265123228703135580212) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440393833) (lf 118754235899992) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745222791) (lf 12215148598) (lf 8707836073776157229098) (lf 11745222791)) (node (lf 16443154581) (lf 1117010363385823256) (lf 16443154581) (lf 16443154581)) (node (lf 1827031) (lf 9150666042126304673878) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 1098953083654373384) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 1135014320561684532) (lf 9002956972751445442630) (lf 14429905047)) (node (lf 118210990497927) (lf 15033172012) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361843598311524) (lf 909808494965243924) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309867) (lf 1062926485121794060) (lf 3309867) (lf 3309867))) (node (node (lf 1269903) (lf 1117015865977405536) (lf 1269903) (lf 1269903)) (node (lf 1513271053890756686) (lf 136353804124246) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084153425) (lf 1004423675128807474) (lf 70926084153425) (lf 70926084153425)) (node (lf 3318163) (lf 81370840432660) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 747687701855387684) (lf 1106053)) (node (lf 1466531) (lf 8043483056850111528976) (lf 1466531) (lf 1466531)) (node (lf 958547) (lf 13691846700) (lf 958547) (lf 958547)) (node (lf 16577880243) (lf 945864779774967878) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 107214061027352) (lf 8707628905994274553894) (lf 2885787659)) (node (lf 1071952929991475342) (lf 11677319192) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510733373595) (lf 981897981886939214) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 8117197971152999383048) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 16644595832) (lf 945853785262669874) (lf 5570207763)) (node (lf 66524279136281) (lf 900815593455075356) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 1004418174752014344) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 6272631652368769122316) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957988797898440714) (lf 13691846819) (lf 118754235842640) (lf 85232590957988797898440714)) (node (lf 1486246157188947978) (lf 119858847760436) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 9224444023324234301610) (lf 122606552809508) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506487) (lf 738671709728833556) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3391869) (lf 801730897383931940) (lf 872488965)) (node (lf 10847144907794593103878) (lf 810727101253910544) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038939215151126) (lf 1008926169741606956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641320629) (lf 1004423676739420234) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15944059559941) (lf 13087506460) (lf 8117540261217354580006) (lf 15944059559941)) (node (lf 102816619585683) (lf 117653515894808) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241869853) (lf 1135039060915486832) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227619436) (lf 7748371176069194350600) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 15944596496389) (lf 123158389325868) (lf 111056043720760) (lf 15944596496389)) (node (lf 1126002723126591642) (lf 1135017067730141212) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 860261) (lf 122604942196748) (lf 860261) (lf 860261)) (node (lf 3408153) (lf 9002758782482003574796) (lf 3408153) (lf 3408153))) (node (node (lf 10478164982626875818004) (lf 123158993854560) (lf 9003074072938827055186) (lf 10478164982626875818004)) (node (lf 130305886871693) (lf 117660227125306) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 1099000915631702052) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211591) (lf 8707628896098669903892) (lf 3211591) (lf 3211591)))) (node (node (node (lf 738671712145571973) (lf 734172510832263184) (lf 90166933258276) (lf 738671712145571973)) (node (lf 90068884478223274941366282) (lf 9150404794865009737744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798001593970114710) (lf 1117002670831239220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 134155384815696) (lf 7986667575) (lf 7986667575))) (node (node (lf 918820095555379332) (lf 1008895937198424092) (lf 1098971775351849002) (lf 918820095555379332)) (node (lf 64325255864341) (lf 136352864600088) (lf 64325255864341) (lf 64325255864341)) (node (lf 1135030266232520908) (lf 8043744299713359953998) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1056887) (lf 891787497708126216) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 109963243708468) (lf 1062968266563715128) (lf 1237015)) (node (lf 1728707) (lf 9150666010240467468316) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 1098955282677751820) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 990868890009927692) (lf 3178789) (lf 3178789))) (node (node (lf 270359) (lf 1008923975214694486) (lf 270359) (lf 270359)) (node (lf 113813078204559) (lf 14631403610) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 1004411579963850794) (lf 16175194287) (lf 16175194287)) (node (lf 3293523) (lf 990873288056438804) (lf 3293523) (lf 3293523)))) (node (node (node (lf 7305658333200028598407) (lf 927848735286345744) (lf 8117513238520078680100) (lf 7305658333200028598407)) (node (lf 1351139264859291660) (lf 1135019265948090384) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 123159866687688) (lf 963880283634581558) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528306077753) (lf 120953259155548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 1638435) (lf 9003074050948594499626) (lf 1187857)) (node (lf 31339772796967) (lf 1117024657037197336) (lf 31339772796967) (lf 31339772796967)) (node (lf 106389051217826615441096736) (lf 9298276025712291807322) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658067569) (lf 8707836055084459556872) (lf 8658067569) (lf 8658067569))) (node (node (lf 48929945329673) (lf 927848737836482614) (lf 1098987168515031110) (lf 48929945329673)) (node (lf 7896134315035445444742) (lf 98967723868206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 945837291984273428) (lf 7315742795) (lf 7315742795)) (node (lf 3506477) (lf 972854492306014220) (lf 3506477) (lf 3506477))) (node (node (lf 1826959) (lf 1135039060579942512) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 136354072559706) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242064) (lf 1099000916571226162) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3473761) (lf 8117513229723985657876) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 8707610890496253411364) (lf 1597573)) (node (lf 10773348927598900822020) (lf 98965710602256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6241853461) (lf 131954818023468) (lf 6241853461) (lf 6241853461)) (node (lf 9224480056519836713138) (lf 990900776048754758) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 13423370264) (lf 91264834273318) (lf 9597722763)) (node (lf 1974417) (lf 1638424) (lf 1974417) (lf 1974417)) (node (lf 138003407855771) (lf 1135020369217814606) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 6272559592575707807752) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013707411) (lf 107214463729708) (lf 9002983983354093436978) (lf 12013707411)) (node (lf 11584834533905444192282) (lf 7896017197248293535772) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892547) (lf 1004423672310235144) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 738667310071709708) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 117661167542358) (lf 1062970465587003472) (lf 14698127515)) (node (lf 113813212455051) (lf 138550545711156) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722662957) (lf 1004413778584485924) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391803) (lf 747678905762365460) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 7748434241857140441124) (lf 1409392645)) (node (lf 819750800901554310) (lf 1080943082922672144) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311441748119) (lf 1135030259721961516) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982863588) (lf 1098989367538040895) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887652997285959254020) (lf 810737553593761820) (lf 1098969576328986662) (lf 9887652997285959254020)) (node (lf 8929043885775664726162) (lf 981883680853491736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725987057693) (lf 1135020369486250062) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025498824900700) (lf 9002749773083725561864) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3556974613) (lf 878301994572759086) (lf 118753162035256) (lf 3556974613)) (node (lf 12550840477) (lf 1117004868243882012) (lf 12550840477) (lf 12550840477)) (node (lf 7315693605) (lf 76972189941772) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 7748398199865981878284) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 138552156905596) (lf 9003074076237361938520) (lf 86322065875085)) (node (lf 129756131049612) (lf 136351925076026) (lf 129756131049612) (lf 129756131049612)) (node (lf 1135039063399416012) (lf 1004411579695415334) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3162443) (lf 801722102901522452) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 8117459195324550135844) (lf 2617319431)) (node (lf 129204361715851) (lf 9150422809263519252496) (lf 129204361715851) (lf 129204361715851)) (node (lf 5973401625) (lf 1008918478797406260) (lf 5973401625) (lf 5973401625)) (node (lf 16712130743) (lf 1004423677276291154) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 1135014318951071772) (lf 945849385739747370) (lf 5301739535)) (node (lf 12148170917) (lf 123158993305624) (lf 12148170917) (lf 12148170917)) (node (lf 1135030266232406172) (lf 9298167932724164952142) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1007727) (lf 972852292208754696) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 927848737702264884) (lf 129749620686904) (lf 5838675991)) (node (lf 1468229559387799623) (lf 12080021548) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16577781959) (lf 1004393986301149204) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 891789697402585100) (lf 3309861) (lf 3309861))) (node (node (lf 221199) (lf 1135024766928781398) (lf 221199) (lf 221199)) (node (lf 999912930287337614) (lf 16913105020) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 972870984376451114) (lf 16040911023) (lf 16040911023)) (node (lf 3408215) (lf 891794095449096212) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188963496369373188) (lf 981891930814890000) (lf 8117540260117842952228) (lf 1188963496369373188)) (node (lf 11142328850567594852390) (lf 9150593946049359642640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 136354476007624) (lf 9150666024534118629430) (lf 136354476007624) (lf 136354476007624)) (node (lf 113643749955258445950812216) (lf 1099000919389798492) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10035172900632860393480) (lf 1671363) (lf 972875381952938034) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 100066027552796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709958095064) (lf 9298276037806919712880) (lf 123709958095064) (lf 123709958095064)) (node (lf 8657969249) (lf 9003074032256896827400) (lf 8657969249) (lf 8657969249))) (node (node (lf 84628054144109948558278664) (lf 1008913531129298998) (lf 1098989367538090058) (lf 84628054144109948558278664)) (node (lf 119310502125705) (lf 117659421818926) (lf 119310502125705) (lf 119310502125705)) (node (lf 8255266891) (lf 990873288258060308) (lf 8255266891) (lf 8255266891)) (node (lf 3506479) (lf 1062926485121990668) (lf 3506479) (lf 3506479))) (node (node (lf 6509830173) (lf 9663873040) (lf 6509830173) (lf 6509830173)) (node (lf 12470512453668972421138) (lf 138553498501216) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16175186156) (lf 6375997496) (lf 16175186156) (lf 16175186156)) (node (lf 3162467) (lf 8117540251321749930004) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 7305676355290286866468) (lf 1597575)) (node (lf 125356406513826) (lf 13691387920) (lf 125356406513826) (lf 125356406513826)) (node (lf 761877) (lf 117661435084844) (lf 761877) (lf 761877)) (node (lf 68727329415221) (lf 1062972120894373958) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476787339) (lf 117658683621400) (lf 1062940778772758566) (lf 11476787339)) (node (lf 63225610018867) (lf 14630469656) (lf 63225610018867) (lf 63225610018867)) (node (lf 9224371956933029675162) (lf 1117010368754810966) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 8117233999950018412552) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 13691543596) (lf 9003074055346641010738) (lf 12013756563)) (node (lf 12550824107) (lf 900822190524940316) (lf 12550824107) (lf 12550824107)) (node (lf 1925283) (lf 666609717040283660) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 738667311682322444) (lf 3375377) (lf 3375377))) (node (node (lf 14698111115) (lf 123158725681248) (lf 1099008059235991632) (lf 14698111115)) (node (lf 129206509461643) (lf 117659958689846) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429734148749317144620) (lf 1004418176631062564) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3350935) (lf 8707610881700160389140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 3408255) (lf 8707664933691781955620) (lf 172037)) (node (lf 8486322024707295297670) (lf 900818891184701456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135804116164807) (lf 8264961099116549947444) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 118753631862864) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 86321394720901) (lf 878304192388087836) (lf 9002812842170206535722) (lf 86321394720901)) (node (lf 31339638579237) (lf 109963377033240) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709890977949) (lf 1135024767532761174) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599021) (lf 765686708812726280) (lf 16980599021) (lf 16980599021))) (node (node (lf 99516339626131) (lf 927848737299611694) (lf 134148203872312) (lf 99516339626131)) (node (lf 2072733) (lf 8855364982673246896156) (lf 2072733) (lf 2072733)) (node (lf 16443613413) (lf 972854491702034444) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 9002776796880513089548) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 1008919577168183374) (lf 121506572230797) (lf 121506572230797)) (node (lf 1695823) (lf 14362935382) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1004418176765280294) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 801722104512135188) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10134560903) (lf 878300893047848976) (lf 9002920925262728740900) (lf 10134560903)) (node (lf 1053944578863022218) (lf 963880281084444688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8120967257) (lf 8855364995867386429492) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 1062972121699680338) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 11678277678) (lf 1062942977796210730) (lf 11745239183)) (node (lf 134702322573477) (lf 1008919572671741976) (lf 134702322573477) (lf 134702322573477)) (node (lf 778327) (lf 9150566962934502342742) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 1098953083654176776) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 981891933230809140) (lf 9002920943954426413126) (lf 12282159251)) (node (lf 118211393167559) (lf 1671212) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 81368088772628) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 945832893065330700) (lf 3309863) (lf 3309863))) (node (node (lf 778263) (lf 1135026963804553306) (lf 778263) (lf 778263)) (node (lf 62128917192783) (lf 136353267253326) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 1099000916034355242) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359067) (lf 9002920916466635718676) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110510650499205) (lf 1134996725959720976) (lf 990882084955062308) (lf 110510650499205)) (node (lf 11745452175) (lf 9298275985030361579536) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825608357357961290) (lf 9298239979323086733370) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712122612) (lf 1099008059235991647) (lf 16712122612) (lf 16712122612))) (node (node (lf 10035389081661512712200) (lf 14362894422) (lf 1098976173398360114) (lf 10035389081661512712200)) (node (lf 135801968320663) (lf 113260167282716) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 1004392885984198664) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 666609714423037964) (lf 3227907) (lf 3227907))) (node (node (lf 84628054252200188107194376) (lf 112163273785402) (lf 9002983996548232970314) (lf 84628054252200188107194376)) (node (lf 118760746303624) (lf 136351119769646) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846266603) (lf 1062930883168428052) (lf 16846266603) (lf 16846266603)) (node (lf 3309875) (lf 6272631656766815633428) (lf 3309875) (lf 3309875))) (node (node (lf 1335331) (lf 112159849906192) (lf 1335331) (lf 1335331)) (node (lf 981902380672499858) (lf 109962840096812) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 122610311200824) (lf 7986896947) (lf 7986896947)) (node (lf 3178857) (lf 990873288862040084) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p38886 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8563be8ed704a6412c10080352446454429485110a1a1bec10b82bd05a20b1c7e690f7022e0ae418f90c7042a3d34380c0490dfb070c0a146fb8efa3b5c01a85290c371d5c1bfc7090f520d42129c77d1dae00d48a59131244614a42a0914f06a21e8c3d286fb0dfa1d6c3fb87111002094c1bf861b21361c0440591270a921d8c929480b8a1e1424036838106e51d8e288850b0a12081410390c721ee09f412d82a904711c068a8850f0a1a17ec92892368c37080c2a58057045e01d4920856486ff1df476b8035229644c42948541229e0d443d3870110161e9437e87110f461bec3b1875b0ade0dfc2ce85dd0c36426c101854b00ae08bc03a8c4f84e603bc14c461b8a220874007922886ff1df476b8035229644c42948541229e0d443d286fd10021e8c37d87f724461a148a8922b213648b400d806d2486449c1bf854924a6186c30f8c4ea45b14a491191510efa3b5c01a914b226215048a783510f461bec3fb87a50dfa2004915909b0ec648a2915c2030a96494c30d8566a45315048a7856f0a22142410e823b0026012c139827d24863d3486380912452093a129c77d1dae00d48a591310a5215048a783510f461bec3b1856f24464544288850d0a1237f49159249249a0ae415b831502ce1984226830700da48b4863809524864954129524d85ae48aa924c123249948ae3be8ed7006a452c89885290a82453c1a887a30df61fdc91191510a22142487b922f040e17f492985490a96449c8ea909aa44f48e43a9514ba4464544211841d081e3f348a591410232489a3d6c02f01e602d23bed22322a21df420e914a8efb488c8a887ad00421df49139130a43f1e9c2f287011016167a3dbd1ff0f451df63d6922322a21df42fd91410a0a023401085290a1e143490f87a30df61edc1c784790805489e287850d081e489a3bec77d229e150482582010f5a0234010801924464544294850f0a1237f490f87a30df61edc3fb922b1e9a027404d9131218e15ec283838f071a152c23c83bf2136152489383750a22143c2868509047a100c90e522b8a52488c8a887ad243e1ea438487570a82412c1009249004214442869259218e085c15e82c7245643da92cc7a90e121d5c2a082152095490e10282072486431a3bed25920961eb4008922322a21444211877ca4b3164491182110a89495e40388290fed4956139823aa4a715bc28352518bf617f48a0812321ed493e100803904d20862926c40f2281492e021810501911eb691191510f5a01142118fcc8f5b1eb491191510a22143c01584231f9a103c08c9140a47715c4133859e8f5b144400787ad247600fc3bec77d1f9948ee3d6904b007248ec7a652498a8201048255247818e06dc0f847ad8a22142c6fe87ad218e097c02f805d248b0c940f85243a45a43da91ec7a72473207c40547ad8f5a018484d9239209615048a78571040614a491e923b1e9a023c1a887a30f4e1bec38087630e32202c12780b50b3e490613980ef247f177414c523b80be01740078dfd247548f602f805d001e37f41338f4d2477041406381bd03e148e6030909b0406017c02e801b2446454429485110a1a37f410b82bd058e43dc15c832103e11eb6031912700a2006c3a786fb0f5a152491191510a1e14341ae8427081e48de2009140a4671444285825ca44748cc2a1904b008214a48e592230a86412c02082010a7e453c29485110a1637f413482651e9a431c12e825f04fe0c7c87b8217057a0b147e680490386482a911c5432096010429483510a86412c29f914f2446010429487a90e1248d63ab91caa4671d5c38487a90a86412c02092318a520d42917c66102ce0c12916c5110a1a0b5c915c31f057148a61338263229e15048255227a282121c20152258f6e20a43d1522384ca09a4863809b1e99488600c80110109085601d820504c614f410a521f88463f34010801106a2107401d914b1e9a07140a2521d8cc2059c225521b8e661fcc41352198f1220f4410414d8d36127a0a3c14d0026051a045c09b018d0226045800f011113ee27184faa42b0d3490a52178ade168290ac58d014e0e92909c2e51fa9484617282d71f85483e2808564a41b026c13e825ca417050c904c115022607c28fdd1fb0eb5481e2ec83d8a39f083c17091ce8ec313a41ec470d8e1a1d82902c75f0f671f9c3d95203907a204a900c8290f6d47fe37d87ac800b0014000854b045d47f63d691fb90521ffa8fcc2e7029547de4148762a3eb00840a551f38f5e1ee28f8c2090ef947be00091ed8a920d6a8f5c6fd10011df6171821c8e0b1c143be47af8dfa1eba8f4c5a10f6e20a4403475d90561d728f3c2090439479608b814a8f7b1c243de47658eba20ac3b251e38de619da110c20904414786414875aa3bf082411251dd8a96159a8edc0ff23b31fbc392c8190e4916ee0b08165005516de2dd850b0b6d475e0b1815f00554756036823c83c307840eb868f063a1acc320c795107a20b231dc6410a1a18ea8e9c20b050e09628e8c46108be2b9e2298ae6a39f045c30582b695b72b6c663845b1979473620e84092291472e1008214a393082c28a82b1047d471e4d691c587e226aa8e1cc8707ca296a8e0c06500d207c28dfc049029546f620384151fdd3a0e8de8e83005e00cc77c4e83a37a3a5401c8e82a37b00c401b803d1d09) (ReplayFast.packedGroup 6 0xc661a2831884ef0d2413b42178402085a109c201042508661008218854f081c15342a5840e0a92240c4dd0901121626e8484879313841e4447f89ba11fa3a1c7a10e851e763d0879c8f231e843c847878f421e1a3bcc7a10ef11ca63d0872883c71fcc0f1473f8fe61cfa3e2c7f30f891e7e3f987e28e4f1fcc39347338fe61cca006c79f00191d663cf87588e3b1e7c38e47158f3e1c523c0c79f0f011c1e3f387068e371f9c38d47cf8fce1f3a40bc819102d1f0e40c87c28eeb20643ba476d90321db23e8c8250fa11e1641287848fb320943ec4811906220ba3f0c8310fc11e5e41887968ed720c43b547f7907a1fda385c83d0e151f7e41e87de8fab20f43ea47c1907a1f023cac83d0f291e2641e87888f2720443c9418f903e063a3e5c81f0f951eee40f87ba8e33207c38c47c990561f223a6c8290e991be641486f88dbb210c36e483b908e1b723fec83f0db91fee42286dc8ff3210436e47f790761b72283c7f90a0d1d363fb85068e971ff428347498ff6141a0f1c74b03c51d1e3a481e28e871d340f147358e8e078a385c74303c5063e39a818e801b1c2c00647078e0e0032381c70300191bfe37f800c8df31be4006473983ee136c27987eb10621ce40c381af105e1a3c35887e9107a1e54164831aa5d70ef41d34317868a0c5a18dc34506350c761a2831c89071374241442f89be10ba218c4df08610f2e27083ca89e3136c27844ed89b613b2277c4db09dd46f620d91bca5c70834971414d89ca0532951c20b25454abe1a792ae843b082410e526983fa49a21d1c34d0745497630a925ca46f0d3491b524f8a6e493a915c3452455490e1a69242843f082410f43dd89d20f7212cc20d04b10976106825c84b7083412d449b89ca126a1d4c34d07510e861a683a087af13a41eb43d589d20f521edc4e907b50ff61a783fc847b082c11e4239841608e211fc20b047d097e106825ea3a7027c8e942b3841e0aca15bc20f056d10161a7840487ff0d3c1ff4237841608da1b9c34b06e5113e273844e889b139c226444b89ce112a15dc20f05750ad610782b48573083c15c4261841a09821bac34b06e90dc61a5837086db0d2c1b6436f86960dba1d2c34d07490e9e1a683a688070d3c201444789ce111a224c4e70891128e27284a2893f139424f449d89ca1272250c4e5094113de27184f689f3138c27c52df86964b7a959c54124594a861a792a0a517083494545258a4a4aca111c54304454876273921ca297083c8a552e9838e051a973c17925cb1fb4398c8250e6142b62f290468477156c11d47458e8a078a3edc7f30fb51e2e412878a9f373e6c85652e384fe027c12e52e18ab219fa146c6eb051a07c296fc06d0ab60dd2073c0e701c600aa96ed25525814b6e00b850f04414b6628b801f24913fb620c840f08463fb2200c34f08013e6e20784231f354b5e2848220a5ab061c0d752d3833e036c0f852cf8dea137c96383f10fbe1f8441e88310fd21f5c9679270a5a3061c26f92c707e21f7c3f0883d10621cdc3eb81af259f073c21752cd8dea117c25a92c1259707dc964c7f5035e1d063d08740a58f063434a83f1090513d626d84f495cb118c22f845515c94b162e585c90a4d4b0e3f68823904a208a960c4db03ee12d427852bf80c24af60228080a57709f412d52b9a00610448d444018c2a1002856cfa1082242b295bcd850822398a200c12308014ad60c483f109014ace28b801f04794ac6023806101014abe08c8402a55b005c00f8080a5574a7c95152a9808a0514953c01b01014a9627384e308e14a8e030823ca543139427383fca53f15642aa86ea8547081c1514c31985a0fc4618529d869e0464200529ba5363e242048f8ca537107c208906ea5330d3c20052978a82088294ac54900b2159c949c0772523200c389c7e70e254a3e0228086a51b0c1c0b180868a9f035413d42f38a9e17fc179850704621c343fe528b8b1a029c12f52898dda188c35852878a5e159a126c205011e09322ebc5d70ba6149a942ca5b164602c4607528394ee02c45a5528188ba116c6544f059e0a05d40b78efe9e0b3d340b68f048e2f47dc38b527f8dbe1a0a112c20904491ea63f387a8a4fb150c31c421d80960872112c04b044949ee29f86c50c7149e6363863a8e571e7c39552778a26145435352758a16143435351d58ab64752939c13b035d49c622f84f087b3138c07083d8a4df17041a480d504f149b64178831102949ae2e085990bdd49a626d86f707ca13ca111c20905d2088a933c53506a11eb604787aca4cb49443755263869613a42738374a4c30254127477b90521dea111c04d0445497e0708106a4bb048c20242f5868e0bd2380c7010f49496e01a8350a4b30d2c03380eb06e908ee105806d050a08ea1d1c09d0745299e1f283df14cd1dc641e8770a4af136c27981ad24ab1fac929c8310e71480e90187c0a4a31a6434b8526a49b12ac61040cf8b0a176a065c0cb0022033a924c20b0475490e04e83a4a3ab082c8ea520789d203ac9035237813a0e9a3f8c7f30fe148b60258220a4571a540c6831aa4531724375522389ca1a94375514b8c2a048c15b480b8c0a149c329863c9003141c92b85a08efb14c410b47638aa2016c1ae475ba3961c4603a87098ea21c064158710842b08548a646fb820a0202129c1170e01)) (q (ReplayFast.packedGroup 6 0x14ec166944180ee1c2410b543f83421a9424f53eb8de24faaa1ec0db01ba00aaa1dc1870d1e0c6aa1cc6f1095213ca381c1fd07c21c0a17bc64f02ba0bdaa1bc24326c950d625b81b0a867055c324842ea8631e5c3fe542fa5de1adaa16d1d700560aac182542b995a0f7c64a542983ee06242559319a63213c2a13c30f02aa192c17b528195964a0464d542588be2b3aa11c5990d6d50860b3844ea6b707ec9ad541f8d1a4bc2a0ec1fb02f9506ea0d8c9f08ca2b1aa0dc45908b62b3aa0cc6490ced505e2328adaa82b048408e81f0a76301140a25397832a07c29c6c0e90b9a4e5a8e4ca63195a0f8c64a4cf1a3924e3253dc2c51f4929de12e85d1276129c65388cf114f60f8466c4a7194e20f941f18cd494e329dc1ef8a70a827176407583da8327064c998c0e526614f860ae93e0a823026c66353bfa77e0d42663c58304b929b65368cc707ca332aa07c60b0c7950360c484af24e54e263fb9388a817035c0fa83e128134d9ca03d1d901f5054e37b81fd02a51d1e3a380faa80b010c06353f7a7ee066c15954038a7e18e2a00c05704614ffe0f58308a7ef452c9fb82b4a7fb162c12f53fb826207cc0d753f98d1a1aca9e9d3d3035d2cde66384b7166d4fde309849ea7eb011404153f382be0c029f6c3c90f871f0c3f7522b853a48aa41cc4b303f64fb23c3c78710714fc60b3844ca7df12cc9e853ed88c24fae27893e9a5de1ac29f3c2f50f2220ea9f2c1f902a5078612181e0a5e31bc497853e3869e0d3424e53e18c9e0bd29efc62b0276400a9eed30d03554f6e37781f50b324f660588728a7af079c3b053d5a68e06c29e9c73f0f354d260c3868f269206c239ac7310e694f462cc932387ca4c8a9e7d3470d614f3602480c68e7312dc39c53cb868a1e54385831b029e0a6c18253c98312120a9e3c1e709414f1601d8351278702d43b3c71d0f55094612880570e0f1c1c3b34183825a060a9e0c7bb0dfd4efe2b393bda3d61e929ddd20902914ee602292bb00554ede1af83d4a76b4aec04053b3a5de13c29d8c58d0ec14ebe2ab8372a6671a6c99953ad86c60f5a9c2c1f708c204cc9c292c0a757494c0d853a98b9a4e9e2d685f6a74b01140a453a38a16146c31e53a18a86087a9cfd1e7043e0044919539d808e4e6e2a091dea7331f643f6539786c60f6a9cac35f06f14e4e09981aca7230ec427c47058fc21faa381c0d701f5054e2df80d70e5105460a9815105461c1438141918322064c015538f8c124a729c6c2f9056d4e2e0f882f9051d1d1e3928746a713204c2f7538789ea4e16972817ea6f3170406a87e90fde1dc4392881724de4de407d53838e3a203a9c0c6590dd54dfe2e383c8a6fb183c375537b8b8e09e29bcc2670bdd4dde02691dea6eb159c9b9d1eb0ea14dc63f884f4a6df00ec05b536d81aa1704394536b83ea17149b3536981aa03ea9b3c4b70de213ca9b2c1870d1e0c729b1c58304b54d86121831ca6bf1f143fd535d832e4cca985d30b0bdd4d6e27a92e502f920268f58808a6b3131c27c53578eb21eaa9aad1d909e94d4e3b8871ea6a3475c183534f81b20f2a98dc4b70c99211635284a2900f04cc0bc4183830606ba326c1f707ca02c4934931b0fde075c39280fa8863193c0ae84308b8b1a3c0c38345096e1bc40fb84db0fd21fac3ca925310220c7418d81af03621acc3588845011e15c42fe810d0b3e201c8fb877b0e9a093c151864d0b8a1fda9a6c7df0e6d4d2e9298744a6931acc9a3c74110713cd61348f34a68b063434a831c9e733ce413490e6a6874bec07d42af855e0c029a0c06124914bc697884f2a67f150410f533d832e128299dc55b06e54ce60f38106a66f1a3424253358f3e20da999c39309414c6e0fb931aa6630e5c054532f8726481a991c6ef264649a2996c68f104a1704121930990261dc43ca930904f1078634786b303c220b43b88278a657132427c532983421a9425046d186be0f5a2f9c133035d17b62f986d10bd94c9e0fb84f2a6471fac3f78811102e4c8a992c4bf09f14c8e35986d70bdd4c862e785f6a63f090c13c44cb899613e298ec04723bd4c6e9349319a4aa06c298bc18703614c5604e80cca6271a6c25053118df21e8a987c1af261b494c397530ba5fe13d2984c1d706394c1e95d8084a60b0624346930387e2120a980c4f325ff1fc440d52fd8b8e09ea97dc7250e794be63468482a5ef49b435952f590221ff2979c4f125e31acc977c8110fd54bb68ec80fca5a70ef41db839309a54b463fb87e8a59f0dd41be52c7813e029c3b052bb80ba017c0f852b58e0e1d228edc3e523b649a2394c0fb0bde1ca440e52ab8b9a0f6a938c043018e49ae00c8080a4c317342fb525781ae03f2923c04723cd48a63789211896e13c23cec79d0fe9483609186150571211e007801b0295211635885330d65210e024920a908312bc968483f8092491a41ec649259d0bce10182f29063082c955482f83ee495a3adc0330eb520ae26e92b490531bd493848258dde49aa40fc4e525a5206626e92c68d331a6491447f384164aea2a7c3490a9d1f9e2bd92608f5b099c3d6477d84021df23f1c2e324211e86106920c8543081c1504279869209e2128c20504a1093e102824e89e7136c27942f7868e0bda118c203046108b6101822c845f080c117422b840608aa13dc34904f5) (q (ReplayFast.packedGroup 6 0x567e20e8d84ab3b139c274854b0a92355c96f8d64ab37138c273846eab335664337866d1bf9566673686731c0954eea9d87192ace566420e8e62ab331024a9d556f89ce13a4ab7535587c2035c0fe935501f9370e27384e91b864b7c70a5597808a56560308086ab27139c2748dc925be388aac8c117057154ee38c8e772ace39c62078e569843371496f8e188e3302ac6be95590e320ed4ab18e571ce2139c2728c2107e2307a738c2231b4e09a41318e751bb614fca9d47199ce20244ab195910a5e00ec20483510f561e9c38e87191cbe14fcac980b70446367c1318dd52a771b14a9d559389c6139425784b51981564605583b4aad7160c2d952ffa5fe17ba738d5631c52102471747198f761c6473855599af2558ca6cc4091ae1485e2988039043139c691c8e709cfb182c08b82e1057139c6048856f29b20e3c73882690446367a738c091242d084e29e82129cb7182ca8d4d7d9cfa558c72d84e309ca55ac2048d7d1ce21b1caac43a3875a0e8aac7c05b0aa20d6aabbc4e709ca0ffc950801b0a2a498a73ed5771cf955963739564ab1b4b9c278558b8a16097aac4c06324c555de211840f2aee35f2ac3c1c909a152fe28494beab0b138c27286c30762133aac1c4e509d25606053858d075155fe30582b8aafb1b1c269557b8d52134aabcc019018d55deab38e5a844b150c112557589ce1394aae5573822e0522ab8c60b0c7d4dee06c937aaadf0ddcaa9556d83ee17c4279556b8846104473e95631cb551860c4882ea8631bdc1f292690be34bfc2f8522b8d2a50c49154d499a923504ab49460a7cb1eac38a93e5295955a620395671a7951866a48d41083634826a4d4611a91559e27384e52ac1559633f92a4aac71824950556182320ffaaafc66508e155761a7925caab71b24aacc1c709a5555e0239296aa2b0b4410b5461aaae14bc1a887a523d6518433292a4a7cb1e948f587ab0e2a1e8c8ff854929ae545402c856527ca01d2699cd3325be34a2aabc041007e349469095558a824dde1719376874316041d0555380c60dbaa30c52f09ce13a4a308d3325be477469455518b6e16cc2c083b4aa9f1bc435b533b80da4cea961c4db0966188441492c30ced55369de8564aa97505494c5549862a097a9f3c05b045d170e11782310b86192c9f354d981225362761c2631d855216048856f290955062c19540a46b1c6c91a5547863e4a2aaa2d43f0751550e37285f6aa5709a4a955541863e097aa9fc46d09f554f634d849aaa77160c2dc55398b0616d2a9bc27d198d54d62b285dd0b6954ce29891caaa6316041d2552f84ba54b62899248aa5714aca6a9529a6e6472aa93c4cf032e135aa92c4cf09ae548e0cb84a2aa4311dc32a846eaa3f15bc2f2859eaa3b152c02b822eaa370c7c15c433986720ae2a8cc2c71f6d545e048856f071954562a4805906b553362a494ccaa27152ca00474b8e1a1d2aa88c5490acd543e213866508e550863309420aa1b0db41ba8063070147a6048856f23d20e32a85c0210199542624392aeaa0f14f4a82c041042d540e1bb8082aa031b14a7c548fa91e1feaa7fc6c329fb14fc31f54fb82de01daa7cc53f075e16042dc5481875a52023c0c2a50f021d2aa7bc04929eb04640a254f38ef60a8aa78c6c729d553be28594ed8a3618daa75c2e70c7547e602481c523f153a638687aaa9cf478411754e58026008406454e38ae2167aa70c0430106537e00c80c8a9bb143428d85b8a46f0ebc91b54db84d2472aa6cc47b071d535e2a480590aca01d41f1835aa44f489c2cf54cd80b25332a6ac54929a717942b25217816e12c490b54d180ea4a442b247dd8e861f74a1954cf8ce6159aa66c3c106b5532e2a48564a3e747cc1c654c98c124a62a63c61b042d53161668216a9871ecc3a454c1806a1eac3d2871523d601dc1879286a97f144c2dc54bd801e0882a45c25b29160962a5dc53f0c6e146c2d854b98a12144c2da54b782ae5064a5ad21b02f152ce1be8472a487160492154b18a7e1b0c31b54af890e0ff2a4fc041293e085aa56c05900ed52ae3378b94a95300f40b69440a94f146c31c54a5801e528e00d8148a9431b1431f549f8ea247aca30549d80b205b403b549b811e02d2a4cd1eb0ac9525e3ac91caa92b16340538260a82f1f6c3fd4adba6e6159256acadb1976505c56a54938af60e3256dc42715b6116422e8ad6a6e34dc43c754918a624dd43be548f89c203640f147cf8f9e1d5aa46c55b00da08faa45c513003208fa91bc581246d52260318086a90f167c4078759042552163a787570ea6480438d9239071a02d41f1859ea90714f4020861b04310d5e2a48356a903121c91b547f886651f60318372a8f702542bd838ea8f3182431b54778246185415d5469a8d202d2a3ac779107551ce2a18220a8e3096c12c850b00220882a37c60b056951b62a08224a8d7023c05b54698e321d4a8dfc1c5237d519e361863ea8cb026c12c54638a9201641ae54618a924a1aa2fc4332539517608c8148a8b70ad415994598a1a515e00991dea8ab18249575453808e51462a191dea89f018411b543388ba50caa26c3450d1e1fda9bec61326f9512e34786b2a8933f2489f82d1208d511e0f284a2a6ff03649bf53e989521a3437881f727d24d9aa22c0a1012e0eda9f6c1fd01ae4fb427a54438066) (ReplayFast.packedGroup 6 0x34ce27384e91a65476e8f0870e99f3139c2748cf89acb19ac2d081592ace35946cf8d252b0a10246d34e71813609726f9c5830f41377e29f94a09bab094c6f3422d84e608b237ec1170df935966b2866b02b2352415e8d818386051a6b4c7150f6935966be8d618a62356e02094c699cf015ca204cd9820a4afa335c5a102b235f46908d550a62339c6c0866b00820d443d587591ab6336410b4d5d80c2010c37d4d5b9afa56742d08d550a6201041a887a523d619942b34cd999b20ec46bc8d5b0c12536266cc53100820d443d291eb0f561d6429f959d19b217e494382170cca356e15e927a99b3139491b8d690a620804ace87a30f4a1d348f5857b19b2356a335cd8502b234846738d811afa16843358d5499b314c4ace85832a6919ae66c84e5246e35a429882012b3a01041a887a30f561d343ac856d0af6356c04d825f042e0b1c3354d5189ca13a404e83a899cf16846aa8ce71af933f690f835099cf14c4ace804106a21e948f594d31ad91686673880d0b41336627384e50bf617f46b8955d1ab916866be8d8b1b0a14b4ace8ce70b421ba427186e709d2358433f866f1baa0eb41d88d691b0217dc6b685e514e234e466c80c319fa0f046a8956f1ac9375627184e52b0d362e67385a109c613940e28d8b076213426c5d5670446569c67385a10dd217dc0e286e70cfe4a946a8c6e70cfe339c2d0804b094a05646be84e709d256646a8837925ae54326a8c4e309ca32b45968ca91946178c2f294609a73496c9de94d299270f046494ce782b2339c6904d2fa3fe1d8a673cd2f1a9235346be86e7044619fc67385e51a7133b60fe91da99cf088c6a88d7d0cde352437485f72ace34f427384e519da0fc467345a1a3e21682677c2e3043916866bc85a11b02362c6c286ab0dc61b2c6ea84a71b0a35f437384e51ac219fc3378cee9bab36146be84e30dce358433f866f19e9362e0ac8d21101b012ca3945a182b255549598d2082b313942748159101a16842c083a90022362c01d8dd509ca13a42c083a9003202340088d7d2b5a1eac38e8ddf0166069427284e90b020ea46f4c021002205126efc0ef252e556a6eacdd501e655546cd4dd589d235f4273852f2aaa366c1a887a30f561e948ff871523d6535c03a8d9300ae4b7c6c34d8ba52e35522d0c1591afa37a46c58dd52b0616846ad4dd59b1635e4acf95591b1737a440681591baa35f46c58da72ace10246cf4d8bab0616846c54dd59afa37a40ac8df32b0637542d0c03b0a560d442b88267011e00ec2d04dd59baa377a72fd3bd250d3756ab3840f1ba9377e1118dde9c534ef41a84df3aace37cc71482231c6b10247314e29844639da6f9c41d1ce137a64068d811b56559c72f82232b4930c602691e6901b05646be880d0a62560c6188ddd8072374630d91ca8eb7015c3ad4d03857a051a618c26904c63772406c0391afa14c40ac958309ca13a42c083a90022023400c880d04c6356c6e883510f561c7461881a5016603bc07980811a05346e29f86c52ae130c66be853106a21eac3ac84e509d216041d4802100224d7c0a5480d807235f4298880d0f560d42406c0391afa14c4a4b47198782563a2d0c4e309ca37a20acc71902b254ecad08d1b186215bc048803b1afa14ac2d094db0e320564a9d95a11c6a30c401d8d1b1afa14ac6cd951f0e370dfc40645a189c613943ab87530e361682618d57d2ace38a471c8d7d09ce1b9c2728df30cfe19bc6184e35a3e205626f4c7ab0f4e1c742d0d239016e16840d2957a9a3700eca518d1b2b5638d4ad480911afa48c43d187ab0e3a1d64a998dab009a37a40a581a5016d37a608481170df2081c6f45231ab5235f491895af1b5548c6026923123bd56be2988350a94738d402295a9294635f40228091010203bc05a871d0f5656b62978350ab57139c274805900ae387c96f8dc6ab530b9cab395a6ab4354ec38c81592b42559cabe95a79cbe56962078e80aafb071c27184e52af956860ac871904d256848f8c04d23e1568e32587f6ab43559c27184e51b3e071c26986c7081e36baa9dc1592a761c62aadc08119fd54ee27184e52ab54d7e15e877c9aaf160c12f4cf98a9615243f9cd8725be364a282c583063e1fca0accd7d1ad2567404881590a5e00ec1a887a323fe1dec9008d6d07820d6cac7838d001201446ab85050ada15ec6ad827d0fe608dc18a82ed054e19ae18f8d5c8b87011c19d91e682b31c646b4815909d2139c6b292df1aae080c0488d7d2b3a14bc01d83510f52170c6c0856f0e9217e495083f51ae1170e01d852f06a21e948f587ab0e3a13a4273959d09c613942b385650b86134c0d280b31ada0f941f180f319a233f422a956f1ae9170e297803b06a21e948f5959d0ace19943618d850cda4a946ba41599aca35f4373815919fa55bc031935f24c6361428485150d8e1a0c31b4159807614bc27484e71aca4b7c6ab82030122567467c84d900ae19ac1a88d850f461e94ab191e124021be48f58d7104620e3c0ac81110ace1594a6085770de6170a9afc091007635f42978d7506a21e8c900838b0f4a47acace84e30dce139430c866d0cfa158c67483df1ad919ae2968057005e02441a887a30f561e948f092010e2a47ac118822f071e0e2c03a85670aca192c06c85c10aee03cc335935f07951c6638c953b1af2)))) (q (q (ReplayFast.packedGroup 6 0x32aadbd29100e956d6311915aab671a5496855b18386050cad7c021018d56aea0a8404ab532d9c546845b16c5569e01a95a698530f8461455a780ea5696380925a8bd31fbc40b85e8ab431ea4a8242898512176aacfc09b0191567631586271871566e08d82b6ab27476c03a558780860322ac2c06306e155ee2a585650ffe200c8f087a9000a0d42152c5fd021a0a92ab2d54d06a1557ea748350aab7043437e55598fee208433b554b803209729dfc52f277d521e29b9486aa93558caa554b788ba52da9c3c1fb270d4bae2c292ea9b0f129c6c3552b807254aaa69c52b29a554ee01d83508f871bb43e1541f8952507a9f6c3e127d9527e297949ea9530b2ca544cf180d233c2a11c6ef2845054e1f18152a86b07dca1a48398de220e29efc4b927bd20f622c883c914307dc4504aed95ca2bb26e3c1fd1b8d36c62558db0aa6b0414a0254db8072536a694c03d1a51370e29f8dc2a9ab14aca6a5305895e4c12415c4af105520a626d8828aa3314f4a8c54a384ce528aa8fc0332a654d9e0fb9366a6671304999535d89864d723f3c2050fcd362e0938d8aa5570384955551980820d42a8ac5490a96428aa82c52f24b553665e583e117a1528e0478571049d528624383a6a93b01340e382e30295525e1cb80e507ad51860318377251d4fc62979504a58719849f847c388be4b0a17ac64b05e90f2e27987c3079550ae16582cf1d6d4f36035836ea77b16141d453438986100a96bc55306e14a8603381f0a4c7152c117525da4ba0b14168910aa4bb54647f54fb59f6a0b1c1628fda9f6b3ed41689104a3a3474488e82d11f7d474616382c5200d38469be82b89bf713a407081f09bf3082c1a5855b24a1228625584f0913f227c450852699c7136c26f8ce29be30fc42578fee95db474457691d108ae338a169c29d05a5373e2e885269b9312ec27c4dc781aa0f94a0392689b7f166437785ee9b77035c1f185bf079536e6052848f074d36de04d825e9b67030c92f4db1831234ca6c3c45310321c142774d6583ee06ba6b0c1fd07c250e2699c1f7036132769a193168dfb17f415145f98df60d4c2fc837f0b423594335956706f21b9c341852f193a368c73580411c821bf49334c9d8dd2138c27384e90bee32743398c9f195250ac2148e3c993b1ba42fb84e71bf638046fc84290bca327231cc60b0c7134b6ac182651a5917e669985f906fe0564335957d081235126a8c54305ca087a69ec53f0b06370a69ccaff07be2c12699c5f92ac634f41bf81589a530b2c10b4d098a7e49ec362851b0b6517e637d85f906a6566c6ae837c9a030c7c04d827d04b11bf63d291eb29a917e657381ed0dce0dfc0ac85a10cd634a46c39567040214c46df86fd1a120c1c8e78db10c0617e46b282171b8e1d3c680874c9a13103c6e446fd80920af46848dc9058e1bf46d84d0983da1b9c6d98307057e4ef266cc31f068517e601f80410b42361a1bfccd906fe17e416595630eff10446fd45f986fe558c66c85310df6138c273841b0822394caaf949e86ff336401e8531024e139c2728423256e37241a7925d07fe4a846f78109003614542fc82c506fe0a8c176823c86ff0dfc3bf4cd999b2108c20d95651cd9336620886fb2ac6367c297803f0836150c729935f1bf6343c952816d0cca4a523f9c03129391bee37d87f319b216823f9c4e709d21fca680c56d0ade35446dc46fb99b219ac29886fb1a022b9c27384e92ace384468492df1a66359470f8d391c19342633595671c223424699c40f2b25342637d8d0115ce35946e38d391b75336696b95631be13026550845315391bee6db8e0d18121bec6994c099b6e33647048d931b9e1ba40ac92631ac2387c2fb82691a1230226b0d26319b2358428a85092941498e0ac80371b6e33647048d930a62373c57382bd15b6085a704c2e528a51bee6db86fa9b9f36dc66c8d610a2614242ee85e51c3e370e36285b29b6f55bc6e18db7083619aa6dbd56f1b86559c9314cf983864f3266ccd610a2e564c67c8cd92ade10646e14cf989ce13942fd85fd1c22497467c4cd9a8c2364c1008db72b2614b46b0851315ce33646f881591a663544704874d0af61e846e74cd98a5a1d3c66c803d2a2951866b0850926bf011c1104d61ab124d7c67c95751c2235846c99441882216826b0d35f19f2358415e8d0902b219ac1298d32a6bf56246db806103da1b9c14d8305047948c63bd82070e9a0a942b695489be3108cac94de38086041404246fb808636dc03086fa99b336dc0ac866b19b234ca684c2cb1be133e627384e924612b9e2a4854b15ce07b427386e709d237c4684959326be16843358cf9057e378c96f8307277b473c6d8535f8a92152c6f885490a963424ac9956325af10447084de395ce0af42a4854b02b216843358d3319f20afc1298de29a132b9c16682cf0b4233e22cec7a724721672573c5490a9634246e18ae724c7101c7084ae795ce559c33552319bc64b7c6d84ae79a1215242a58dc31be205c437386830ce6138c57684e715cd384627384e91b7e4b7c708521f8a860b7c98e4d09a43e567468486e7254a19fc2a4956308223842684c54b0a8e139c27284e925be498c00d841107fe36fa680c4e709d2342496f8d00a43f049c6c58cf9008213f410b87570f5213f41a84df189ce13a46f892df1b65) (q (ReplayFast.packedGroup 6 0x1acab26c6e103325b1419746b3ac9a1aca3ced3670f3a4d92afcc5532bf10c6e17a81d506355b5e310845f09664faa22ec4c70779024e188845d0c92055c04956d5a41a5082b69c05b046117ce25c85f2a4231bb42329210ada30c44232968aab6756cc9b2478d8eea1e32b67d13b0cda44fa8c7d137232619bc8c756cd90221ab2b65d6c500555b2609184028107010c04156a38de20f2a7f1c4632d452c4609b8b109dc33b847f19136acab1b843729654ad8f061c69953b3896e4ecab62c6e9023657da90dc1fb24355b0e219837cad83154c1ba56bf86be11c2b5ecf91059240fab5dc60b056d5ae607083d6ad6f0b1c7e04acf958e11545674fe382da3f8aa0dc55306d94a0628496b6a31b506c9404c6f82ae055463750a58a9642928c2d18508124632b5bc50b0bb55ad629a95a6ad671ba4b58c099012e07c2a6cd4d9143d4916374969f2cb64912b57c00f002203b2b56c11f06420acab55c06706e15aa62c3825cad4f028c0f84aef83ee2bba545ca8b02762ae2b52c00f00320332b51c46119515a76187969cad4312f427c4c5f826612e4378846118bd5a4e3478838ac2f5a4c39655b38c82512a450c4db2b662282944c68d096206249445435896e585ca1a569f8b0e096ab33c1570c92118c1889666ad3b1bb40f9846302661884b47480783e6201a97ac68d25e95a6e58681d5259b04cc966550daa1a0de2b42c6f12d095a6608b91bead2f0fe430b569583fa0f8427a567b8dda1884b3d569383121c2ab48c5150a36176a944c1af268e4a22b47c1550c9652d2b46c3050606058c924568b8de204c425b8c5ea91f0554325948ead1305545865687830e49cab42c1fb08c204dc259958cad074b9427847c383f61f0ab40c57d0b6559fe105820f060559f62c38e7098bf07cc27887ed0fd61cc49298c5f02f159eea26868f2cf320b4358567789be4c1434696758fc21ff2b39c4b92876061c9e956718afa16d26e7c5d51b9d59be0b68f86acdb1bb43108676acd712d409984ef2cd34b940bb5667826e189ca5a566580920512b31c34f0696111a445c88b111a149a497c92d125e149ab30c1bf01990ab61568304961b11840fd813325ce4b02541cb0d155204ec541565f86622d6ab2ec0ed03e134ce69984eeac1b1134b068446acb7027c12e5659a532128a628ccb10c4e3142b2bcccd0c4e316ab2ac4a303ca113ab29c137171159460c392531ac9593e34681890d6259369a381aeac9718ac5ca5649a86e061c3cb8744ac8f1a3c18c53b3a766512ab22c0c315f5590e0ab8176ac8304cc0d9533d898a4cf2a5ad4b50ced58fe18f825aac7b04c4577563b8e4e1e6ab1cc6f509e958de96484eeac6b1fb43e88424ac67008400d80ecac63119c27d430982ce0c22a6cc4eb29b158be0f986ed096e1194aa7d3b32a9d58b60ae842ea85f12dca179366ac571b2427c5629826604dc58e562782661884a5b4b0d826604dc58656258dca19fa915c34724554b2e96584f294670f94519562382aa055c5cf4a3387be28cab10c1fb03f2289ab0bd25509e1474637a8bf8962304cc5884fb5a3a23ed4b0b9086a4bb49748358f87059240d2699d2551a6535a602c94631ad201d2b0fc6230dda1cbc3998811104e1abc36a8676ac3b0cc415d82eaac373d943378f68ac33018c1eb561785920b4481e5615866a0cf415c56138f6648d2b08c6f1096613c2b07c3f1085d17a60fd85e8ac1b0584201560b82aa4d6ab04c1f7262d581e250849b03364a629b8c6f526e14f760aa813127b94dc60fd9370ac0b1bdc27a56038dee13b27dad1d11f1d3e167da8f84a7bb07cc9ee8178ac0312f42505371a84e11949b855ff8a925242afec0592b6e532aafdd20902d119e6325830f0cf117a637b85e909e957e61af85da8e6b1cd40bc55f7823e07c2afac1a10332100aaf9c0332a3e0164388521b88ca1bd40bec17d243619daaf8c7ff23c248d2af7c167060d575ea73874ea7cf01046e852358aa24f9a615cc2b185931de08f95d698db0f7c5b341cf807248d4a4d41b583124f549fc41b3836607340da417f807a472a0bdc17f039e05ea62fc1d5035d31061f7842495df12dc9b392550369293e1f18b608e731bc439c4a0798be292c1f08c6c93f7281c52789f9061a27ea527c30f062228ea503ca4f172a0c2c5034ac195822e54620830f15752b065778311061a2b02577cc7706162bba510ca29144257b61ef8a26abd701a411e551b85b6546a7c2d05b1f0a0b2481855c78132571aaf4c1c90765579e5c395e5952e04c457d55e3954611845f955e18b323232aefc4c10d9557760d0832e8e0301b492446ff8e0201ea0c7c59917ad04d602b95a6821747ec2b240938c461bb406b84e103f219dc41388210e661f140f1944d0fee05e40be83c90216024c3468131026a01cc0c786feabb706840cb8342abb301ac21d8372abaf0c8415c542588c25092aeac6ed0c4619daae9c56523f608c2ae8c25d2b9f004400c8086ab9b1bd40fd846509e9572e0de9579801e55e2558d06b058640d2557cab108b22abaae4c31116ad30ae232845d185530d6164900c985b2acc61a845b1859571e0de80c6ab630124ad847658eca08ba3d9c75f0f661d8aae2c099037a0332ae1c32504bd570697384f4ab7f04dc0bc55bd822e0adaaddcb5916d60c3c54655b98392) (ReplayFast.packedGroup 6 0x11c20e8423081e39bc6bd8e59255e122c9da57a786be119c1bc577b883210747328e512a1238aa73fc2730531386e73f95190f4647fc27084df084635ecbbd805100c60d661ac8e1aaef7103c72c95190f464804bbd97a5883a39babbdc5110a1e143427084dd008a0464957802b090e02341c58e309cff39e42a08da89c4303bc29484e109b63884bbd83509cf739cc6a58e3329023972710c03b020a351a701c09d0055358e20e84231c2e53dc6b14dad812e02743b04d8389c2137c5dd8bcb06be2f326a7c4e109ba15bc1c447cd8e2a1f321abc4e109be0d5a68ece031c42360c01f84e109b639ec29783510f561e943ac87c91a520f9c1f48dad0bca39fc2a095571a3a03cc9168d4eaf4702441c557a1808e021abcfd1ff28c53206644926119013ce60e18f38af3b138426d97a09c435e7c6d68e211a3a138426d95190f4a1f241f480ef01e65e746a74e21808a5e7c6d684e109b654643d187a523fe1f241f480ef0102138426f805100c60d6471057a1aa325deebbd83e8af03138426d9780af3f5e7c68e8e7b2f42353c02684e109b6555c0828e7f0bca0f9c3e387c923fe1e9493391ef1c42018c04057a1af42347401d84e109b6555c73f92670f4a1f241f385e51cf55e8601d804d09c2136c07983e90f921e9493392971cfd5e7e27084db2f3e0fa43e487a52a0a39eabcfc4e109b603cc6a78e7b2a0a1e943e483e72566179473f579d9ab60af4ad8579b8a96544c1878566871f15bc1c75799805e01d2a60c54b00ae1e8ca6091e1280155b62df84b507be55b2bcbc6f709e54b1e2e692c7198d31761f283e318b95e5652d8c8707c23202a4ad69f292a1d82bc9c62d0c62373abc8c6570dd55e2e036978aaf1f195433f578d802a008c06451c1a38208fabc5c55b06e15e265528621154d306e60d8c010c463062bc3c65d08994ff619393fca7a74df415a4c51ac9631429b2c18727a64d924f9d64b13e6189c4b3564b8c42592a308c6110c1a1baabc2c41d2f07103c8375781aa325dec1f3577f8c820c72bbec6410d610fb61f6977b8f961e9abbcc6070c0a1baabbbc1f5016206c2bbac5430c7d5dce34684ad0d594f660fa93d8aee304fc0a080e6a5fb036497e4dfd9bfa07c2bb7c6530ca2149abb6c5831b6d5dae2df83e30bdd5da68a0840f22a15d4e07585d92ea6481abb2c6f72ec95d9e1af9412aecb07f41f284f4aec718b433e407b8caa113203cc07b000201e2bb0c58107515d7e2ab86eaaebb189cbac575b8a160ea2baccb950c562ff2babc20b051d5d566268a3f188f0f8c6235753a5160a3aba8c06706dd51d625683f1235109ee27083490b8e51d413d54ed8a7e53b42d9574f869a147428785b307655d3630483fc9237246c48e802aae97142428985b2810b018c042574983ea02c40da57478afe16caba2c6e10bed17e62fc8d7caadb1bdcab64ccb8696332a5a2c4b5094e2d12ba1cbeb17ee12c45825717896a5c5aba0c5352a7533c608d8cf0907b129c41e42898b0e0a22b86c53d2e1953de0e294f6ac031a6cb0042ad8cb60ab29a7c5c7269d57be019877ca9b714dca6d533d8d364cf2616c6612bdd1c062ad87008f03081c3c0415182aa0542615c16708dd2abe6168c2b155d332e2a9852695b32b64665573f9fa6108c8ad4d2f8f464304697908aae7b099c862573b84d24072b9cc6f509e12b66662846515b15cde7a590c504c6411ab9ac0130036021ab90cf352e423d9c1319068a62b0eb498a4f7793a60fc44ee4eb5a10a3ad47bb5733802a007404357319fda106c2038ff4ae5f4a2c1da572d8aa60f34ac2572b80c25c2ab94c0a5092a068a6adc53d1ab55c9e6368b68a35b46b42089006ae4b5c94b80d7011f255c9620784231f115c8e01f80411f0d3dc67b88bd29e7302741d780cc8f5b3ce43d657219e6a437a97fc6f725fe580a980c5550471439e37b93010bdd430e22b8be28513155414450258ade15c48614f35a04a099479a50259e2e099c81047118a6201643884ea5a0a23d4c13190cc9d0f3a947434f399e7240941338f1a9d4b099c1348ea498db31b45b04f7197a20f7c5e547ada1ce3dc4131907a8e2f1eb438b94a2ae3f0514175571d977a2f0c1ef8bc4ae37037c0835719a50259c2b74d6e91911524e04a9492ae2f129c581559380ae564a95ac05b25695c561a5837cae2714e4843571188a62f32b87cfd5081e3f2ab86c5350a5e4212b85c55524915c260209490ae0f15541429248ae0b152ca485703884610448a44e9dae063a742078ea2ae07108c2088eeaae03104483a550b8026542ab7fd225071943b61f881331fc134ce0fb8d329d8713e423b4e879d0e09947424eb584c643b2748ce911d863ad2b7ec0570e213ce61328f38adf73e2c0b6904a8e2300cc3888216adf30f3406746ffa4b600d437f56cb841e5b2ab64c6152d915bde36382eaadeb3af41328ea8ad8f07dcb6356f3a2ae09a482756f1861e5a3ab77c7990eea4dea64fc24326f52b3e567846308ae327ab76c40f1fdd5bae09981769acb06242558d64a84b14c40e74fe3a84a3f8c56553e78a7a4f9ab74c3df190109de1218276a5934b2427856e78dee4c2ab72c8170bd55b8e1d88106adc30e4c1eb56df817603048eb41cf84c6073ab6ec26320ed5b6e0f58106adb304cc555437b86960dea359c68f030e))) (q (ReplayFast.packedGroup 6 0x16442968d592f0239e420c87c70f9247fc3d283570846499c92d841d081e00b401d8cfb1a560d3404e83911b42384c6b98d11166639421c8c40f083a496c1c883e71caa34341d68db487cf02741a6841d24b6108c21983e71aa635dc68a8b3384120464031802a87cf137426f83ad090e32e21c8c40f1ac6383a1c4cd1d0a5a0e241c884191cd21074211840f1ce635fc72e83e7086638741ab91ff16661e8c7198351007633021f3c11907fe121ca7b83b687230e241f383911a7d333e02580c687230ebc1d88d1d0a5a1074211840f1c5a35dc72a8b3306ae385ca2f85150a3651fc6678d151bb2496c91283909667138426e977a87cf34fc1c48d1d0a5a138426e8d27076a0f9c69883570f6247fc3dd87a306a2000c01d838b1a690f9e68e852d081e34ec211845109c2136c1a98433166617741f387c90f4a0d4492d803b19f52cce68e852d081e34ec2118d0b1666307468f8d7b0232146c1ff84c10b652cce68e84231a162ccc6b385b3023213041ff4d3b9a7630747134d319a6230747034d279a7e0e2468e83ab0a5a138426d841d0846350c6bb803b06a21e8c3d291ff0f920d5c69383e91c2e011403180ef2a0534fe1c48d1d1c5634fc1d58d9c9a7f14b420c8d3e9c570ec46cec4191b3934fe69f8c1d1c55349e6a18d1509c2136c6934ccf89c2137426f84db1b6e39c49949207199e323c2338cd29cf715fc2c0849a9c3716042934dcd8f961ec2693c0f307d10e2668e852d09ba137c1c48d270076106460e840f06a239a47198e5d0f4610748ff8e7306ae121c70e84331971349e1c48d1d081e352c72e841d1ce6108c6e64cc1870639747398e7b090e146c95784231afd307601d8e1b244a0d42599c4190846103cbce4b318bea1baa1c4cd0b1a3a138426f84db183a5e14bd483e907ce03bc2ee85b52ce215b428d85811982032c1c480b1250a2cc49db8b329983137426d84cb267a33021c4c41909c2137469a83890f721ebc1ab84231a4d5ea6296841909c213743e387c923fe48043d2835706a2496c211802d000600ec20e840f07165e742da8d2b2f5233ee67d8d3aaf53027414b80c899f735ec6988cfb0a2a34fca3fc37728fd34ae69a8e2d1a56389abcec51b0b02389c7038e2b28be359abc2cd1d0832342c27084dd09b616e42db856d0a3616042ee83e70f8e47fc90083570712108c7038e2b1ace103ca2f8e268723138426e80950af60e42a44c4e109ba137c26d8cdd06be334aa40d63106e93ce602394889cf3138426d8d4f07ce39963e487b89baf02749254dd3803605126e6d4f71afd32062708c809b830f3cb554c1f852e16da60ec4e109be136c60f8c0f18465e9c60e4dbd838e0b640a34db586ee3224b9685f69b4b00440404d91a3d218ac9274d8980923ce26a3c3af1a4702740644d0b9a3a351c6858d231b1200fc20e850d1ce635dc6ac84190f8e39948ff83571c2e103ca2f8e549b13348c29483510f4a1f246ac841d1ce5356627084db0bca0f9a691c5410a16138426e8d530f4647fc8f0920106ae348c1c18e1b0716001c04680951b1235646988dcd04ba1e8413992631b69356620784190a1636446ac8d3b1ba609743d0827324c636f26c8cd3f1bae09743d0827324c637026acc50d0a16517c21983fd2652097c6ac82d11ab5362627085411aa61e8c8ff83570832142c26e84df1b423644bc28d890866097c12e9329240e333a6a9d519083a3692691cd23083a385a691c4192f3a52046ce8d23081e39e2691c3ef0a5210642a0850d09c2136c6a9843324b61eac3d287590f920fa40778d23075e539494c4d239a4635ec16895eeaf3b14a420c84e109b600ec20783510f4a1f241f480f31b3a354c73c5481883a38b273cc41d1ca9367620e8e649aa710cc28685092532006c1b98377083a3452685cd471a3a143429484e109b6342c6a9803b0832103c1a887a30f4a47fc90087c906ae386c1f385e5290215046ce8d911b2a39e46d054819cba38747198e691cf3121c710c43307f9354e68e840f1a3a351c6858e790a1a142c29484e109ba38842a08d9d2902365420c8da11aa636441ab977b8f6247fc3dd87a30716000c1a84d53a8be108c6a94e219a3a351c6858e79094a5dec1ab841908463882bbdc50b0a52138426e84db0f6247fc3e587bb0f460f9c1a885e500060e2c73d4e218a1a138426d8e2107ce179472e8d7f1cd2517c70e4e218a1a142c29484e109ba1f1c3e492010f4a54141a8800307163884bbd979d1c4e517c703579d8a16520470794611a1939e628684e109b6348c2a08d4b0bca0f9c3e391ff06ae108c20c8d27881e35ea685cd471a3a08442a28d0b1a4d34aea7b8d669a4f14a402083512f021e8c2ee91e124025e8c28584e109ba0ec41d58d350716001c04680951a56097413e827324c6349a685c5290082103c28683512f3a5e043d180f30bba480470d8d0b1cf2389c36485b72f52130c2118d672f570114a7a57a9a55e108c6b357a38d9216da685cd0b1cf31b241d585b69c37138426e97a29a8f347470d8d469c43359ca408d6e9af734ec68f8d3128be34fa6a3cd192f4a14a42078e590a1a131495784231af5131627084dd09b6121c718925b0f461e9490087c91a9e0e2c1f483e71cf2024407785dd1a8e0ec406584c50b6d386e68e850d09b2388470d85910a8a) (q (ReplayFast.packedGroup 6 0xde20bec3d307120fec22688270caa198436f84d900e65de407081e7088e127c22894b10d4601cc30c86db03a6077c36984db0bee0df4536807118e605f456b48278dbe10fc33c444d83d61364375844d06be1a8e26d8c86889b113c24983d487f70f4c1c983d506be0e240f393331b921364039977907f63f8c31b84770a8614fc63d8e6887f70f4c1c983d506d20d7c1a5838903ce4ccc6e484d900e65de40f586d903b6074c36984db0caa488c37586a307f6112c24483b30a7e209a1fdc369069637241c98619086632442618ca51942149a1e9c38903d6079c03986190db2076c0e986d309b61b9437083d3089a0fec2358469190e2b2c9ae933316522c9c65543fb8dca0e240f583d3089e0fec0398609069e0f4464c844d01d203940f394b1133237249998c8100560edc02189af86fa11da4ccc6e5071207ac1e98073089a0f440f386190db2076c0e986d313324c9423396011585266626d8bd08713136c4cc8ac907120d7c1eb839317a10e26564899909b60e24646876087130e24564847713321b841c48ac9193610cc1e68c912a460d2c03984db135e13046514ca593d2229459388ce9947136c36981d303b61b64039861919562b2c5938b28994318d41a149af935e5e4c26b4c9b89b60f5c646c393190d320628885230c6d05f6187817c95930e240398ac91332372423393250c321b640ed81d30da62b0a638c2db245d2b0e6468b2315862c9e25c93cf0be52b26b5089998712137426d8c7100e60e2422884dd1902326c6518ac9164e266418882db18912c9e26e8ca300e6186436d81d303be1b4ca5a8133164e4cac6424c9b871211dc640c4dd09b611a45f54c7188ce2faa4ccc30f245e31c21c4c07309ba136c1c48ca11332182464d844693331b94b31960d06be0f3403989991b9e150c29f8c7b190132861c484dd09b60f6c64dc35f09f632824ccc4dd13313206734841b080e35fc9578e5c98c30d3429f8e1a871301cc26c84db07121d841ed834d07260e6c1af836907225de429384fb13390e46039853f0722136c6408c870bca13dc7338487080e39621c8ce69080e105472e84871ce50e2626d8391071231841c98487079a13dc1bc8c86871301cc1c886090dca598c2e885d50712149a630c0730a86318463dcc7b1a9e38c46ca85e52f0131ee90087a30f721f246ac95191b513186039853f0a5238cc734841b082a30746bf8e7329ee352a1c8c6e518c2111a1c4c4fb09b64e544ce40739a3a0e2403983908337066c0154c759b9e0f541ed839b03d65e1c2934c618dc20f34a23844a904f2674293467983ce0f3c25144478892111c0f586e507b5185e1b085d507b50e4620c8e6686b3136c26e8bea80e7138426e84df09b601cc1ac839119ba334c9038d0d08660f54b5c85cd053113161ea83d70dca0fe60f5844e87230e2468e839118c201cc26283d500e631842628c99069e0d6468584db0cf2130441383f9135e373a262c617071234741bb8d190a7210742628e6e904f137c26d8c99098232ea33cc61718c20d646858d1d09be136c33c8ce50c4258946714679869e0fe42358dcf13ca18844f4461798c201cc1ac861718ea0d3c68584db0cf226744134c7589be136c1ea843319352ba634d84a28c2f318403983590c2e324426d8cab0982321a30bc35908de01cc6528d0b06b2318426d8ae90696185c4ce8c748c2f01cc6308ca515d210e41a5884506b2342c0e984db0dc2548c4ce8b2918f6373c30b8acb053604ccb394ca59a1601cc1ac8c6109b60d3c237843307f20f544ce8dce99330f541eb86e1278d324624d849d0dc24f5a630c4e109b60d6426f8cd11a3a318466b862119aa11ac648484583422112630c4e109b60d6468e83892f4a1304659482787f2373a1acc4f9104e11b41ac84bb18c2137c6414359904e11b463083589917090c9b2482798c2347426e84df104e318468e84df2d42372465e8621197d318668e838908ce11a46308c8b09ba5e9425d8ca49917131cbd24c6188ce31841c48d1d09ba5e9425e8c8498eb0f543b0843306d2079c53a84a298c334742338469191618846464ae9acaa0f5253ac69f0d46149a039c073071239bc20e8d1c8f8f03841ed40738712347466087c700e6347426e84df09b63374236882799be18843138ce1067a31823e3c07309ba137c67d8c988cf3137c26d8c9a86b3137426f8c98855b1d64a6d407399f61f1c68e84dd1a2a02941d38d1119f61f1c68a80a5074e0eb468e85390712138426e84df09b62ba4156807124b64ce465087a314ea52248ff807306b10ab626e84db19f62ba468a81e508a20e2468e81d303be1b4c69381210806108c0bb8733104e34ac2358ce90c4e19e463382ad18e934ae26e84db1941349e67d87c71a2a02941d481e703ca0d346858d1d1a3e0f6c21c836909b613744ec84d91a4e108c20781bb1add349e93284d29a3f1b941e6844e9a2b33ec68696c9086e1f1c25284511a3a137426c81d303be136c0f880a1294234542118ca108d62ba4674862119d613345a18d1f02f20c3c9178c749a3f076c0e9930e9a2b1374688c46708d2131c652cca50c42328a686c3891cb2103c68e4cfb9a3a0e24660c48707212cce00a802702891f1e2c285890712347426c86eb086a0e462078e58871334741c8838887cf09f438043918bca) (ReplayFast.packedGroup 6 0x4512734c6350d09399eaed832924ed397e2ab866128f9397635f974a9cb707dc25592ca9cb33fac208918a9caf12dc0fb92f09cab02941d44e518aae1954a3e4e458afa15fc3754e3389662f5a718d6b12cb938be31584611c55283e1f28a0e9c5b117c5c84e2b89661e0a619c48709a530a637884b72b6528de51b8c291865389e28594a69c3b2f741f08bf29c3741b42088f8a9c3318242014e178dca1a0a1cfc0e5073d384e31686310a4d383e3a885012931381e83c866f20f9380e1f287389bff2fe41888b929bcf594c54c4ddb97a22a642328bd49bb3182417286c72ee937566ea8ffb083240226eac41b084646da6e2d1eb05d136d62ab865506e936a632a844a9b4f0ebc9214da5807e0d426d0d14d083245626cec5390a5e45626cac52f2af535fe01d8d7b8a5e152cab24d79a09e19b4829439f873e1d826bbd22f25bd2b861f08ae09ae71734b604d6f88d213ea6b3c1fd2c7104ae2fe82c302550c2633083089ac7397ca824d59890e5b22674d15b19d23d526a9c54b299d353e94885669a97162424683a68b1b029c2c6825c9a8b18442014d438c12121c2014d3f857a5d720dac4b1036934eeb6a922e9a6b031c8ef97209a63096407294949a57142c28d863e84531dec10185fd021a1d3437c82290df9349e2fc97789a3b139c9c04d19a6fa0aea68bc28324913456222837483a30c8415d40ff84fa54b43d040f981f2074407f4705868e05543a1448589e61c142424d118ed61dca686c4a509f1334612c825b00423342685c35f2d7133eeaa1867e8ed3142428a863e84d702ac0e1821d017a09ac12c8769203a3dfc3ca82c10631207611c82370a26552a0a9c0ab02a51e463c8881c99d3099c8674ce584b2027cb534ce38cae1a0a2f8c5c10dee5d941f285f099c31bdcbb283e526f1337e2088fd299bb5c0cb874cd58baa51f2668c5130a360ae4b464cc1af125d641888cbf8c422e5a65ecb8906222f5265dd64b2cad32e6b6494209137071c27c4899913622640154cb7a45e11ca652c6e52e560c1a651c581074d3286afd81f09937147c28885b88ecf00ec1a88767016532461da97610779323629a852f0a7246ea63dc52f2e2531d68a084111f9926761e0899c98e70834bab4c27a5861c046164c2182be57dc5ecc65706090aae1558300965314dc91394da85d3152c2b2412b8a960bbc2b387ff23c21dec11880090545043e0878da70256345c17492468f134e0ca35412b9afa54143d291eb0f561c543d191e123fe14bc0878da70b4200c40958e4529ae01dc37d979b1bfd0816102808f0df10ba60878da70f1239dc17495631af2104472b4ae384064ad2564c3c11779043e29e8041021e3742561c3e3184d29b600c8da493330f945ed47898846103c4cc8d788bf74f0c92d412b89ce13a402b80591841043e10085fb008214f45368d170f1238bc0958d4502b20244087925b15924c42095c5fb14da345c5618ac90f120ecc0954ac980ae17e2095cac31cea356c15e8a6d1a2e04ac2fd96b501de56c4a728d79058a396c6f34ac3825650441398a6d1a2e14f413e8dc524b61e8c8f0951d1af904ae3c48e2f14da345c29e80410402139c2748ddb04c602542bd8d451c8a267492d83c10f461eac70c871525be371402b8d5b2b4e01dc37c82bd01de04acad88d788f1317ecac18ddb04ca098c3c48e7529f23512536c5fb14da38646be8e452b12151c28a853d0082356cad693bf057a1e9433291eb0aca179493d8e7494db01042fd8d7d0bf2016c5618ddb04ca098c3c48e751a8a53e45364ac38bf617e402d8d7d0082560c536ce2f1c8a0f04ad687b723d917ee73b85fb1bb6098c6a28d5b057a0b441638dd51af12676b7f95188bf739dc21185fa9333559c72b45fb9cee35f4ac18e2f0bf614ec1008ae702b235144cc8e750ade1d343ff94d31c89266604d8d57063e379c413c2c71ab51e2613286c51ce9043e087810d0f1117ee2fe85fb0f13379caba8e568f071bc4aa74765808200fc7c046d98db23f0c2078fb88db3108c208911089ff1b6427f84fd0eca093a36cd1cb0db21d3c28091f7049d1b6e298951f26e6544236cd5d72395105eb148aa28637188c34786ed053a0c3418d882d0d62192c410878305a6105caea431b8f121e5418d46cf896e07dc9f546a3895a206233cc4af279116c6257940d269a206226cc6cf0d9a0fc42178483088f1f843eb41dbac2e05e20bec1f7263101ce270807302fa13745ec4073888e372403984f9088d074e173814680e7111c270817d097e2bfc22384bd00e61b4c0e981db09c21b6430c817d196e2c9c569419b833e066a226c0431c05111e0be84e109b62f6a1fdc6c50b710fe69ea86b0871311dc238835f07110f4e91796c924390e461ea86790ec10e261fc83da83bf14fc2d8417d82fa077c03983598d8e13e20bec1df02fa137426f835926564c9465c435982fa137c58081df06b237240be84df197e01cc30c86d903b6074c36984df164e2a721acc07302fa186436c84dd03b6074c36984df19c22c9c57141df82fa137c26d8be282fb05f41ac84fb08ce05f426e8bc082fb01cc30c86d903b6074c36983fb02fa13ec992846709f212f4561417d87f60e2426c807307a65de426d844d104e0f541a6817d086a077c4ce839118e9077e1c483d307f611340be8435104e))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc32588a127d6231a323c69509ba0d14487834b069a0d3c41e887310c6192c32387f70fd22c341ef84c510dd191e2df85c110de0f7442d43f5831a1a541a281fd07ca361c48788a92eca1fa43ef83e503fa137435484a7090a120c1fa96031092191c32587f70b7e17044dc83dd1281191e45497650fde205c3f483e52e1e1fdc2f794310c8e15bc2b0880119c20bc449b560391525d943fa87e903fa0d2c1a796032e1e1fdc321844f029e1d0c06a80d72dfd5c3e2df85c12dff25bc1ee8936ac0722a4bb287e90c961fdc2df85c105e20d2c1a6834f098a24faad1c525068a243c1a5834f2c0626c44d99499135a21ac41e84db094e1a5493495a31355580e9ed960313515b562df85c7128d58361a5834f0c92192cb06560389c214941a2890f11520d2c1a789b1136652644d6883d094e0f7c34a89ab2c06568ea1087e92b4625b2b69c5c105e224fa8fed1fd2a215b361a7842323155a9e2078fea9fb30d2c1a6834f1fba3f841e08fd89ebb108c7ae81c51fb95a3e0a28feaacf3103c7b455c183f657029cac3df2729268643483e107ca265493689a0a5cb4b94b9c4939868a0d2449c5673909a4f6c44e54198b8216fc44783dd11394866a0c921905e921460f981f910a158a61a5834f0c9258a2670c1fd19c127561a6834f0fee513434689d4acbb243c1888888acaf1484287851d0a2e0d2c1a786490c96227ca108892a5db07f49765655a4da272a9ebc34b069e192432593d6aca7137c26e89cc92770d2449d4895869a0d3c44a496f86960d3c4b794211371218e1a5834f10c558e61a5834f02ae0554a0356298c96501a49bc34b069e24dca108940ac2f0d2c1a788ff284223a29e4c34b069e192432593c8ac1b2734a108972ac035b343f555f785e2223aaebd615060156961a5834d07be5ae44ca51498832101c8a4535d86920bc44a249d593b621144c349a38b7e17044e083dd128922a64d195f7134622a422b889691531154a9f88a893472754228935d2b4a575ca67899f08ca268aaebc34b06f2225a4ead5d713a21484287851d0a2e227c23189d52a7e265aaebc5210a1e147428b95d6abf7234426689b09153115c45455f788a6115c45355d788c2227aaeac9d3052e21caae6c029003e009400b888509922262ad2c45109f5560e2e089c4aaf7414c86782631ea955d614b965caa9f07a4375554b84d23d32a96c0250a3a097496d837b0f5a041495655238cae0c0aa81d1e128fd48961e0953b244a545a1fbc4df09ba0fdaa7cc84509a9255e87b82c722a1217e42f93db12ad511e0a4944692370094014801f002e246ca67c34b06f152d60198537244e472aa1ac6f1286924ee178893aa94f03cc782437b86f623caa4cc5c10b7e24f41ee89a8a2f30d341a7840f22f148f629a82670b3e48f492d5495ab4a01daa44c2f1053111ee23d947aa8ff1544b695447869e3fb4a13cffd08224692a03c97b2842275a46ec91311c2242c41288dca7d74f8c01284cd018632429f1c4c1276d4f6e1a5834d2d712ba61a6834f15d14f3e2289730a72707f407d538183fa501c279526d86960d349874b2783e6259c4f98b2685e30a4417844bd897a4eda64ec34d018613341dd49318b325b9a178c2f11262327269ac33f1109327664e833f115d32764898857094a0f7447d88af11ba0a4c199890b11da0f8c37785bf24da48aa498c931193a06940128017018e143c28e834d052616cc1db8920993b0a4c64e48959146211444a497d869a0d3c4be884513353276287851d0b6606940128017018e32741a683b71365327642b83dd11f64e04489493185e20a4c9c9885707ba06940128017094a143c28e83350d920cf412f8c9d279e24c42608d35124124c69ed893113ba2714058870325f74bec6d853db8c9a237264ec1f50a42143c28e8517125e27044c389e30162035c1f18c9ca7af25dca1089d0a7ab50844b6539390ae0f7414984c71242131c4d980b1097a131c0fa84a50052007c0128017135a26a40c480d707c603ec390925327262262936d26d1b7d4e0e2c885eea4571664a25486390c650844394b0dab9a21323c5c78b284d27b64268b0d10a1279e25a84a710a24c4443b42f185e24e0a292c52513ce1bdc4f645258de61bd44f142f1a6220f7429080290a1e14741a78293067e0ccc19d86a70c7e0ae49ea92430a4a4f5c66e8f9b11f6242c4728913120223a447684e10b7e1bbc178922aa7af00a400b8148a7ab148419f850f067618fc199931106960d3c4f993d528422394489890f11d20c6c47653d5869e244c480947511fd4e0e0128017018e4e0a9e7c3e107ca27129e4c8bb284223229e3c0b128154e0e1a683b527054f0e841903b058641329dbc34d069e54f29cac5bf2dcd4e0e9c1850f0a3a0a4c2da5383869a0eec47b538181ae0f8c2df93daa6f312e425988d0a6cb11ac9aec6552cc54cf625f9310a6671954234966287bb17641a5834d01d60f728d3d1a708223ffa8d0d1a1081e46ca98cc24325694c460cb93e2a61f17341ea52b58e064d4c9bd527baafe483408f814ca487195c182830303da058cb8386eaa447195c18192e12d1946de34693050dda18848a2c7df2cf1450631084632d1d41e625c8b349cf314fc2da41c1802600440e081a29cef5c5cba14e758dd6124c6a24e7387561d82737cfd10822) (q (ReplayFast.packedGroup 6 0xd2c1a7942112f622a426489eb115617c40fd9639061e4b9a1e2c5210a1e18dc0be834d069e201c3c5917d08121fec1e28801898621144bf43c58a42143c31b834f069a1e2c8be84090ff622a48bf8807078a13244d6899107e2119c4d543c58a42143c31b834d0f16201c1a7917d08121fec2088fdf038a0d2c8af8e37115245fc26783b70b2201cc487834b069a0d3c2389421098a2004376883d27ae276c1e289c0907b243c376883d112625cc0fd977325de20a241ec90f0dda01cc0be864b0d26227444a83c5878a4bd4bb946938c961a4a400c8a913d622ac4bd86f503f65bc23c5c8070a42143c31b890f11520d2c1a6834f0c42189420e9179081e26dc3fd915d099220044f5953b115611c43d18427284217c48ff897b0fda1d8c3c548078052005c1a6834f100e103c21181451fb9201e290850f0c6e00a400b834d069e45f420881451fbd20061a6834f081e3d723fdc34d069e45ec20791808f871bd427646d3869a0d3c20791728cef0d348bb431da3161044b474261866e27ca0c6c145257105f647b817d26560c74457417d82fa0c74487867711a218849bc86ed0d1e0634b6b86b1039a5dfa0c6c31d05e222d412188b282fb19dc0c6931102fa276c25686d282fb0634130890f0cee1484287817d0c6e0d341a7862109664ae40e183b484c34c4433b85210a1e05f431b8315121e009428e89ad094e18841788261127a43ac1218920831b063433b890f0c4226c4014801f004a005cb4988988d270c3c3e1418d894a130c349890f0cee1884369818d2d26595a0c6c2f1098612943fd818d1286171c2e089bd24da27723fdc4db2cf50636178834b069a0d3c0c684c52daa560c49f418d831a1294347926d0c421bb445496d70d6207f441b87f10f3e13b499b83c3052e21ba369c677121e1884369868f0a42143c0be8637068a0d2c9eb89db12ee13740c687fb266e20044f1926d138259ec1e383c322c920069eb86ed1152268c3fc88232cda0c3c45347fb8c421bb434791448d271b4c33b890f11521a4c4e893d713b625dc351c849088e1a8a349c677121e1884290850f0a3a145c3499693113d1b4e1a5834f2842594c48786770dda1a3c290850f02fa18dc1a2834d0c421b4c4e893d713b61a8c1f8879f22fa459c3fd83c71346270493689e28da719dc487862106960d3ca1082ed0dda1a3c34989cd031a249c358882d05e21e549b089368d27594c33b890f107a192431086ed0d1e5b5c35881fd105a21dc178944d27b6250c2e389bc8cef05f448945f1905207ec455431d8be205f4487831d13d6061c96688aa87eb272c93689ee863b243c1a2817d07ea17c433b8187034a0c544548029004a0d2c1a784e30d260c7436986f313de0bc493684f91292272c25d80d90346278440089d7284225ec455830f2c7207cc0998734900322a400f802509b2053caba4693869a0d3c343869513c21a4625d849a863b243c1a2817d07ea17c433b962906960d341a7869113960f749368dc9129227bc262965313c2170418e89d68d23243c0be83f50be219dcb1484f90976278434882f112911a462708187068a0d2c1a785c701b220ec3fd879f1032275ca10897b115607cc3824677894a12d427c89ea8be312e448786ed0d1e0694290850f02fa18dc01480170c421ac4416879528760a6c0a285f1121e18840be86ed0d1e1ac441b873f1066208c0c388a90d224fecb2e96570ced1a4659388908be34b6c17543f582fa0fd434789b687eb05f41fa84b9136d0fd60be890f136e1bb431086b1105a1e54178893d286e24820bec17d27c623da18ed675103105f60be84f902fa4d641fa818d0d2a17c44d9926d13520bc449e892104865bbc18e45f182fa4d6426588c302fa0fd448782f10be1191eb3c8f5e8be31bcc2529359031a1a5426e83450052007c012801706960d341a79499127a14943cf881913565084262889912da26a40f9948e8a4b1bcc1a5834f29321fec324864b099b4f544d543f582fa4d644d6417d921e0fd426689db12561bd4454834d135a16b493689bd0a4a21dc1db8c9d076602ac46684a5030e05f2292c8a92d2a1fa43b882f1193e250a266c525099a129c48785210052143c00b834f067e0cf4268863d02964ae431389528a4b26c4266c3f5069a16b41d984cd076e009400b8297018d0fd6487834b069a0d3c29295a307ea278c4ee883d13a617c417889470b8e13144e245f186960d3c41e89d3284225e4325869509b6129c1a288a9069a22843fb88d30fd220a40fe84c527d621f21fad5a30a4a1aa41a2890f11520fd442589db2c1a136c32389bd07ba4f6c4a188770b8207f41f2976519c217c43f496e70abe15843fb86910d262002323c6470ee216fc178894301b24c7c495464787be16fc45487e910264b04bb288cd10ee4e0c64e43f58a4a0d14487834b069e137434a83f527ae268c3fb87fb0dba204c3cf87750c8e201c4bb942113a20fc443d480789ba14944d1890f27ae1fdc409872d1152216c453830f02aa201a43dc67910b757ec46889c1069a4fac1d9887b0b225daa424c3f12c59191e290850f0a3a145c1ee93db128a21ec9378243125d0fd629283f50c8e4f6c42485bf2da5212629283f50c8e21241ef869509ba0d1448788a9107a129c27687e90fee192cb0b4849a7b60d1448788a9107a) (ReplayFast.packedGroup 6 0x4d644c8418d82b64d64265818d04c226a44618029003e009400b8899028a04cc7ec426182b64d641fa84cb118606240c689ab097a594c4878029003e009400b834b069a0f74b5c83d7127a21ac068834903ea22640ab87dc831b47141fa415b84c2056c46b83c3031a148428786370052005c455814502665a9c7ec415b82b609844f5932b136d09860be848304c212e41c2831d07ea120c13084b92656233218ec47d121e188437683c309c20634290850f0c6e0d2c1a7868d2ee619dc2178e4b105a0f1c3fb86490c96133448785210a1e18dc0c68621095a466448785210a1e18dc0c68621090600a400b834f09920c72241c47d121e1884376815b078613840c685210a1e18dc0be834b069a0d3c4c3935d27ae21144ed977322ca20b44ea83c722ed11f61a68261094a164425683b307e90e161a6834f108a4cf445f4261921e18840c685210a1e18dc454838508fa1a34130848308ce464a241c17d12f911f6290850f0c6e06344878621070a392c33b83c3085e0f1c37684e106960d3c358882d0fee190c32582612842598c233896a885f0d2c8b24385920e056e0ad817d055323b419888e482b722a4487818d122612cc3e187ed1046056c0be834d069e0aa41c28969108a25cc9f4833311750e16325830d2cd90aa615e84eb06960d3ca1085210a1e18dc4548029002e11c4a23415b921e13ac1e1818d02fa22a41a6834f0c42189c312861d13e62634b14884513c2129c3e187ed0fb21b4c1c2815b12f621244eb840f069e0d340be898d108a26dc0c685210a1e18dc48791872d9a1e2c269415b869e0d344c6884513c222a41a594210552275c1f89161085e44241aa815b0f010fd60be834d069e25fc42289ac878b0fc421781d525f10f0e1e1818d0a42143c31b817d121e22a41a6834f078a0fd48c59193081210448cc96a708fa1bb42418983138221143e189bd09a61fac0e28811076e1644bb9448386960d341a784c508e111f61a5834d069e26344e58845098a27841f889d687eb0f0c0c6817d121e22a41a5834d069e188431286d3131a272c4f5884507ba4f6c93683d513c2252444089ef0b7a129c6708dc703fa47a487343c5831a1484287863702fa243c1a6834f12fe26dc4d888450c4212cc26791988787243c1a5834d069e098426287fb265626a2130c18d02fa243c0148017069a0d3c1308621131a26dc4eb88ab108a4cac4f0814521da235a130c18d0a42143c31b8029002e0d3c8c5841108125a9c8cc8145100213248e3418d8a42143c31b890f078a09840c684a508fa14941e184110be212ec24183c10ff61f6c37986ed07e91f6e48085210a1e147428b834b069a0fc44eb89b91192227cb5c88512c9d120e2088029002e0d2c24145f18786104423e818d04c20f14290850f0c6e05f4014801706960d341a784d3108a261c41e89830782120e0a28fda878711f40c68261078a1484287863702fa0d2c1a6834f22ce0f041e184d3108a261c4c1926d2d72201a1e1c90f07860d2c23e85210a1e18dc1a79167078a0f04130818d0a4a1fec241452582fa0d341a7884a89070d3c0148017028a3fd401f890f0dda0d2c8b383c11cc212940be851d069a12ec2f8868d0a4a120c3ef882d2ee6164493383b70f4647fc900958f29263e6c3d090e28be3233409988948a4b1bb4039834b069a062434688c7110a4f2446483d5286616f4a0b43c3869611f4290850f0c6e0d3c8b383c5078209840be890f069a263446b884513c206241e1447d84c2243c31088d7069e0d340be898d108a27840c48423081e00a400b83c3028a3f621e1c8d700e60d2c1a687fb1396275c1ee96b907ae252444080d1069207d445596390fb9063613085210a1e18dc0148017069e0f0c23e8409031911f60148017069e46a420f81451fe90f0e0148017069e10742078423028a3fba130c47d09f211f4292826126220f14290850f0c6e243c1a5834d069e1f6c4d8935d13b60ecc25694750b2246a44e883c3098a17c23edc47d0a4a098498883c50a42143c31b890f06960d341a784b322da46a41e085f124da5ae42628f7707ca5d3c43545f190de0fc44de4525869a26dc1da80c326562204ba789eb07c25952130c17d121e1884130898c88fb069448784a510021494264847d0c42103c21189eb115658a4454834b069e07ecb1c88290fda1cc43ec8179085e0c3ca03447d834a200429284c9078a14842878637121e22a41a5834d069e11f48d29167078211c421384c510dd11f60d288010a4a13241e285210a1e18dc487841108fa219c1f8885a88fb0d2c1e081c71fb50f0e1e1807308fa0fc43ed962913d61bd496885f08fb701cc1a5834f0dda5dcc41687f70c964f5c1f083df10c60a5caea942112f114961e280730a42143c31b890f11520d2c1a6834f136e133c4d686ed0c421a3429283f113565084262896d135257341a3864b061e0f0caac452580e6243c1a5834d069e459c73083c1135249b426289b31356573429287db286520060be834d069e200242dc85b24da21ba42dc90f10b621be4e5896f13821a4c44e485b86960d341a793db098a21cc42d89d090cf0d2c1a6834f135a26f426493db24da13144ed887710b70f947bb484ba9f225fa41ed3db24da201e43383e513111fee1a5834d069e109c262896f1396231cb4e889c8f17))) (q (ReplayFast.packedGroup 6 0x205c17885dd004a1374472401fa5b600940be815b0cca007c00b834b085a021c7678ea9293e3b6a216c2f125b20dec1a681fb07ea1bdc275817d115211f430e83df07ca1b6c0ab941d0e621fb4278842d06764de44f693db067a272a216c02510bd0d3636c834d02b623cc236847d13a2137c1fa89a3004a258c9ae837b0bba05f4454850f0a3a0d2c1a784830c6616cc4f586ef0b32451c895842d08222754396817a89070d340ad88f308da00944b1817d0052005c1a78cdd067605121bdc34d02b60dec453846d112d0dee012889107ea5064454837b2ce60f7c19d833d110a22ac0fb893086f70fd44548ce12bed0d361fa85dd2912143c1fa85dd0a3a120c2da84c506f60d3408284bc898b0fd42ee850f0a3a16cc241c2f1115254b21eed04b229e0994863402587ba0fd445485f1098a229c37b802503ee221424184ed094a4c4425388a2890717c426288a7004a07dc24183dd07ea0bc444787ef102e209469a88aa804b13141fa85f1114e22a424183dd05e2223c670884d0dee5064014801f004a005cb02930b0fd21fac2c8859911321dc492988ab27b632749f1889d110a228c9bd82671b6113161ee82bd0052005c0a484c48c3b0fd40be815b11521bdcb05935b029e055c1c289708be3056ca9f801700520af40a483dd098a225a1eec3dd09f617a41ee94ce8bd30fd42f4899e87bb0fd40be815b11520d2c1a685f107ba4ccc23689971276225c434815707c607e44ca89911b920f5c995899b01a2076c46043dd8c3a17c41fa85dd0c4a1e044e083dd053118762f883f50bd20f9423e861d0ced18961fa884d07ca229a2f8c3f50c4a17c41ef8781114d17c6312834b069a5ae44ca89c108fa19dc25284a70be226f23c0c2bd02fa00a400b834b029204dc3ed83c11f8918961a5834d2d720af40ad8029002e4ccc23684f9132e225c4ca81490f0204dc312899a898b04dc3c544838906005c2628029057a05241a7817d026e1e2c66e83f502fa1484287863f0d863f442f28fd28f1705f47e4478188de12ec4c8470587e23f2a33bc3f507be0f94b3986770db726e49ed88728cef0fd437b817d115207ec0ab81372b1917a6ad289a0898b13142f885e8898b22a448d83f502fa056c1a5834d069e50842359333098a25ac4ca899f112e055437b83df0e0917c61a7834d09f24edc988834b1932211415e83f50a4200a42878017029618fc2f8867707be231c9ef89ca8cef148415e850f0c7e005c014814b13d64f7c46845f18a420af4287863f002e00a40a582b923be49722f4c91b057a056c29080290a1e147428b80170fba17a44c8846d029219dc2f889d1113e273425381371fc919de1fa89b107ca21aa2f8c01700520af448d815b029211b41fa817d115217c41f889db11461bdc3c045f1869e461c20f8fe08bd31f7448e891b02b61484287851d0a2e11b4497834d076616441da80ab0cee24941ee85f106960f542de801700520af40a4946d069e17a494d45f187ea1bdc426888f03fa0f949b645e987ea0d3c09b85e907ca21cc43b89e707e23fba2f4c3f502b61994454834b0be217a436d8fd68cef005c01482bd1236056c0a4846d0f1627444ed8677114d1e2e3c583f48fbb0fd4290850f0a3a145c1a5834d2d7213e449789250f170f7c3c547db82fa0d347e3478b87ea1bdc0be88a9124e22343c0c1570e0b04dcae045f187ea1bdc0be88a9026e4e1a1fac8f30be21b6448588e907ea0d1c0be815b11520d2c955829511f6238427080d911e611f4a9f88ff1112241c0ab864f283a07ec39687310faa1c2c3f68849030258444808ae912251b66038971511e51b4e03897148cef04dc312c3f11fb1187625289e68be3056c17886570a4200a428785172d1a585433f82db0c7d1496b7a8edc899b193c42444838a42143c28e8517111510be25a968687eb0d2c956837c87871b0c2dc417d9112056c1e1817d02b614840148517085e0ae41fa865705e25a32217c8a9085e120c26685dd120e07ecad296050fde205c17884dd867a2372266c42f052e242a241d715003e005c043842f020a056ca9f829725b605f4012851d04be0d2c217834d2d72143c24185b50b6612f636483b489070d341db8921136226cc4d483df2e4110be956842e88fb4d940ad442f86f605f4217815b0cae1484014851705e25a3415c82db0cfd10be1fa82f1067605f4479815b08da11ac4288939115223b442b88ff120e23a447088af09be055c06a8187096a04cc382870b0fea1cb439b84ef02ee03cc0d643f591ca0c2c47443c79d0e3a421e1d53f11e50e1632b830682fb0ccc0be431d8e161cdc0d542a98de213c20c6c0d526965dda0bec331066a0bc41a7834d108a0d2c0be9421031a04dc0148017028a1484287863f004a147412e91df12260d2c1a6834f0c563f7c7fa8fdb1f625c04b53857b012a26720c6c9671172257c4ad81f303124c143f287410be505f629083350a1e18fc0148017028a0bc400f8517069e0adc11f8f9b02fa0bbc36c417d8a4200a415b83350a1e18fc00b814512f622ec4a5862b02663f0c15f91df1f25056e0be88af067e056a0bec17d121e0c7437a8889031a0d2c9c28071135e0dea0bec88902fa243c18882a883b713740ed431d831a056c0be8335130d098601a9494831b0634b18826083b704cc0ed426182b6) (q (ReplayFast.packedGroup 6 0x73600f833513bd052e48c801f125102de0fe84db02a603541a481890956052c48c8923066a0cc42e38933122a4d9c378941f0d1a5a8c9f487e9090a396c2b787f70c5202da0a5c1fd02a602c497d9368827300bc04980fb02a60d24427886d10f221940fb84e101b2171c00f8875031212ac42c8335066221fc42e93670de2507c34696a327d21fa42428e5b0b3616543fb80b78c3e229c1c38139025a1534571402f812603ec0a9814b016e23e4017892d119e062e12196ef286d00be18a86a906860af40a981ff005e090c9b588b0805f054c3ce937b005e1dda0a5c09301f6054c427886d10f221640fb818704864dec3bb87730fe21e5c9b086cd096a13ca05bc09301f6054c05b89bf125a233c12181f501624dec9a99368816f024c05b8153067a23e446a814b126502de049831502a623e405b88b70f16245405892b4816f236c0a9820f041208340c5409382a6083c104820d06660cfc19d80931266262c0c5896481270cec19980fb02a60d2410781ff0416073405b89bf125a26144b085c704864dec3b987972c8e0a744ba83090d46273c452809313c902de19d8333034a23ac0a9820f0412083405b892312aa062e12188fe816f054c017877726f6090c46d402f82a6171c34786f103fa136c06a83490fe21c9c3e28d612d2a1c0c92b937f269e00bc02c80b7031610ac41d87790a39062e3b1835d0a9a09ea05bc09102a607fc3da87b10e3a00343dd80b7031651ecb779360839b054c1a4820f041621b443c885910ca217427085c70de21a3c121937b0eee1dcc3ba87f10f8a1e5c36e934f2c8e4d8414e81cd10c213d418482948a3b4dfc9a7937b25fa51ec3df87b90e2a1ebca56845b0ec5052e058931881f714740a5815310aa035445688f911b607d405880fb0e3e1dc49bd8243066a23aa0a5c8550a3a052c1988153122222b446d88eb03ea02c49b4963b286d052e47185230a2218fc10782090296497228ed32b2f1a0cfc64d851d123d243e03592a0921712c4ba44907a4be241cb5c837709f5241e070925f07b233541eb49018dee4c9a47fd0bd11fb408415f90c491f722ec0e548f78322072a479c0e9005523b638092072f1512160c481f7090923a61f195ec91cb530c1ad48e19a765e2c61647b38176041a2b5c7b328fd15a62b584fd0ad1237e01894fa899b154cbaf4447888e133200bc0171c25113600b844c91bb005c53a419b802e066a0c8c0170321235e00b976e91a7005cbb848d1802e4d42466c0172f25232600b96ca918f005cb6f48c3802e373a460c017287922fe00b942c8baf005c2eb48bb802e4ee245cc017258922d600b92649017005c40548b3802e4942457c01723ad16ee00b85ba8057005c0154527802e149a455c4612b7d22a61d583a0914f083c104820b05a230d2451c3930f01228670b85f6913f18ac25986b0913b09941348f2491333c34133900a912f423c1318f2c912b0cec19e8523041e009c1048511002a18dcb8f47db8fb60eda449c65508d61a0a41ec1f7107922460fb943490531184414442f83ee10ba447c535244922360708e72911714c4a62481985022062444c2e725d122162ab8d1483a3047c0e848818a7a31ea43ec5311a510aae0af82aa90f70ec4adc48778ca25d8a439c09b27f90e7e2e8839e90e301cc6b5486f80e6391a435c0731c8521a60398df690cf01cc6cc486380e634da42fc0731c91216e0398e2490af01cc71d485180e63932426c0731c15212e0398e3e81cf005c139815301cd21260fb92ca907b1bc49d9482983e659aa412c30b27b9054610381508be707cc2f948198b0e4912403c6f52d3520060f9963c8ff71bc4a1747e58c1255223eec1f3242111762d6845c8fb70ef426183a88f17054c4a6824312291e0607087608e5b083c105815502ae239c18488fc8297009c00a814a8db701cc6f246d99cfe054a369c6d9096e1b4a36cc8cb0952233a369c4b113b11ade25893fa8d6b1eeca4946a3841e082ca914677848623aa30ec15304e648fa2f4c30908e116767c882c1207d0a56215887082a7237c2f48153052a19dc1f08854852b167414a88f907be24220a9c8df02a60a4442a41538bd2237c2ce88f901ae0a4c48486f70b7e054c19f88db01de0824011820d002a031c4568f3527b1054e48488db11f2144428f85b3122218742cc81528cef167447c45e98bd22412327d19720ca099486d4625a06a411c1608f868bd3237c14885e88bc3178441d45e991be23c42f484fb003a167428c8467259d1876104820d11b6242447c83e32e4117c625d83a88bd3007400a80808b3b03ac2ec8c72888f111c40c45218c9e1a8a28ec209041a5c8228bc43906e5143e37785990d5d13b6377922a803f068400f44df8ba60a3a26ec6b70d9a1ad2262c2430b824c242f544bd8a7a5bf2241c433267511f62c58e70885b2aec2cc8abc87eb19ec375437b8a0216721a7c52f00b638a42b283df23da0d363db83508697107c208914285e3152c298856682fb0f94518415b8ca61572014cfed279e509a012c4af097212d4675401f841e0834352832e802f23cc00f891b02b611b4290850f0a3a145c497801f111a056c00f817d0052005c1a780250676051466e86331166317c49a4025803e009448b401f85e21b4c00f42f186f60d340fd88a907ea13ac2f496050fde) (ReplayFast.packedGroup 6 0x47ac43a886503de138c2738d7d15ce4a1ca6a86650cda11c443681e890eb14e40f781e92ade56242a38d7d0aca159c2f2866d10db39acaab8da290cb14e43d291eb081607bc0f48d931afa2b9c2b285e52aae387a430c09b0e912176305951a83df07bc720886110ba38f2430d2a50cca07a46be956f1c1a0dfca4f94411b352176ab195671c9e108c6b641ef83de101cab18e3c90b351a490b47bd8086041493580c88e930724a9a46e98ade0f0437484e91afa17dc57385e513861d2447287bd000e0e32393d24f007251a20f4c1e908170dfc6ad41e99afa102c67f81e915ce358c393866f1b5d1e2e3ac95068747074c08784e509d20e8a3bfc7510dcf47aca6546b79b3e559c6aa41ef883610646c284072ace398a0f6c033292107a62058d8f1a0e07bc0f684e309ce07a435b8dfd0dce11c23bcc03319cd1b9e332803306fe35f457394908d6f138c27386e708a21a0c576440b8d6e138c27387791b1611c45768d75081639b468980311afa14b4acc92951c2a104cabb8e528ef31adc373867e8d6f35f42d08d8b2ac61adc2088d0e8d6f14bc01f8ae709c6139c35b878b0ef211c4332928710061c4c03b816d0efd215628a863c909f389c6e1483b84d24f9a3c5cd7d0d6e2b9c27184e70cd6237c5728d4e8eef00cc02b807686ff1ddc373867f06fe139c0f781ed09c607a457684711bf91dde1bf87771bc20af40e9810f03da1b9c30585f9044e0c1c15a878b1b1e1b1c18f8dcb2ae214fc70087c584ca4f9a3c5c37f0eee378430582bd0dce07b42fc8227060e0adc00994508eef1ddc6be837f059238141628d8f03a6043c2a182bd24f2199498e8ae706fe358c68347798822394a3bbc66b03a6043c0e38d028e53003c924437f8e5235f42d0837f0e52168416082cf1b16139c27287771bde557495b47778e52168416082bd0a8635f411387770cca1de457391df008e358c68247798a861b9c0f683070c16515c15b477783a649e408747298e521ddcab1866b059610446cf47778eee36bc1678d548eef0b2c1668d848e531b9c3bb867f254a1b9c3bb87290d02138c2738aec8eef074cabe810e8e5339b41668da284a70b641294309861212dc2548b188df71e8c1879502881707bc0f681e908151086007823c855b0ab43da440d81e617ea205cdfd1a2605b46ba41d38816108420686fb03a619aa210c40b2ac61bec20f84208e4f35f42fc86e3a9825412210c1d31ae1102e21084a50dc6139c27284e90d96102cbb0802107fe107471a44218df6138c27280250842129c2568b4c884313942718025168e12cc5a1440b8df6102c394872708411dd625384ad095e2d342d68b488843108425784e309ca13a459d84b519a51c9e1e084090e4d1ca620e8e388e4f107473195771c45108627184e509d22cf42538b3a8817102c71e95671c9e1084335440b8816393a390c0d70b7e166439446fb8df6107c33546fb8e4e362c0e1812702b2349439084a50df60eec6968d4c8e5b004401081488e4f1cb4256872709c60cfc61b472d8e4e138c2728c2e8e4f129c2728b648e431c842718bd08e4313942538bce8df707a40e58d49024e056236ec4b3094e330a36cc51b0a1a16d2369c6c50b6d1ade02b80590df51a8e00794de8cef117c96046298c5612e435843c5906e1e7c41987d90789187eb5e82d12d6d18767bd826321dd166e2d285ab0a4d16562d385af11ad15ae02193b48a9b18d431785268a3b147422f846115491476550846317e912168fe946288570b6c15b4387875a56e2184cb1b0962319a05bc0f302f5008e13c86d726c1007e0589408802b007c00a8910803f007c19e88e2802b221c00f88e3002a0cec456401590aa07e439688db02a6035400f88e30692008c00a81a50162031c43183312c9223aa00fc01f041e082c443831106162434a9188e6803f0c2400f81530666236c33b80b68613008c00a80c7003e083c104885511b622b405882959e263d541638f4084f70b447d941ff8d36577a0e6d01b04ce40fa09cc267211103ee1078209041a42fc15f902c816f083c104820d2176407416390ce8127062435b401f8db20af400f85231bbe4982013c3d509f611b42348372803f054c139801d004603b400f8855012602dc09c898f134e147c01183a5057a148c1078027003a08242888519002a13ec2368467029226d431e83750c4e03ec7c24139a656073409c81f503f2220a0e6c01d0a320dc427182bd0a46083c10485110046147c00a899309f24d6425d93bb0c7e26941d48f850c5603ee1e080fa827313e49958027002a0af40a18523041e007410485110046147c28c84c7097618fc1d4953f027203ec0e683c129023e120e6c8c5139226ec4e3813b251104e6315862713e103ee10782091fbe441c162905e816f24141f088f88127215400f809311f2215400f83e1120a23c4a9f8894812725541f0896112a2253c27c9359265654fcb1884a50976259445b8b9512b246dc4ae401f8c3a007a017c15502ae15aa00fc139005e024c07d8153016e24b44c288cf0162007c19a81f526d227644f4872103121b4c0a5d2532eed02de0118093002a031c09c802f041208340fe80b7116222f400f83351196235479a941e816f07f40a980b7029602c49b487210e4a494c3f79367039a26044c592b5067a1e2c25a813b0365)))) (q (q (ReplayFast.packedGroup 6 0x22cc4f949738d7e15fc2dc494792e6251c1668fea9a1f07e45084d079a0e0b0c1678fb69a0f3fac160910a9a0b37a467c4d038b021d8250cc30f143133fe4d8830499d7071c1da4ce78afe1a9a051c0a32b8533961de84bb2b01335618f82b50a3636da669cbb30d1e2fda661c6f50dda33ca650c5390a7a14d48444c9f8836400a64ec1311f9d326e0b68fe8896316642584c999b5a03322c7c6df0b1d265e4cb88b698f70ca424881c098e710d40924c5f8b0202a2621cfc9187f108c89f4c378d8a30d629f8c33919e16ca617d2e10cfe195c11f4b0d8b162c322c7c58f1361308635295dc9813022c04d833304b12d4e02195c70ad52d3645380cc969716bc2d389b0968f06640f8811b065d2cee45294029663147c28885b2934700644d14b27821e0dd2586c32704b52ba6308929895cf0e5c3b04341868216b40654445888a0f3c0f84ae581622c72571c10f06e529d649082369463581c1fe4a038b4616a435f89f39362139a4f8c6df06460c124f7c065047927b654c8afd13d704c45c449e9a0a640bc1648f8293cf0cf419a89e5a3ce087c008958a934b27941be4337866e26924d3d051134e3f4a4f2c38108d65b024bed1e7043e003c4be49e38dd608f24f0c1f703ea289a4efc4e70dd626c411e49dd883e108c84149db884646e2489c41f12252766489842325711a862bf86a10a4d197668e865d0a4d275e55c830f187d2756376890a93a711dcbc7846e93a307ec71749cfa3b601da4e6c4b325e1005e00b96249397467c337919a939325ec75081711ddd271e46e9696938b10442118f6a938718444e0c86d253126fe785840f1e0526f626b8c33076d26e64dc89bb883e108c8aa49b9a42626de20e8fce936b2d4c2598b4a936713341b849b18cbe196c29349ad91ba12860cd84a0935710e496f49a98b12139a4d3c2c521f926962858db6934700840b449a19e3605c477c499f9f16107c83b499d91be04924cdc4f908e1265e19281f0932b10f40b449938d7e139a4c8ce710a1648b24c7c6130d4d263619e9680888b01ac222498b813e03b234bc5b90d2e149a4c4c54d130f235c33f4985ac363d2a095c66f0a5a04aa4c1c37d08760e024c0c099018d25fe2a0956a92fb142411e497b82ea05b47fd497990f20bec467852692ef0264b30489583e222bc44a4191847a064445781f092eb1b7c33f44fd806a015c27e4973928e3e1a27ec0752b4e1c3c27e94e692e31774a65496f9b9a0faa4b6c16903e10f0e29f83c292d715244b346b791ae1ada4b4c0410a62532c40188050e261d64a5681372bdd259e297956492cb14bcaa6953a92c7015c2a594d092c30d3438c495f914e03224aec52f078247bc1a8495b8d061a1429f88d692b3045c0154955820207c21fcc1890d1a0fe24a9c05d2c3125464a889f9027627d24a8c133026e282a4a7c8b30d95171e2e393ec929b02940f8494b8336127a4a4c01b0809126e46e849a928f0b2c167906a928b0c840d149438b0658fa393c2690e4d250643c82b6927f126449e492d925a24fc7ac826321a524fe13282691e6524f62c483a8892f125caa7493b943a0f845de493991ba128249bc69b03450e660cd8399015124d649a82cb057e3eda49acfc9058a43d2499cf13209a06a47c1493187321272497c2c5059643da496cf1520b2099c80f492ba04e3c741339080833b06740cc802a888b11149d749299182041a13bc5c104ed12c60c486ef09624fe499a92f8924f0c7c90649258c4212e426e40e781ce0a3a491c27d0b192486034806503e1247e1ef8a02881b00d4206491d8a5a477248dc05f00fa01744184919985a100248bc2c92ab52456022866a9227244c204841d1fe9244eb7690029223028c0f8490f8cae19fa367c68f0d9d23fe60795e11911181629f94fd1a56181430388e50b6523ee19a8c4282df23ec47f817502de3e0a47fcea902e23a5247dd6fb1d61043e087890e91d7043c9da456b821e15aa266c10f0999239e08788fa91cb043c59843f5821e0fd246fc10f27a523560878e30919f043c72248cb821e39d2462c10f1a8922f60878ca09177043c9dd48b7821e339245ac10f1a3122c60878c209153043c70848a7821e5ac2308c10f0c2122960879778912b043c8e04883821e4c1a43fc10f2f2121e6087937c90eb043c9cb486d821e5052432c10f1175210e087938a907f043c95d428d821e0a32418c10f107d1a6608786988dd7043c94f46e9821e20c235bc10f116919ae087920a8bf3043c90445a1821e210a273c10f0dd507c608781f089cb061c34783f889c7043c30895aa8817302423090c2874740e4177901486ff481c53b41ef821e082c35c85a7253e149a0f4c039006e3e0a0acc58d2651043e2738159021d074e280838c821f139c1bf810f1a4255a46a092a50cca35f42d08ae72e123492087c3a309ce07bc0f481d3021e138c2728d7d0cd6168429781c509a20ec4b3281170816365c35b8dab1b1a17e4301956f0dd2364a2fcc4e70d6e101c6d144e98bca48ea273c03f09ce56b46be44e790ea199443287a523d61e8c8ff840b03de07a40e9810f09c6139c27284e91afa2b9c29785650bca21e46d78dab0bf222a46cb87191b2655bc43648799afa07a402381ef0bca555c11085431d0121d63d291eb1afa2b9c943486d95da368a432c40b0f4a) (q (ReplayFast.packedGroup 6 0xfc42584cdb877a0edc2478cdaa3af122c24a83b4927b0ef41db848d1279387628d8e1ca103476c1b94e558fb64202672cce5076d263629f85832ad626348eb4cdb876e26a472a4cd7a0c210447c349178ef6245a53cc47106f129ce66d8a7314f20f8c66b4a7387be0f9453951f39ab6477a8f7d0671eca09a48cd51e988c62a7203dc46b00f5137e28992a309bd477e830840f20d5477609d81371511476e93b84cca3af1ae44f951c78bb25b028e2c5ab1bc947062d286a711c946e690392dea36f066c2514ae1923e0f9457051b183862cca8c9c1bd03e1462e08f93f28b1f1b942c74b83972a2e0c1878a90a3030ae4b4888a899e7135427c4cdb94fa33cc1f08cdaa2fb047c015517b8b76112c1bb844e8883110421b8378a2f348741bb942093b3172c2ae4913922627628b9ccbd1531459e5c38311152d45867e8904f058a43ea8afc53f119e1ae42d94f038a624dd48e548c59e06508224bc49711894576b5d811f823e046c0f8514593520e9a5d2c30b174945065b595c9151941de83b9518935316144d44c25942e2e4c1f28b9094cf299c6125127ae561f1a65ac48707fd31769f3906a94cf299c53583e11969290e5e58bd307c6287a503ca0718ba290c1ef8a48a2131cc4b21417b82f607ecb4150ef85e214c4a9450ed97222e2c1ef8b92a1cb554ca3e85d50f01434e69581de940b21fc4f14a01a40e23a248fca05123e2802861d71117a1316632b88ce98af316452083e518ad372e6e5858ca17b197423850af88e248bc6ac9420a11f2f245d48bc30d9e2bea6e5d413242933167fc8423236932ce01d8dca984b29a465983e3198905f6612817d1845192e3258155243542064de83bca0ef1edcac750598b1a0eda643d6e9190d17c62f883bca07f10248d2501f8d1a2a7a70ec50d0b652d265b68a8d16d62d64b4e8af0967f2bc45b38b6d107a2d6a510cc610769284e59f8a1307c22d224cccb0717f62fcc41e8bb491d3288470e8a2111d2266280bc8c307b5402e5e98a1f07ca2f42244c49309120ed27fdc1f3026612e43594fef8a7e233c2da4fed89763f7693b86ea9fb326c44684fb780264a9a48dc019123507be2d781ee89d314ac27443c5895a0f1244fc6f1113d22ae0fd88aa9eef1bb47bb498d852e2632215c60b08551ece06d87b299871bcc661493183ee48a20cfc19f12610abe0af82ae8cef1bd433b459b9f6e166a196c6130659221603588849f6f0a5c00a4f8b8b52168c14b80150a4d09ae18a826a831b07d40c641db83e6076a2fdc0350bf53dde18791409edb15c491e4f6b895e46da594c269165122feb3f88be9ebb481c3804f59a9b22f4279ec8b90ab93cd6a2280ec993f105464f45f18be20eda64fc419193d3cce203841b1f953cb64a3944887530ea41db4f2583a20baa78fcb8915320c2c5cd4f15830e4fea786c3052cfe22ba67fccff04160c02781c6152bea4832774d29d09452346b3f88d0911f449c7a6914f226e223c8984ee38b76112a752c5bb086601ba462c86d11892ce625984b5167113ce378960109e53a4632a86829d0f3b8c0b68fe48cbb19742734e81ad8a0aca696c2391a5a08da73fc20b0dbe26c43744e7592424922739c0b9017e00aa09fc13f028200aa736c77125f939ae061810698570b6c6158bd89ccb16942d58e1090b300e442c4e638a962b6a730c38116b9396e2e485cb0a9a589243bc6eb047119f632b867d10ee1af431888b910fd2b8e2668ae29ca752fc2fb4e4f891a133a726d0af2362365c83b444797522e645e08447177d39262ac8d149c8f10cc66e4e458a5a258a721cbc9178612dc57d49ad86ca0d9c4d6477583361272012c0250eea12cc5f84e4183ca02a44574e3f870a11c271ecdad06e938ee2008028865b0cb408f82ba9c7316a42d188d7130e1ae447246378a7e18da71bc6a52cb138d61bb815a9c6314fc6f24e2f952e2f245cc8b87178638a60aa96849c4b1bc49794e238e020df270fc0c31c2b4ce40e54e138a5e38a42b14e118c0a261a593d33924be2c9a706cbe9154e116c5fb4e0b8bf20512702d299005125b641f896c968712d42598b0a804b1dd40128b429c03436c13190649bfb12d457e4df7918e5b6a6f7c01906e9379645286369bc3260c2384dcf9b9e356c2a5900e854f04441534dcf92ce25940208f129b9b432c7a88263209d372e01f8ef89b8f4394b6e8f6c9b633da413190e09b5f173cb954dab89a632426d1c41f13b5042e2a5810b2a25225e44b90169b3f0b5c9234d9b8412150c2a6821e9b33003c00c923304410fb61f6953a9b2f01046bd4d9384ca09a479e4d8d8a6236326c7c5f92cc9363601995fc9b170b640a44d87ab2a4a32394c21f23ce14243944d858a12145431b43a98752123c1de4d7d9dee103c7744d75857a356a6b8c53d026925be38c83c112dd02562bd8095078247cc38c4d6d9d7e09947564d6ba18a3d2c133913c9ac3149c4d888792d1935561e095171cca0faa6a7d063232209a47b04d4d9d123aa41348edc9a932e5455a846518ad35168238f4b04d244f26a0cf1f04ce40a269bc259134622da69acbc3152e116c5df4d2d8a1252f2694c21f23ce142c00883a49a4b431c8a782671e9934865cb8aa706222ff268ecea51a3a099cb9d4d1d9e2609947984d19a29e552c8254d1585ae0c12689c5a30b52) (ReplayFast.packedGroup 6 0x349491683dc82df10844bd926d04021a140b782e5074505be936897b0842199410084bd1cd248b40b744bd9dae453484d854b1ac50e8e15e84bc82df0af40b78d5b1d6105be15e8d5b02dd08ae0e180ca82df41ec80a80570a6a00d492d96b50f461eac07791e10e2a0a6403b827302de08ac16c83a28ebf26c41834421840249b44bd8a010ebe0cf419d8e4d057a3b5c8a68f6f2a0a0b9417182d708421e8c8a88fcd21ee0bb448b436d985a0db49e68557060d1d7e100926d12f63a3476b914d2136015c297875f04e60a6407795a68ebf5474ad0875e940349b41008a01192a4b6c75d8d24992b49b473180ef192a3aee100926d12f63a3619d833d1c9b0e0475d4c959dae453c64a909a9a9f0c0c4428300940328044bd926d040248b47468214940328049368e4d0f5a080414883312db622da500d26d1c9a08043d6897b05320cc49458a011a9d3936936897b04023934746ce8d1cc53aee5e28a9717862f1c5e487dd15f53a361c08bc5152e2f0c5e3833d17921f74b228bba9cc725ec100833b067a0e045e28a1d1786390c9e88bc89c9b0af476b904b229a453c1ee95ef25a21d4484d91eb0a96534c89b44fd81622a0225ec4fd01de39347318eef097a42ca731c2690a6e3a34b7e8f2a9c9b3ac483d9015192b14d409a44fd8f5a0af414c827306760cf4198928b1ab63ac483d8f1b202a063c27e83bb016212945838b0527a22c2a4fec5d925e125ee4bd86830cae194c4fe8293047127f64bd82011cd21a144fe926d192a0884111802d1d7532561c082bd0676398a4fec97b04021a0c3298651052e550c2cd833b019525ee14b926d040239344fe8c9525b625ec2c8838125e925ee76082e31a4a25ec1c08a96992b27f4726926d192a4a5c016804d1d770a5c1c085dd25ce3bb46bd8ebaa5cf2a5c50e94a71dc132564fe8e4d0bba49b41008381192a3eac76082e312f62a5a7d5c293066251c2782d2e7152d25ee782897b02da099c7d552fda5b24bce5ea830f1735325684d914d1afe3d324fece4d040248b428489fd052e0a4c19d9579249127f67268381040249b49168215256602ac14b954305ae0c0c19d833d24c232544fe830f17313b067778e8d04ce3b02726d26d0402393496d92f30f5a0e042c8829725eb0cec198833d25e94bee0798a1ca5eb2a5c50e8bc31c862f1c57d962117922ea437a80b126914bce1c080ab0402393414b829306760cc4380957901965c2c2fb85910b5a0ebc1ea89fd192a2f0c5d48bc91c862becb1086f52691325664a8cb11952298ca058b2c9edf356c8254e63852e177450e8afb01623dbc78d8f2b1cc63a32726ce4d070249b4100833b052e177450e8afb01623dbc78d8d971e554bc6075828ea5df2e841878bf49c9b08049368381052e0cec055833d1c9a173457d8a1d17862f24a058bbc9c9b0a5c2ee85f710f63932973cb99061e2f1a726ce431c994b2e61681eb24b2197c18342bba59621e415d4e638a62398caf749fd93fa2a1c5658ac528162b4296dc27d0662474a96ccaa113ee2a0455393c715354b4613e833128c94b2e94682ea903b09f440e52c589ce133433152bb8032068c4904421ae96108494b4dd3801e374a15dc2eb1e4a0aec00980210236255406352b993620c0a09ccf23027240b295bd41305314ad6297853522ad4ab601a803f1d314aae20c841b1fa94a9e19186a692332464a3b4acd959a166456852a583ce0a3a8e9cb0d29165a7c8e984e705fe265a950c11f05754a7e0d1810ea51b070c682c0491a0a051408085f8935b26b495752898182013a7aecf5d25bd49b6936851ca4075dac9018dbaa4df1664377890aa4db3a44205526b85261c022d0c1010b41499619a8b848fbb16640fd86f5096e1f74b178e250fde19bc36b96e4a4bb17948a74ba5974a2a941868a92974b0c445d24e2d9c5a2e5292bd15b20a20b441638fd32b7a43f2922c243176508061c08200a47b3874a7e522b85025aa2914d0c5227a09948234ce1a27e0b1c823478f95e255b45b046398bae0a6217bc8c30f0108065ae8201246608049228b8704024e847f1861924662f1c54b8bc3042a412c37a81fb05ee2efca0786388e6748a45c34639a45e24bcb788b9885ef2a5c0fd8bc70dea2e1c10a8619296e5794497833f0c71080692b8665247a4e8470b927f0e66177414b8683002a21fc3c782152096453446b8201170e2a5c5cc85310ad215b4b1087ff05ee152c3a6829f21ee473c46f8fcd066657923c7c6830caa34d2399d2570cca48f49d0922b1dae412c8a68a9717862f140fd8ce105ef426c5c3927f1c2e1a0c43f865517322efc63782f7140a1e3c00d87332d7624bc0bc4ce180660bc402b854b0ffe200c8f08713045e338403a5257970e2a5c1858ce3173149461998291152a4cb4547523d8d0a48f4922cfe322a22d74922914f042a087c8259151170e0b444ab8fcd022e094c7a68263218e250c18f8281115149167f18b5d042a087c82582691e9a4914ad88fcd05a22e1a922c297226e45342f28bc4a47f1704b73523d8d0a48ce8b38bc6a4572a5c2308bc2a4532a5c1858b98973f0c2c5cf522596ae486e546830b16b1485e08f82b8831f063c5e9521593520e9424a83d103e1484646183d4a4172c2c5828a810d262bda904cbf507ca28aa8fec3a9107d476e94592068963))) (q (ReplayFast.packedGroup 6 0xdf42338d73003255e42f84839a31210447f44521886a232a210c345030e06321d4c40f084105be5538a93152a2a7c2908a9c82c7416468e415b88de26cc227402582b605bc0b1802482df05bc0ad8025052e00541d48e390c0a19fc32886530b363c7a1eecba117220c2c55043a982b605bc1498025052e17dc93083dd0b92172cb1280191b365aa491288392e423dbc48b83a91e6920e600c800f24c20a5cae380c91e6a1cca1eec5f724c22694399416f82b600940b78163aa460e1432b8c2d02c6057c341867f2afe0c8c43f85cd134a11ba0b7c15b02de0a5c00a80251c72399441c416f804a05bc1ee46878d7a0fd21eec15b10720f74343483997122e6c54c8bd11c522f5a343c29324c2408c2e343dd85260a5c2ee95b107ba2d7c5b980cb06662eaca3282431d010f761498025052e17dc9308e2f1e6a572c4d2416f8bee0a5c00a85c90b96005a0adc0251dda0a4c19d833d066237842c8815b0cfe1944329859b1761056e0b78331067a0cec14b80151cb60af42ee86190c6a0fd4343857f07ba26240ad8c8b25b220e46d580b116162be4b498b0499170d841b4846e90730cc419e92d9197a588441c8b7b160a2ecc09984b9191539063b0921101d20dca195c32b1c99379657e80b1143d37860128dcf852e00546e6ce5b0bed36ae5168839144d08662b8821893770cc45c149b79b9e2d9a350c9bb136e3f522e3c2970bba287424bc2d113fd0096012847702dd0aee14b85dd13fe0b4450f4025804a125c15d85f5052e00548b98b830b4a16ac14989b113e6358418183070a2a0c8c0f5921685771a8415d85c692e70c0c18089b103d6160472045c785ae125c2a0837d070217d419d833d252e003c2e394bf29ba25cc2dc88e50b0210e41ba86630ec207ac18045c78022171a350c2bb092e17d42c88eed06760cf419886a117632f445eb8afd107a2eaa350c33d06760e0423885ab0b4a0df414b801506ca19743508de50b36184c17548d583d639022e3cdcd07010d06584830f15ed0aee1c08471092e00941be8c2d06be4acc14b83410bea56ec19d83310b8e471415d42d191aa0b440798d7f1d710b46744803505a23c9a46acedb01e63d42350c5ad1bd236aa012c497070217d414b80151762125c2fa88d516764cfc2ee802513fe0a5c14986a117122f5c5af8bd51eb2188c963957a8d43125c2fa88d5167600941c085a50b561a84238837d07020a5c00a898306be0d94219865d11ba33740e381b9076a324405081f08d430e0414b801506fa16942d583430d4211c26e7c3e116c11a861b286a10cb9235624b83810bea0a5c00a88d517631afc2d185a9217923561be838111aa35448f88e4708e10b462a582d093ab2edc50d8bb913aa2ec26e6c4711b5716941be8297002a0d7c1b2865d1b561a7c2cd48d5804a125c77682bd0b221774149833b06624d8c59f8dcf1b990b464b38f50804b125c149837d070217d47768025037a5afc1be810f05260e0414b8de111a9009614b887b256650442ee80cb0b5a0ebc7778b3b2b620d0c99480251e3245547e782d120993bbe2ee82bd06623c641ee907b1dde2e041218bb8a0f7356c80e4eef9c5612dc9228b7a9c572bcc1218af8997b0cf41988eee93ff44ec84b8d7f1e95171e5e58a1f17a22bf49e38bd6892f0a4c2e382972a8649848118b5f092e38ac7b7917306760cf44ff8cbd05ae0c0c97e4e2b8bee1724051881913062a2224bd261052e125c7ac8d6a892f498414b8e2b092d408e2fb85c9076e3cd405283a89e6b0df414b8a89021e260c79a81f0a02b28645154e81a1962b5c8454adda2ae427c56bd2ad1af52b4e01a8d7a8b8f27242e3847093eb44ac8ab8edd13ea4142544c5f706fa043c6b949f592d23f4a2e3c0ab1dda0a5c61685c717060a4c19d957924c2260c19e833111aa0604add8eef25b24bbc448920b1611171e6168eed052e177414989f50d520cf419a833f028e087406595792e1a4e9c93089831e6a5acc46a8e81018e004c01681a309820ecc1c185c722c2269c1bdc35106f6259a4fac9c9052e17742fb926106fa260c1b384332d66235467c81bd2b8e3b040168cdd0c760af46ad904f1af6403a410c1fd03ee27d233ac8210ce927fe5448add13fe2b5c9e38ad28577341415d4fab9ab641cc2088f909edf3d64b904cdf99be451a37acd5b208d171e5ca8b8b16de2e4450b86f50b8d3cae821901d208e403c04a90449e33356c8264eef97022ee45168be126322fda776c45113913b064538cce9d774a4c2b24eb1a7261c0c06a8b748a6f4524bb442198a6e489c10c4e8d9dbe0b4474c4ba58c220ff25c1cba5170538f68ea823502ce38f44574e6980364aea731c1f50b61398650e80b115f539362c586a69c570a4c7d5939e9a8b2f14692c59917913386b4e8bc6992b1bac73a4a01ade63d42221c4431381272627d816e86db5e2c1b6497b8762032a49dcce121e9245e49d8bc28f1f15c459445c5961a139a25ecbc717320c345c3406f86ce01ba24bcf591a8910868118f1904ce41ca12bc257051d0f7646c8b6715e22db45ad85c5126105be0b78e6087472d9c3c78b688403125c0f8416f840249b40b784210d0a18cc30c859107022a5c5e18bc903f638aa0b7d26d040205bc96d84211cd20e8c342863312f60b9c1c08a97178a2f242cc89c88747) (q (ReplayFast.packedGroup 6 0x35145ae4625926a18928afd33b051e27f4a0d50858dbe457a75acd93210a14cc8434d938a6214b429590889a833ad46a08d931d69463e833919b04ca43728c4caf122c32db425b8b669e7f099479f51498aae0dd20eec6f109e903de0ee80f6a28f03cc3e650bd876a1b62293c8cf0a4d42ce50b8b8b07c22e4283dcb45083a284a0a1c1b9028541e67db88b4a0b31a3c7124f898c224b1218dcb5b16da2d6418d8b6a9dd318845394ccd919e32fa4d9cb4313662fda59bcb3719993a96375823e9c5f152c33993be9987101c7c446ad8dda1ab24c5c2f903e1044e0a4945d02250a1e143898a997b11b4341436186c2405a3c9c37d0e020092189c7930625077ea5d81df0cf6233a390c6ef0e412b0e14b85b4832703a49d640bd817a064a12bc4eb1985038e07182568517161c145493f814a24fa4acc20f12b1242600a8297121128de3998e2e8323082c0c84229859208a251ac8dd1dd125e60078ea4869f15441a7418d8692063244ac20b112923ce10789788e430f8c39043638bb20d8c57341db868e076a1b1c36311e528ce51b8a33158628d25a2cd5b20d5284e6ad906486830d045404a1183ca07ac65e4a0d942628441f28a13141a2842507cb45096a129c507503f8ec61edca9d5023802247d280ad22b09cd044e089844e9fbb48bc2384f6f97ea2e841878aa09ed705c40ba8e9a904307ec4104f358162300a145c28b2cb52476337891c9ddf4f9c8294ee386f20e0403192bc9d83463cb6786710ce6467275dca671e593a0676f840f1da9399608f82b288ab11545f384571549115622a91e89cc3496496f828e99930d842ea83d4989b33246264aeba40e1c045754e4d9c9a00dc01e8f169c9b3e1c01c8f009c8f06e441f4201886e10d410048f391e60f6a71bc19b14bd38ce6f494f51dc52b9e01588f315cd38a62a9947c9bdf23cc22683d69bcb39a49244de181e6073a3e6c0790f9a0fa26d5c87927fe1d8258ecb1b14160f9458e4cf583ee13d24dac9b5096a12e467a4d838de617ba6b9d1b906f906ee0dd8dd295d70f5c1ea80e92e150286050953095bf28745e283e51785247e48f8adf07c62baa67bca730c4629c2661ccc30de21bdc67b4cbf997e139a479c0e511e5358603283da99c3470c6444ca387b603946514a0d87be283266dc5c10b7e2dd2664ca3f07ca312a0ddc1bb03e132fe37585da997b02a42dd4c97a3aa08ec4f94c9188662e92532ca65195e0f8c64b4c8b9fba49225b9cb7319152efe5cc8bc915f6338454b4b9b977e2e6a645d78321052efe20e8415207d2e6e8d08419080e46a25bcd187081e46625bbc3b5079a3242196c23914ea0cb4375412182425ca25b9c41d081241d215ac2b52d22237a59ed20528fd2ce601d8f169423284c50883e316792cd636f86e50cb92b7608f82b69513504c8ea89fc8a4f13342934937a3aa0de238dc1670cc20804a10459f8e36167a34ec2390dd61a7411c823714ea1bac00c801b126d29a68d68423081e3fc2530c0130042562c1104a5f91ba128a4ffcd3f197e2e524face3317a126fe4e289be93ab015c2a58eba936712e45824989a102006400d929e92234e6421845c794d202c459a401f83fa007a24bcb3920f2332222ecde516bd10867308b5c87f30e6c4d8439fa992128a168c09f12210abe1328fa6844b004cad7416f822e22a2012c16f055e00941128bba855f00940b7839f052e00542d585a511ae261c2d684f911ca181425d860706624702112c46d070105be0b789c9092e08920b7c16f044a0abc19d9172855f0a5c0128225073e05bc14984f90d922724233837d0e0a5374a5f82d1002a13541fc933f25d20d0caed804f055e38dc087802b073a0dd21fcc331094a2d7c5e68afd143e2a646c18b731756055c210416f804a0e7c2d285ab0b5a4cac4e48225052e005414984f90bea129425d83f902de119c78243f9936235844f983030a2a4a9a0b7c9c908a216445c195bb066205bc80a8341016204cc4ea81b30e7a1db4137824316ee2dfc5c08f6b16f10b46168839f8b8e00944e4846d1776009411285c7139211b42348451073e0a5c00a932b08ba17dc1de8e5b2c4a129425d87330c320e140a78bbf16ba287454b8afb17922f040fc80b1031213641fc45c78b8e0094aa189b3060e07944c48bba9367171c1128705a5e62a622e3c9c9073e089499092612a86336c79a849788e630b4782439f8bee172caa19261073e550c012926126420a5c27c84a52b72072425d8b5d177a287454b8b7115f62f042708349031206340a78155060e2e621cfc225004a0e04236846706fa0dd4007801911a20a5c5c1833b2af10aee1cf8dee844b0aec2e38225004a0a5c2ee932b0b5a125c4e48a09143a27dc51681f308da119c5158a230dda589a2e3c22505a3009414b887b09f1089615d85c7004a0a5c00a85dd26564c842fb92610b92385cb128e5b08d211b40a3941b044a0edc2f88ce513fe0ef40088019004251141cc82d1196a29844a8870514bd0896b3e822513ea2bec5c38e8116ba04ec1328f8293130e042338a888b8f171c15dc025052e13e4adc82ba8b8f26242e38989139200949908473185a13e49ac85f70b92498499582970bba55e47388d05070e4b5c4d9880d1d8210dc66e49b39e562d2456e82651d01262601285f70b92498499582970702) (ReplayFast.packedGroup 6 0x397c882824f2126016c07780c7208214c408181051e8a43fc16582311f861c6402289150bf2050c88381c7039e42fc07d80a711cd01d688e910b1cbe4414127909300b603bc2a580c7208214c47668deb006601d4b7e89631ad21c3c38a85e723c22014a00951102ba0c3490c4e5f81de093c84980c72082397c6b88ecc9cbf031c820911d049e424c2a58531020a3d14a9d8d5b0f4a47ac94390ff0ce62afe188830d222e0ddc55f8e5f060537b62988ecd00ae52a487f4deb81de093c849911d018e41042988ecd0066015c03a8715100a354c87f4bdd81e635c24b8c2bd018e410487f887d2b623f0a38bc0592f3115d60308de2849f447487f80c720824afc766853112e209f485f82730aea09942b8951f0e9e47dc5ee824f1e8a001c99e457592e209f485f80c720824afc76690ff0aea098c7a2928d1f860bac0b682cb152115d688f897104fa42fc0639041257e3b3429882732a3e1d3c3ab91f70f521f9c883857516ae0bac6c48579aa763d122bad2bf1d9a25c413e90bf04e6031c820951f0e9e47dc3f391070ea247ac3ab8713223e43fc2988ded1bd60b2c7e18d891e8a1c5c12785010af215d42b385650de619a4188938901e601e295fc97104fa42fc06390410a6235747a282631bb944463ab87a92a751dfe298877f2a3d05fe298877f02fd25c688889711d9a513c95f890f228243fa4b8d11d018e41043809105257e547caf9875101de25c295fd34b1e8a031c8208263269e42fc19283271929444606382eb057a4d2c7a28717223a031c82091111d9a4afc0778331269e2162888c2bd223a031c820935101de44429a8c2bd223a031c82095ef0ea225c68f58970a2231c44888534f818e41041348263223e4d8c85f4971a23a031c82085310e0244144b88298a69743fc88e80c72082357476685310e02441402c933da9524cde9468fc2a2231c048824bdd84e609f49a847178122023c38b9106818f031c5ee821d1e892f7687f911d0a5e44447668bdd1f8605b499b86fea223031c9234bdd9862031e06391111d9a4cf488f90ff223a14ac5ee82608e2f248c85f40c7a2223b340638f45267a447c02c8057220a424c380827322161c5c96d90bea22344749a5933d223e44449a75351a94642fa9a7cb690bca442a9a5d33d223e031c7a28267217e4b6c849854b2216446e2f28964a2230a5c2ee80c71e8a447401d92b11af6424a063c0c7052e4cf488f90ff020a4474766910b0bca2a8c5eec16d0fc5031e19d9111267a447c025911d053248b428480c7013a441cabc910b240e17945ee88e9078213ec9499104a2230b8c7e1911b2af2089491685090a1a49c4012823d082248bc94c9110a2370b8c7e181c9083e446a99ed33d25663d1243dc87b183f0ec43648c1ea67b43fcaab87e31d9a05b499b911d00f21c543d59504a66f03cc88553358a6a167a999c10303e120262958565101248ea441c0432b8e220a118c54b0f6a47fc38687590ffe08c410b830d05e10dce32e8372a64f00fc01d8f0a9017139c1fa93a3101534ee61687011a750f4e22883d315d94c7e7c1841120914c76576847104292b8e21c8ae2929f144c28593a3129d4c666db9318933b2e944ce53198146072a988c43703e14c2e4ba86caa6130db4a105307a7fa0a2c2734443888607c278ecf4f1eea0b3478e53038662068a6bcc263219519c66bc86730ce2421a97ed299173533c60d08c2119e207c27fccfcd1ffa3fe434294aaa5f31b0c7184cc38836330a97ad14b287e4fda979d26117a513660ab84d8a5e3062498150819c1227220e2c1c51b1d22ae30c86848ff3055418588aa8fc321fca9f83d909f21f1c246933b21020c8ca9147d78cfe17dc32886530b350766324868d07e250cc3eb87d90fc21fe40ec92f8a53f01f494f52ef87260ed273cc5811cf14b9614b8bf725ae2a9a8e8d2e50dee4742972cbf30de62fd20bcc46503f64b940bc52e7838a341296cc93d076e033c27348bd8bf2050c45e501584d2411a6edcddb04293c269fe90149df70a5c44483b5077a16046e14ef99df63c241328ef89967010465952d783f605dc39887ed09e20aa437b8bfaa5a3403c8299043246a14e4aaf52c5a3b203e28b4c0891391429601c91ca8593298c0588b2c854b0b241524d6184fa4b6c9cf4169887605a211fd48d1ac208fa076c05d01d931be63790a522d14aee0fa8720831f063c5af529180ea4a44a8852a78186341253bc09b14ed4a7eb26802aa5270dc42338374a4db1afc2d3865c90332c3440c84e6a4b3154cb7c5245a0d6467c1348f6882d301ac0b45197a32e3d8c134906482b3056461050b188e25b0c23b4437886e2702195c8790656139a637c5490aa242c24a4c94906e92b1e6378ac702ba2afa331c54b04610fe61fc858e8c1b10fc2ab860d0cc5489eadb8566a44b09a4854520b8a22148c19f863ea40b5be427351f59c760baa799c4d30732135a63acf3318e90dce26683728933029424c954ea3d302441c751a183ce46828edc66f027147168ed8a88997332e491751c38a16028a605d64b2b3a302a8d0c86d2341454e105806d00554326864904d04ca454a8e0d0e104ca41aa8dcc1f7272946b64678cbe893312641d34cbf8d7e264c1428cbea3432704b488ae890ab142442a48c5918a48ba227cb35089d0c6e18d8b56926b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc2cc8be302ae2c140f9840b136604cc7fd817717661cbc1988811172218aca114317835201fc0a7953f112609dc5f18157160a07cc1488b7b020601c419e8335248e19ac5c88bb308161164121818702ee16c439742778352053c449807f00fa54fc082810304ee0cf42058317096a12944568af50616129c57b8b03121e1a6c3f2894a88b304cc09b8af4862f07ec37b889300e213c43f68731062e243cb118177162204cc1858af4862f1bdc0fd84f10fda1cc419a80710c5a1af436286c7242e490cb118177077a27b213bc1a9029e224ca9f807104ee38345858be902ae2d0c09992e484ef2d0c2cc81a903f61bdc0a78893052201c414b8277062e2c04579815708b607843c192d715f20b3c1988af4862f06a40a7889300e20a5cad9831702661164228845b19c62e7c5c6445983f61e0c96b8619121e588a18bc1a9029e224ca9f8071052e116213bc5990352053c449829100e20a5c13b831688b30cc42058baf0266055c96b431783f62c04715815708b60cc496b8783059e2bd213bc1a903f6053c449953f00e209dc198840b126220f43f68baf0e62055cb7542778352053c4498071052e27445c6815708b606be09992d68353053c449807f00fa54fc082829102060a5c547888715462a3455085c10dee06bc54881a9033a0cd41998aa71502166425b81f721ce2a641ef8a9b04ee0c5c1368241266200ac94f8b4707b60ddc93f4317954207dc25b82cd08161e0a13bc4b70ede1db43f888351262508c22888aa8353053c1488a8f020a2a3414b8aa300fe54fc55086f7035e040c54a8317035106be14b8aa3067a06bc55341a9952a2a040c38a8d151e090c9238a9104ee19ac1a185b10ee64dec54d8d31205240847bf8f0f0bca0b3c0d4902b205a1b0c8134317852e2a8c55086f7067e2a9c25981e084ef2a445468a8f152a090c16682bf04ee0cfc553868f2c8e1904287427795220afc5468a8f152a090c5408187062e1e6c39f842e829f0414148810300fa01fc14b814f08b20cf419f924722822e0c3358335110e2a3c5518a9115022a540c382430b621dcc13b937b044e2a6c8c588d5153116c63b58797062e0a6c15f82c10c4a09b42f28f8e88b3053c1488297151e2a945518a8d154e1bcc0d78b8308b22a54262d32d00e6131222ccaa7154a0a44547829715462a3437981af1522188c2cc85c10692221c081807d00fe067419981f1150219ac0b38a9d0c921164550863b027659dc8048a9f1b9216da22cc1f7096e11643c144c58b321bcc2e0868f0bd619a426241af8b320cec1988a81152a090c0f08c29094a13e4550414f852201c414b814f062216c40d784550d660cec1988af9176a2d6c5dc81f30fba16645d984fb08ce04cc4928baf221220ca359c14f062206bc5c28333029e0c440d784551a42491c081807f15ea19ac310863b0266356c7c94455867a49920d7c14f062206bc22a833d067e2bd22d8c45109f616c222ac1af029e0c4414882970d661a3c3768455228237fc5b785990b824cb4262807310591156376868f05220a5c19d8b0715e22bcc2cc84550b82131426d882d8cd217aa359cd2106762c2a22ac291052e115427c84a506762c1c0f08af288ab0cec58241af829e0a4414b81a5030e115419e81af23a24b344d98b6717e62dec0f08bf68b6311445768465184e3dba0d7c071052e13ec27c845108ce1294099818703e606bc39d873102ee055c5f28be916c61bcc2cc86b288ab061c0d28315029e0c4422a84fb08a2119c1a18133171a5a843248841171d11560a78311259a2e420a7c297105a06940f9814f062a11545ca890d1a4216c45fa91d108c24b7421745b189f65a842338bef0b622f9a486c6a9068511560a7882d052e0cf45fc8b6b17fa16643778ffa829f20b4081807d00fe25c45ca8b83121a2edc0ce81f1029e059c22a83351a4111565ea813103e601c422a81770e5e1cc492987ed12622fd46e4940d17dd25c61988bb691ab34c40158ae7072e23546524963866231f2416c82d176e0ccc584482d820a0a44081807d00fe0a5c4868bf916fe2dac584833f17fa1bbc0f084a511ee0cec45d41e18b8216640f04813903e5b222f5c68f0de65134409882d0bd619bc357481d85b655fa402c1fb27291e863b4957f2d191c263708e3524fd1a5e4d182d08bff1a3c37884a92efa4d122f0c0712db5163e93f8e17140915e613e80ff00ca01a44cb447d87620f0e36183c329ba52fc2be82a129610e8613e87a125b6207423e967d10fe4e8a150c53f04620fd2127cca3074108c62bf8696845b23542c7830680f321f40b6807881f714ec01994c480f31c2403c40c780e60a8c15085030bfe18041a281870aca1d0c2f385e080eb031c820824f2126442c03a8ecd01f62f747a240fba66e031c820911d049e424c6f68075818e410402080fb1e8a031c820911d00ea14c46ad861b12e103ee87f80fb0462441c1279093223a152c06390410a6254ec9f387a30f4a098c8f091eb217e4a1c2c6830d045908c688e910b21fe031c82080fb049e424c2a585312a761e8c3d291ff23d61c649438d53157e441207dd11d018e410429891110ef901d688e80c7208214c403a80fb04621df43ab81050f5215e2118c075018e08c482040fb80ea031c82080fb046300e40828f4481f70af403a911d2216) (ReplayFast.packedGroup 6 0x374205ac0ef045902a6148858c814b03bc116808f218a432c84590cd0a96446a017c1af029e0414081807d00fe03bc107802f06ee029405485b1016a044c046917c8227044c1168f511e9617947a941138226487c0ce822da56a4f120cecf4d08323d52089d70d278a3d447938d971e2502d66cf8d1c81530414017814f014a0ddc0d7807d00fe0edc08980a90f02241c70b8ad5226e08b497940a9841e040c08f802b020a02d41ba81e50a2602a418f825a822701fc107807d0206053c017810506ee06bc616835f016a2844220831f02064a843058536816b083c0f8819d016a30b48a48306816b4a84a3b85150c1e112c1ba40a5814a00bc0d7807d00fe02d41488942816b040c082820f023e00ac05a829701520a44089974b1c3a16dc0e888d5185a0dd2089d6150d9242f205ac20f033a0c7c05440a5aaae00bc1bb820f029e0414081807d00fe0a5c2c085b1023e00ac05281f1016a0e641d5933109ee22146e1868502260c8c14b8291066a5d2c9024113852e370c08f8361067a0b6470e85b32c3a0f4c10a40b5829e00bc1bb8581052e39e42da84fb0d0a376a017c0b5035e053c082810300fa01fc0778113005e0cac7a5402f820616c4017913b213a44a48ab91331b3e1c64156904e805f040c2d896b9020a03bc287912b227a427c89a8d9f0406016c048871907820c5c3da87b123fe2a6c5e580390e3a1d6400687cb0ffe00bc1dc80b30efa04b41f482f1094a05e2287c1030b6203bc287912f0122367c823803904d251a4a6d450f820616c408280ef1b3e143a2d8c20f014e45f2287c52b062e00e413494db2a565214890432b841e3d447a38f531e4e179408f896f0056029c7a442d1a09e410c80790450a5e2582089c379016a053c03f820f00fa040c08f802b05a20a5c08995390db216dc29f8103086e337419e93a482270de405a807f041e01f4081811f0056029c0828297076a044c2358697121e182c29f898d28cd096e148825a85370af466c4113816a01fc107807d0206047c01580a72d720de4089807f041e01f4081811f0056029c08283b505a2160c14b93590976119c2d9869705fa0cac140928082270de405a814f00fe083c03e8103023e00ac16885832aae06bc14b8471084e110414d81132132103c27fcdc321410a6e82191251ab6104415e88bb1f89044e2c1961304e658fa05ac07f00fa053c0d780b5020a0a6c2c895570226083c081811f005605fc107811f005603bc0f482ed0562109c4b6819d014a39946ba8f2a85630ac48279043201e14bc81f42b18a7a54640e78d2e83d307a48279043201e14bca3f8275a9d254ea0f4c53d2a32073c3d1908b2a0643020bfcf131e8e3cc479380952a323d243d180a523fe47843b1947f084e0bb44b64113a08e425c8918f4b22764314298803900b6023c13191cb09fe1d3c3a8827523fe47848f5876328fe0bc4a6593e10f22360a05acd9f029e041407780b5208e3d2c89d9425218902d603f807d020604140a781af016a0af4107811f005605fc0f48add22ba452c4b6860f022633720f4c14f020a34740f48b5e845b49748a641e983d202d403f820f00fa040c08f802b292e0af411682b106c30a5c1489180845b0af408283bd25d206bc616820f020601fc03e814f023e00ac1cc955d2c2a18fc66e41e98206053c03f8105016a0af403e820f023e00ac28692170a8a07a41cc83bd24f21b1ca9f833309a507a668e8b5e82ff083cb5680a518ee143411640b581de04140a78d1d00fe083c03e8103023e00ac046817f1b1602d20bfd1571ea6216482840b5816a3d44393904e816b179405a817f1e8d02d60f48859016a407438e880f09d105fe789817f1dfd09de105811f05f2253401541af835e053c081807f04ee22ec1b082912682145442a832686c301fc0818277117606bc03e814f06c248bc11e851510aa3374436820b00fa01fc01584030882207a1b0c20b020601f403f811f00560d8411e851515b90d860b3881322f109de0d7807d00fe09da193c9c119b909de105810305220cf4198833b289e4d046458e0b0a1236140cd822113160baa0d7c10500fa5c1c105814f020601fc14b953f04ee0c9c148944f2682195c458850906c200ac11085c5081606bc4878d1d06760cf41738af11e66520c499440b8ab2144c65f974a864f14541489340862f41447899043208a17946aa4277857a06be03e9707044e0a449a08c2f0b1e349c28486870c7d06a632b8cd1064e0c7c921414f829e224c03f807d2a7e0414081807103520c5c13b88db16ce2d8cad486f702ae2d9c14b840b067a0cec5788b43035d102e0fd8b57026e05dc45d87310fda13c496084a511ee2bc218bc1a9029e224ca9f8071052e2f945f9815708b607ec18b833d067e0cd45c98b0708b22ed425a8177261a5a1a18bcbfb09664b5c0998137160e0cec5c94277829e54fc148810304ee0cfc19d833308160c5c1ee440b921e195c45887a0862f1bdc03f807d029e54fc44982770816041419d924706660cfc0d48291020601c414b88bd1cca34dcb11831706ee143cb1283db0b622cc447b84a525ae04dc5cb8b8503c22dba2d8cd412e4217941ef90ed0c3e2f84b498bac8a1f181490587e51a825c8447b85e5094a4b5c09b8faa862f1a1430287ac84ef06a40a788932a7e01c413b831717ee)) (q (ReplayFast.packedGroup 6 0x4f9c18b838b20110c5e0008f93075e3c2c1318fb125160c7c18b444187821c64a498fa11f624884a9b43d78006401c0008f930a623f5422083771fd63f6c2a483d70ace532c2ee8299282623a49f384f91ab6290c5a9831109923c2c27e89f687af11041bb8fdb1fd60f5c8048003200e00047c985310ffe200c8ff87a92a7625747858fdf0086351a220c0011f26110440187a92a31110680380031faa1a147fe86730ad213ec9048fea87af0f5c0008f9300060e2a1ebc00127ce3e4a000d007008e4a5c8048001000b17947f54001800200145e2423b820a0222002d007008e4a5c804852b000a4c9c1e983511f621e946b091eb05d23e82002c00300020a6413990071aba36547d04001808e4a5c80490070a5617740008fb11ac23e842a5896705d24c9c3ff899123c209cc0024001a48e484c1eb8001008e4a5c80490070a5617741e98047252e4024803852b0bba491c3f1823b1aba3e8417795d28477011c94b9007248e082411d43d7808e4a5c80490070a5617741e9924704120f5c11dc5490a963f6c7d080630e0208ec8ea8e3d2a8634521ebd0070bba259a1e9c5711e164c9c133859e87334acc785438b84d22d4c78543618086348a1adcfa10dc63f52195c2f9062f3f54168c2bf00e908fe375823e856336c483542ad8cb2271a152caf1249a308a145c68d0952389212dc9930685092e91788f31859074e90091ff00b20f040e9835a8493182421b4247a67627f4ba8915e848b16ac79e859a845b0a4c6454229a5be0c0a0f4d271139106be2849248833b06748e69154833b4734207914282ff2a9c5d3830f17f905ee36f86e51015053e08c91be82870a5c5668aaa825b330c70d411599860b2c15f84071f71029604f9306812b1b745e8408d87aa0a2c1eb407fabd20eda017c1e5132d003608a8142800700340019557029e041414b80ef005e3d4482791292a320ddc3d5871d00fa432c69e8da080fb00e4131949a805f000caab802f029e0414081807f00fa3d0478980a51ab501f6046854b001a000caab814f012a410c1bb803b0a5e0d4482587a302f604b40a7802f0006555c817800d2086023410181af020a01f403f82970a7e370c2b685130a36147c2c0874d12e60bdc3018375186e4124449860c82f7555c14b8d3d025b10648294095811a152c0068003005e053c14b80ef0072509404a90f121760ddc87b93bf0cda34f403a4095811a0034001814f025a54646ad87a5058e47ac1788665012a44b41bb9150825b02342a58003029e040c03f84191ab64efc15e82c50cca025445d8fd4812b0af414b8d08811b00340019557035e053c082829701de3c9c84a8377213602342c1841909fd0236807908b04c6023c84e8531278900360a781af001a000caab900f213a041479380ef011a5094845408d829e06bc00680032aae403c0179091052e34f441390a0801b0d4c0019557029e0414081807d00fe00347a58f13011a02547a48719022747fc3d19518811b01fc082814f005e000caab800d1e263d0408180a5011902ce54a8243151d029615e82c511763bfa046c14f0006555c082800d005e3c4c7988f411ea2016c1018353014a3bfc01e810d0efa1d3c8f086f9246a0914125808c814b0a5c082814f00063cc4052815311b62cc41218454814b053c08281030bf206bc00195571e9601f403f817f00550236b2f8b56801b0d4c0019557005e053c081807d00fe01c404690fb205e00340778095284a42ea006c03921ea016c101835301de43ccb5c809112de1c641e085e70f6a1ec48ff8a9b0e3a1d6400687cb0f761ffc059877d025a0fa41c582f108ca12ac0bd408d86a6000caab802f035e053c081807d00fe023404a8353052e029408986f51a7a24ea089d51900721e8c3d591ff23c21d643b18719084e44cc3be947f057a0b1417688bd1f8d0296823803b05a102562c1820d014e16349458dcb0056504c1d5886d2a89023604680ef029e000caab8095209e14f40e74095811a03bc0a781af0006555c0528095011e15441018353052e509482285811b86414c29685fd278a00eca9d92d10f46091c3a640a5a2765094823408d86a6053c0019557035e040c03e807f203a03bc0f482b11ab60bb421382bd058a22f47d24003820a053c0d780031e963d447a985e51e4e365c7898e091eaa108c8f88efe800704140a7802f035e000c0468d1d1c1247c495a803b19d20d443d1877b014a433487e909f1fa6023c15282490451029613384231f490236001814f005e01fc04692b500760d443d58759014a09a405a8e0923e2310c2f2915908463f4205ad0ad209d029608180a50422541c15e88bb134d02968288e0923e25cfa046c14f035e00ec04691571af6427a046c14f035e000c95a803b06a21e948f580ef04d2023415e9247209e411c80783ed0a9613ac2b18665015202d2046c00304d201fc03e8103029e06bc01792b500760d443d291eb0f460834077808d1c12413c823902f201e0fb42a584eb0ac6199405a80a70056042405240b5829e411c8278105052e03bc1db831715b20ddc82540a5804221b491886032091023603f807d020604140a7820d014a0edc053802b0bf20232052c29717a502364368cdc8007053c0d7807d00fe040c052820d016a0234015886d0bf2000c0898a610662491a089d31f256a) (q (ReplayFast.packedGroup 6 0x7d40d9873b0e7a1cc439280f702ed22ee02483bc91572c1c0588b688fa7000cb6d46718ce2381c82547418e821f4a443c66f0f952216540813b15212166337800090ab015c01a852f0a96489a420c52f2a750436086813c90671824a2f482d8d761baa413c53f12b622e41fa43eb81de0fb41f584eb077e110240fc4332991204ea8c83510a5e413a407c701224d200e030959700064af23ffc66f2a21081614b8aa283c7061ca2593492b6620dc102805303c50476219922d0a1a0ff494c84c3091604744aa82248fcb108c64f841f23651f8e02380631e721f7600180808f97016494847bb92ee25544af42af907e5e8201ecfe9055e3e1a018c03d1f0e00c475647b59366284a3d9ccdb2dcd062e5e48ba9177a062c57d47a9ad3e17123cbcdbf0b321bbc97b4791a6f63444137477f817206dc3b9c8af12a90ad614b82b32d5a0ad408d8dfa8edf354433f431385da0c4a2f5c0190bd500be0f3802e8e5f14bca654727895e4bc2156c52305591c5e00183808df3000c872459f8966167a36ec0651a2d0a1e03282868ba7000c3d940e38ba6038a282c2970a09056ea90815a8d671b9490a466b8be2395232dc20b1c790dee295837a8cb3230c7204641857a495a30fc65b1b55183e5998e328c1b010c6f745fb8416325a290c52115d117ae00e8978855b145415644a9898e3fb223fc68d095211fa2d8cb3d2b1d167e0fd8461055102a60548c008af35c940e28b728adb37245e045678de61bbc6584505852214122b1d76d2e5d14de21989488a0b14dc2db858d28220ed429b85b70a0a160c00195d08a6f0cd49b1450f966a235c23a45058b064b8cb7145038006021a0f0c6ef03c113fe14b8c370cfd13f66bc904e88ab0cec9814441852e000cb8e43d780064d7caab97a12b9e142c8fe43d39c023d8a1add1c1233d00f6019803d1d350c5e2f294b4854714f42979066818f099486740a9947e02c4589407d8a7e16ca002c043020a351a000c0011ffa031c8048317200e3f543428673000a2fe2000c0c7201214d418b84511fd60a8c00090070bca01f478583d3076e09a47d88c891f260f5c75183991ac23e8203ecfeb018e402480385e505463f7c2288317015201f475183991f4223b45758c931fb502a680382a3018e402422883d71d460df41cc8fa101523e4c8ea821d1eba260c21c8d148153031c8048451200e3a8c1cc8fa101520006063900905463f7c2b78feb000214d467e90068003010401a8f9300023a8a151d007018e40247f5853508821154751925b0f4a47ac3d1877b08a217941ad83991f263e848ea892305da3ec41e9809d009608748a982bd0fc60424151850329a511567f5831706ee01f2220cfdb1fd6031c804853508823a8c92d87a523d61eac38a87a323fe00d4a6b900688830c5c220439980ae00d429a95050a961e8c6bd95a704c2358c8f085e303f25bc4a89438ba46a53a492d435b818e40241ad93e704ca248c7d8432b8a5e0caa063c38b0732401c7ea838b00023a8ca8287a523d61eac38a87a30ef614bc7f580f30dc6569c37f87171f42001c004805500a605cc7ed876723aa4cfc17682bd018e1f8a1c5c3171fd60e2c220c3d700f90e2e7f58f930a7a3a8c7ea838b2a32356c3d182bd057e480403a84411e1603cc5ee81cf1f4214147d84441862e21ec8018339075e3f7c2209329063e3ec423d96c91fe91106bb6920d1f6211ec7fa43398b6e1b64a72833901950e2e7c98ea31faa14f4077838b1ae21bfcad38fa102ea01647fe8fdb09061154785887b12250e2e8038ea306b60dfe1be836385221c02195d5a7000e17ea18bc4411f620cac18b8f0a86570e2c804857106fe3a8c01a85dd04ce4cd218bc3171f260dfc7518035052e00542ee922d009608748038509057a259ca828d7b0a0615243d18fa11fb61dec03691d50e021f8c16b82ed245e0cac1518375267604241b14441871640241bf8ea30bba401c2208f9306b620ec1f38f0b1fb602a43bf444186fe3a8c80380350bba35846bd8fa0862f0dfc75180350716402493387ab0eb214d48e594db1e1602a418b438ba00e0dfc751838b1e1617749598f9300660d6c220837d200e0dfc751926b06b511064b38bbb0a920ebc4768fda8717401c2ee838b1afe3e821c5c37f1d463fac079900707163e4c14b85dd25f64cfc1be82bd0a5e54ec4b295a723aa1e8c281800905da53cc3f1438ba00e0dfc75185dd06b63fac0798d8d08aa3f6a1bfc29707ae0222195c32b052e0dfc18b432b87163e4c141827d052e032cadc919309f23fac7ac8a890656356a1c5d2b326410dfe1eb94e0862f3a8c1ad9006815309942bc8fb080fb00047c99007177654643d5871d062e03bc0828f0b00fa3ec41c5900906fe02a47ef438b8bca09a460b4317a00e00047c98317201217941c58c16862f2eec220837f062e3f7a220c0011f2654643d1920123fe010c1d78fdf088202147ed4455a00e115413183e71f6111562988ddc889714c42f2920f16510dfe1c1844b1f420e0c78580011f260f5c5ae82631f62160c971837f010e018c4a98ac91fb50dfe0008f931e16401c1eb8b5d04c63ec41c1800f00220dfc1da8bbd1b2e1b241e085dd2e960dc47ed444b9fbe0f5c0008f9300c22bac04388ed0022010c7ed95371e160f047d8826318210c5e0008f931ab6) (ReplayFast.packedGroup 6 0xae408d87b7077a31dc35e91730cae10141c242a58d8e0b6c362833f066a182c15c802124f639f43db86bd041e0a9412f850b0b0e202a152c4f9077a34745788aad18060a9464e47fd85b61fde19a946e8f9f182c16d863c8f6f0cd430582db067e089415c47478dd649223a2c27f04b11d0e17d8559047a006c45a4735852e005445c415384e6054c2eb416b85025a7a039c07302d5078e03981e283b301cc0ec470b80e64e220c6c07303191c2603987348db701cc3a3465d80e64f2a32cc0730e891956039870a8c7f01cc3a1460f80e61ff22d1c0730fed148635e84e6899f2564786444387fe51641fe4405851a32521cec92104790b1e8aa904d058e43e21b0cc9f0fca22f47fb40978b020a5c04b94dd07f60d841ce8379080a0d7c7db92fc880b160414b83a514da0fea1cec3fb0b020a5c1ce8a6d07490e762fa83fb06ee093c2c0829706c2025c1ce83db03ce00547db88650a42244a1b0c443052e0fec202858106c2025c26784671f6e4aa465a84e188ba26fa267c4d708870fec2028377038e16046dc85b90a8253742c08097052e23ac7db802d06760ccc15c8b890bba3e144b58fb4880b160404b8405038e13ec26784870051101627d84d687f70df41cfd26b00490b864ba8a0482270df41c080851b4e2984b5f41118bea1b2435f85a90b020a5c00a89930cba235c08884f9022504462d48297002a16044c988d70d7e1974364899b0221044e23a916882230de436486bf0b520a5c00a85811326235c32e8a031f1213348ea86c5004a51f41bb8b9a812f14fc1fd4085852e005404b80850c5a168c35c8826810b025c29f8297002a0214341927f12b6385c32886530caa16042d280cb29ca0444202811305c236b432c924b07010b8627d950d121a34d48c24113810a1a0c32a8651052e00544ad85a529ca025c93f85810196044420284fb2a4904460cb839e810b0a5c00a80970cf6233c08888270a7e16e408980431aba166c14b8015048a1c240424113852e00540888293012e14fc23e80250f26044c11b806500d2464cabc411389f230ac31f4111812e19ec30388e4812f17d43eb82970d4617d44ba8a050f7a0092039c113109a01cc04b840910ad025e04b884b09c220cc5444073812e212c221886710d201cc270811110ae10cc41984010c4a356a088c41110e20b8415f95070f9e0442221c4e1101a1eda1abc5811a8e0ebc56140978836025a0dbc2652a3d025e1ab887108861edc2708609253a06dc00a81190092044c04b802b00ce2132221c7b709c2182494e81b70886079404c883088871edc2708609253a012422884430386183a0dbc119009253d48d881b71ce623040b281f086af101c42b411389c21b6c2a1886f10ce044c1ab46db90de0d5c8ff87a30db5216e00a83c28db71edca8c922d10cd0b863db84e10db621ac17096988f6f216c3db84e1111221c23dbc7b710be21ac42d887109c2102442b860905ce377a3dbc86b10b621c427084150812212c42b860928be21343db886e90b72afc42d841b1095216e555885f10de1edc42684e10822215c43185350c1210cca57885a8f6f218c01d87b6955721bc208885715562afe20f886a955714bc27088631556216e60e885a95570eac2c094a10042350a547d08510a35a041fa94ec8c071b0c1fa86368a6712fc0cb81ca87ef1b1491e41118c0604441fb44e1951e2144270841d10d513864288aab10be103c42b8abf10ce09a4270885b1ab21b6c163948289c313842994abf90a2108c428840f10ae21c43dfc119293914cea8b87bf0eb214cc1348d908f6f1edc9334ab589164c42555caab151e214429c8c1c951f2a3c4314aab90b62144555841d0d9221aa555c41d10d60eaca6e8423081e21c4a8488568f6f1edc1ab4a8f90a21074207842310d6215ca7b88709513107c4384a61852e48dc1d793250195284626585b693db1b7408349eb86762e0a0e9c09103a51c3ebcf870e93d35d1436549c788123fca4cbc66f14d124be6288000822b31d40968115057e24bc7dd436f821e0dba4c8c4cb0c75263600192889317166487347e79df2099c1348f7e858b098c3f3427b93d209ec00082c500e909ee163827a863b3e941318efe82d705ac0b6831c92f326144bc898b0cde411cb9b8269063e355c89e498ba48a41ac131954121c125e68f7906704c6550486e4977808a4aa4723808092e71b147184971a6b218ea4b7c71b08e1258613f96ae8ccf0a14b9545fb9bf217ea26dcbc317922f145e384db143a2b7c0fe84b32f2e1fbc5ae88171a8a36fc36b862109e5136e5e38bc517922f0c12b84db1fc62a5c4b08afb12625b443f48b8705222dc42e0833117922ea48478667289925865e1833317522f243478a9703f65b5c5e3495f858201d245ec41f1179254e1668000929b30340588b1e9297304c6f88c14929301148f24943852e3dc2499cf6b1dc1243664382972f29241e34182a10cfd1e36796946f0c49112e0d28147061a32ec31d8000861b06944f591dd15690bd620c841b00010236a09858d01190a7e225937329b505762a8805b0082080c29a95191b2e4efc9f38d5b0f46164c13291ff23c21d348f6835d246a51fc9bd830d053e05743c682f491ef17946cb48db80e2272246ac26529c522f620e80008e5f57c4397473d84fa2c340178c9481ef)))) (q (q (ReplayFast.packedGroup 6 0x6760ce81a716e50fae0dc81f087331f9c77c8f9104c63eba19cc1050ad50cde05c88af23250c767f2918708264662168c4e7064622a214fcf59261e402a10ccbe1175a07845ba4207a0ea099487141d384ca08620dbc0d70db5069e16682d082f33eb47c68265200100ce0198ee48117089404580e6821739a411e40f3913a225a053c3b715f9014e3c494e2800f3f2400385dd01e63f4c18e8e991fa2014c0db933f02163f1c0538fa513ce25fa085c5410b0216d41d589b8814f029c77f808f000e3f440798fd3063a3a642978053036e000499f82d71f6617f41039297001e272492d87a3240215ec0e9838d0e9a3f141df83df0a8e157c949837106ea11ac5fa40a781e63f4c959805382160a4400385dd01e63f4c7e88f8300a63bfca8c87a323c2029c7d28d5b057a0fdc43d82bd02f1042e0798fd3063a4ab47c18053000e3f442f3852f1d3254649f28fc50bba1c04085417984f60e6419c410b9f0654643d191e11fa23a647cb8d71189e5472053c31d1d3250446f982732a3a3e5a029c0f31fa60c7474c8fd1000e17740298bdd1ab63e947cb9537014e34f40858fc681e7001c2f28fd0800f001c77f80f31f4a05e419b8fd082f30c740038eff01e63e946f98f9715ae3f42079c0071dfe03cc7c1804102f209947e9887b1f9e3f4440987a523d615a43328953117905e607993e71f0503ce0798e99063a3f4c0038eff1fa2041495883ea81e7001c77f804b006a3f446bd8f97101a0874000841d1f9e0b5c0e493151f8e2bac35a8fc51aee4752003c0071fa1014e047853d04c61032003c007063a0a7c7e940079abe3a6429780f307da21043d291eb0f561c542b497990dfe001c029805508ca05e40fd8767034e1c2214fc8410f4e48e42748fa512e62b5c14f8f971ac23e0a4b9c8410f4e48e42748fa50e7a0fae2f2852f1f2e23dc7c1804712e63bfca9d87a50f4e1f2491c83eb09d208847d2850b014623aa4d2c0471b3202024b9cf9711ee3e0c9af8543000210747e78105039249c219bcfd312e6179404d8d611f2e2b5c082922d280a0cdc92349738bca14ac7c188f72a323e5c3d3923911aa1cf47d248838d7e278c3a382fb050a264a38cc5ad0c0919b62828a6d2a6d0c763368fa52aae3e0c9f382631dfe0414441831d1aba3e5a336c73d1f2e555c7c18d5b0a0a01047e8831d1af6177469e827b2442550218ecfd11f063f24020854b2a32259c6ad93e7277e1e8c2ee91ff23c219b47e683771f8a1c6491a8fc704e600142c6831c8cdb199415e866d1a1200024acc2e51a110e667e79201075e3f1ca3d847b08f25b247e541b78c3201c40db8fa50e7a27247cb802508a234f41cc8fd2836f35447c1853d00e206dc7e989c912a619ec61b80851f92378477f49538d8a1ec6a76853b8bea25ca0dbc03524ce4d5c0db4317863e36dc04d851b0e8a485a085c21110e2000429d827b057a25640798eff0f623f4c2f283171f4a0c7c66a946505da09f40858f968f6303cc4a98efe8d6b53341e086b50f6125661088871134a25647e949a58066084413d80010bca0a7c18b8e451dfe3e946808f9692b30844000853b04f60af44a98eff039e3e9418f8d5702d60084454495390f61a8218bc57b04ca0c5a4a7c2bd0c7634fc4a5c14700012526315800091c308e453a8e6710ed22e601d803500823a12438c8710b0e3a32438cea928563a52437c55b00da0642435c59b1f16025a434c4e7091a49d2114d22f06ea155c114486788e22722432c1572c1d1dce0df80bf01721dca431c6bb09cd217e1af80eb0bb21c6a011c1870486008a32cd3ab0cb11d8623984fa804f1d84074802690af1004616914a909b3edc044846b2991212e0fe939490632bd45ab8a1717262e5c9378b8e888b2bac246848f1929091e9038247014e3c2494583250889209e8758f7504c6420a405d76705311ff641687688377017402f81ba8fef4b146b347b788b2221233ed1d903b918e67c586ca8baf139c46e91448b0f0b2c4a9452185fe07c21ddc43309350a960b588a900421d1408f411ba4a61962067c11b019e182c16d8c770e2e0a94b0a801311d50a9606783810235053608d80cf05b61c5c3fb8631019e1af4305820f10fe19f431c411b823605340678ce2829b046c19f86c70d8a033c30582db18ee473cacd946f056e452c97a8da9063e004ca39814d054a1edc3d685d6854b175c4aa87ac829b1b1c16d814c82370b6c08d87f6829b452c8e791bc8237033c30582db18ee1b1c36282a50236148417e87cf0a8610040a683bb13920cfc3db8949159e100428585870baf2bc4600813b1295161e3d6831f25c6485a1ddd3331391046e152811b0d8a1edc19f860b05b631dc3638401029a0cd430582b900424bac1dd8c7914b6320c5918c451cc6321208dc60b05b61af42c383350dca0ae400d811b0e8e0c1a2c3c2db0c16037c19a9216854b033c305921d02465852067c6c709f2202c23b860b054a1b1c27c880b0b0e083c3fe86bd08de198429085d71186059c14b82db070a4c2447086eb0246033c201480b854a000c36384f9052e1ff430582db041e0cd415c801b10160df414886c70d8a11c44a786612bf21482405c6bd10fe23344d240cf819e4ca22c3c63108ed0a3617d828c854b0a94202c2db27410a963fe8335054a1b1c16d86c50c16) (q (ReplayFast.packedGroup 6 0x7dc48f859924120f7c5ea8bc717be174c148800301c2497c53b8b7f015603040f081b5176e2fbc45183931842064c46440c5866a13ac06291d1017a2c240fb8bb7030e12d4552851d02664b22062cbd5052e28ac05e8b0916d602c49d48bdf0e061c7c06b8335176e008c3a040bd97aa2dac27580c5124e28ac90483e117f22f7c19f829306660cec5fe8b7f176e34c45ca868f048624dc05e92ef0bfd02f605e824306760a4c0558cf904d6109418c87990eda09bc35ac59124c1109615f8a7a818b2dac2128bf9052e28ac19f829306660cec0fe8bfd16fe2edc5ca82430d6a02ac0628c09043a4da438f879511fa591a35ac42517f20cfc1998bb706762e541498b7f16d6090c49b8297145607f45fe86b50d1e072c8f8863b1a7e12cc4e68f1d04d2420a49bcbfd098617fe5f78d3f0bfd1ad63478b6b0302065c9b08bef0d6a1e6a212c425126e2dfc1488a2b27de2daa49bcb6b265a0ccc5db4927852e2fe41ef8bc717be2f540018db28e830a4c5bf4425867e2ff20c6d32b1a1a2c240c681891b922fba0d8c1b10e8210920c6cb09154a0a5c515829316fe2dac0c68157178e58c45f3483f907e0d1a48fc1f7096e16644c586d71cad0c3657e8147061902d605a9050916f096445b801100320d1cb6d474bae16394c92446018c021d2a484c05928852416b908b5e8abb0f1c68e816d07310c361868006846317d4472855d046113ce50f8bd117ae02545e781fd0d1a13ca47cc0210136039a479c0ff0836001a46dc0471391098e7b9826321d1235661083a691834cac0a348bd8a12144c11a92b8915b0b0c788489d867a051a0b7c6df13e20c1416c816e911f4ba427c482da55603fa409c1a7127520160208b388fcf01b438546b3876a0edc36484d28ca7194c34143d18f8e1102163c549277d008e3b88795004505f60be82c6822721eca808d8906c20f4453080050226021423b43d1800a0f441be83d11b1254046d383cf079a0d7c43d85179386244a1e8cd892a0221ec1b083af0b6e1afc36c94b91b4e48dc43d85170fce0f4435981e52622127a359cda7246e0ebc04e96a10d66347c23747e78f8e0cfc06545179b4e0ebc6e095d9079a464c4c996a50a2d1f7633d8c328f1321ecabc8767804a5c2c2fb470b86e211ac1ba47098cae234237ecce1261e5e522e7c5cf0b9a58ca375c00f020a571c41f46db8a8242144ac86c52d020fd2367c0350a6a557a35cc293066634ea35bca8312951ad63f894388cdb11dc07f45b58e024c041ed457b941a04cc1f6457783760d1a2bac77b23c20bbc37e80090cc515ae6588ca9165a4c6c6564503859a19bcaff44138aee1c2a206c82d1b090d1e3ee8086853b011c95880610a05085616b8926814358ac19e833f0d8a4cfc05080030206110448a8f2d170d028619e933f066a1b1419f86c92c560a4410a85911392114405085a70b5e104c4c383472d22332c14e8d8101760304080837d1fb22b7425e82b584f62e1a14ec9c908a214142c881072db6034420682b505390d1e2d7926d13350a7614e834715022c144028afe868f15ac5c88ba115422ecc1ee834702aa04c40f981870e110a761028b9316fa2ed45d18b6904860a7418590ba8ad707dc3d9939521da2a6c5d68b9d02620d140c3815506161c22209c905121222b48dc88f881430cf499f8335067e58ac14882150826028428f85110b69104e19f801d05225c644c986d913920cd436286c92c56542c6d381012c2a104c9118229135d104e4ca81f1114e068ca9e843523410286b8c899313921b2499c81072db60284989840d056a051c209804f1181104e0a38c73133910366168e3e803b003c00e801b2d4a24a210ac20b042a0a4419f86bf235a1a743758747192a2d2c9a096a5267108561058299050a104c03082150b4e16bc4ef840d1165085620982992aae09f4a5c92a3067e0854362833d0d92032c27c8a6710063aec5ab91732e6d104e2068413119e169c4e489ab09d1104e20984e900da4754441822889d30df45dd441385320a1410585af0bf61adc9ac89af139107be45281ee881b15642898cbe87ef1ae427343579416293451e964b0d9d0c560a395e7000d0b16001835f06f9096e541824d828e001a125c0cd13462d3210ac6571fde243a0e7c63b2c9600020bec1a7278503fe46d8ed7042a44dc8a6817d229e03fc84d88f7081903fe89b914d02fa453c2f2852f11b63b5c10a806126be412ca8c87a7247203fa0bec8db1dae0d5c0be8d5d1e9905f646d8ed72aae412ca8c87ab0e3a1e8c8fb824b039e0a6413983570cda431c27d80410cce44dc10a8263049a0b14a35948302fa28cc18a9131034a0af41ca8e7f04b50d5e12581cf226e085414c84fb11d227f4903956b066a4a2a125c8db1dae0854206821511b63b5c2098f4d00860d5c2ee914d2a32365c3d1909b24020fdc27483790ab64b7c6d7824b126d13a646d85751dad104e0e788db1dae022446d8ed7042a4d7c825914d0bba365c84d866d218e098ca4182bd00c2163c2fa81cf002a24dc1bc855b11e6344c59d895681ff235486383e7124603fc447440da6be412a0e7d14d11b63b5c10a80ef26be04148258f4d081a14c428281cf218d103646d8ed7042a4d7c0828003052e453489b914f0bca346460b43f7a2620efc90394932822431a1f6cae1123d) (ReplayFast.packedGroup 6 0xcc42628ba88577144c15d45958ce602f20e6c1a7032604e416181cc84c724ac131826504d23cea2c1c8110c1d15d614b8015010a37322b5c21d06760a5cabc8293245a06bc296c2fd0049146635384e6896319bc83544ad834e255a24cc2c30ae9115e187864a81430a5c050443788ae2192037c16500dd109629687fe8817049c3f243e18dbe2b8a18cc27d23a50c264d4849885fb041493842fb802223e215ac5191179027e04f8744855b07ac21b42a18a1a0ab2124c2970b9d080617182e5000101ae035865a83b312b40ec41d18a5e33f20dac2011385028e0828b52810307ac12440238006011404081bb09f100360da802301120a5c148800d121e11cc616880f08164d02006c02301120a4408182972e6a06d405184ff2f1e58943288e5112da1f1c05081d101120a5cb9a9557036a11442c882a1008a4a3c1188e47001a13e4198844113322f0c54b81fb0f650a86b0e8b870e6609ea051c02301120a5cb9a9557036a028c15a82a108ed0ad6b0e8b83056e0ad2051c02304623b0a011c0a30046513c37492a305263972011c4b1036a0bec05186670612000c7db890f245e2ba40da802285f7028c333806100062d4c2588fb706ee555c0da888310f203b4198961d0e86243c17c88cf09ce1a9c17d847109f212ec1f082930b6d0bee3338003002a1c6c2128283053103b64a082fb05a1028e258830900063edc0da80a301da0bf418c82b30572243c61682a108e10c6600189191f6e555c19e8e1d2c3a243c011c023132e337217ec0a301da24640018fb7051e2d4c2588015036a17d443c88b52c2a243c616847109f215ac27040ed8146000c5a984b106123edc5368377036a0cc4190832306320a4c2fa85ff11ca25041ea82fd01da07c218cc33110ae0c8c1908335051e0a6470e85b728260adc18c890f185a596469f8830851f0cfc19d833311520ae42fa850d2d01028e00180a3067e12c40da955716a60c247db828e89e70b0c1678f80853f58943eb428f89e60bac6608665112632ccb128ae914d25c9414f8f9a814712c40da955700062d4c1848a6d051e355c663858325c6028c19a829311d607c470e802d086e337453497251f3619bc14fc5872e090a3e0da955705d6000c7db828f09e62e0c449867f2c4a25d457484e1002a1f5c2ca8299053e0d0a279c423000d0a3e00a8301060607940f586df0dca0cbc147834314060a62184c3090963000c4bb4319aec20eaca1f81cb06850c260da80031f6e29b400a955706ee114425882930bea331c18c938d261e0f6c30681e703d613cc2ff8295061213e4b1583ab012d17fe43c82b705a2197c43543098b22285c5ab8b91152207e4abd8b890fae16b41d583931a42072c184878289e716049c685f505d60cf41988097116a16ac1c9822d0ebd0c660da955706ee220400084b10bba0c642fa829300063edc53680ed0bfe3d643eb84f321660bac198896f116917fe0018a6d01da06d4aab8fb72c6213cc2ff4319a33a44fc83591650a920c622ffcae90aff356cb92456b8b4a16ac25d86a713e513ce15e829510f231dc15b82d105fa07c2258c0031f6e555c0da83770532504c25888e92c620a8427c8b5325325e8c26497251ab60af414a858705721adc18f957a89633cb45a2444f87262baa212c29300c21d1c11b934124d615fc4f88509297e49dc244844e87c301843a38237268227c425494be85431b649ac8e1c853f4a941974295800201d4160827a848b15ac531423183764a3a0dac1b50462091429f9733011208ec14b968104d6077a122c6c309f108c60da846d12a506d629f81b50d8a2a3a0dac245052e00540da853f01120ddc42d82310cf61b1429f86190b2216e4a3c85811cf60a7c2794245852e00540da853f0b5a169404485f506ee2294122859b11ae36120dac6c5052a3574105853f03be0a5c0da884d28f1077e70e85b72e9628820dac2a1052a01841a3802d0cce200c10582970112077c0da80970a8e1c6415e8e310cca52441f08fff08123fc21f0c41f234d0c6656d887c83bf0a546ae866703bd0a8614a8d5d0cce077c14a8061068e004c3338803053a14fc2c08e7f11964a6a0efc3b503bd0a563338803053a1b0c30282bd04d60a5c97c884d1ab60a547c7841120e10a560308347005a1b0c10583c30c0a199c13585dd25f21694332854d0a8e384a135c6c31c3a421430141df83be0a5c00a853f297e16e415094ee836b22946304193852a069c4568f22831b1a74470414b816229ac2cc8a6e818b3cd452040bd978e008e5b5802317ea03145bf829317f20a44515814b17fa2f549958b0909f249bc05e414b8046052c5fa40c580462fd40628bfd02974d645ea40c580462fd40628a2b2c622f9c14b8bf916d62f549958dc9161212c45f740c580462fd49208bf9031a2f5205ec4bb17dd007e00f936703ae052c3f54023818a02f4584819317f20a5c5158b6b016213ac4da829316fe03540da8bb72c12008c39b41b584d6064c5fc80c517fa02f4584829714562dac058940b17be0a4c0da819317f203145fe80bd16120a5c5158b6b0162502c5ef86f118422fbc35a890a84d7064c5fc80c517fa02f4584829714562dac058940b17be2f545e385cd0de221e493085910b36242c664839317dd06d69639260832703145fe80bd16122dac37884eb136a))) (q (ReplayFast.packedGroup 6 0x46920ddd1f11059017e02e8c8d06ee000c023829904e6504c14e834700a2017c35181bb233a54548558f6904ea08ba0ddc0031485017e02e800314da0a741bb8299282609cc9af850b191a170c17e85f1255200042bd90ab22ca48d4a748da480bb00dc023808700ba017c031801b0032491c044823b067a4ccc47f83d72dc2115201bd1bb069e0b14844829d2172011c043806322e208ec7bd915b152e06ec00080371ef6152c42086fb277d0d3e0dd80011baa00fc1bb9171233e46ec1629089053a42e402380031f6e0884286915b069e10448d7929908b2119c1b3cc2d1edd0b168dd915b058a0c6e2c38d5a858b01041088ca10c36456c02293f1057a55cc0d342198d0a02f20ddc803217201148dd83470376067c7bd919f0a960ef44b28bbb0bba000c27c900a833f01141a3891b0475050622782972e960b14001859107761b84ba3837d02820eac1d8888d09c2067c26186a5052212944e48451015e266410c8cdb09a20f7c97f419fa4ea0ccc3594141852e113c1dd86df0dc2000c4e4848b29da0b1427c90b10712050427f84448283000c1628297089e0eec1be89c9091613e4238836721621b8436f838904f253b4598974b0a0a1644352819f09420ebc49f81410636114c489431b8006387c09f84cf06350506001837d139213e4238843b21621b8436f8389131a114c0a0816f063727fc5c1957b0635114e00189c908e2114414b8147057a0a442298c2d169226cc4cc8a131e3208641ef8f6e89430ed406087748777000c4e4848b052e113c5988e1d2e960b141be83bb0a2e153c1d780c12c0e0d9c250454f80060df499c84e12162127a28bc3bb00060b141be89c9089e0a5c24594ed1c3a5d2c7108445075e1384238835f09ff174cbb043bb80060b141dd837d0a8227242278297091653b4ba5850507560ec43e9933909c211c485884390946134c1488e7506760c1c4ff8b832af63bba1ddc0031392122c14b844f16623874ba585b30b0213fc001837d0a2e0eecb034517858a000c1d884bb267242c452f44ff80060b141be8297089e5a042d985810f02272424594ed1c3a5d2c29b84450762138423884f3887230ca270c0032c622c9a222c3b501861112245c44f00060a5c4e4848b0a7e1f7226ac21907be13465d98bf703c22dea245c003139211ac14b844f2e960b141be848b07622c9a245c003058a0df4b1289c908d60a5c227974b164e04049538516889f122c27f86e5089d122e36482c5000602844e4925f13360ebc68542c5858a0a5c369445988d61a12229c2911ce90b1600189c9052e16dc1629625089f000c05087810226497a162c2970b6e1b2427c8471058a0282222cd0512250f2e0fd84f124aa3c52062c0c515f90f2649d881315610e8e1958378852b29a4b9297051f3509ee13d8295059a13ca1aac9d717290cae006837c804300840088003125109e62a08c3284a309443378ef502da4012128c00102da3bda123c247282506367498f791eaa3cbca60925a804713ec0118293030a0cec2b58d5123e20a5c0c6955726be02247db8a6d24c2142c2869631253217c4270418d8526008c0c282d71aa200946969223245e1e4c239402389f6063414982970bba0034930808914da028cb18802306ee17dc65985c92d5217c45af8bcb179a24b46a0835512cd06c6131841f073106360c684f9038e4cac19d84cb036254fc4c889ff1bce00020d8c18d26562eea0c6c4f905260634b5083350d8206c4012422d8f6e0e620d8ce690e8d06364e4818d052606c41168343004a111414b80150f261d2c4908491091621dc98484731cb621fa116c2930d4a068464a8024836313540c6c9c908a20a4c14b935909f212943c484bb004a49ac39e822d066206340a38cb904f209441958a8113ee2a7c5488a9d110a07d405881890c560fc40d8432b88b215743028793053e24ba13ccaf116ae2a345b68b6516c6024c9a6930484a32a9c5168b0b17022fa45f881f302ae02c41a480d503121962116ce690459062e0c58b70830b491c394802483070c4405e40af894a13440578b5f0982060c0558185142a0a5cb9383932d72228c0708b5d0da21be42a98b26830b2db45b38b5f15e207dc1f289b716ba2da41c9844f19924c3c2e6835306be2d8c22982a90fda1f642188b590c3e166c930418396da2d9c5788a8d0266167c3f59253036502be26880af09822d7a057c32b142a134423c8af116ce07dc46c84a516da1bc49b387e90fd61fbc3b887c124a6204439283a316ae1ce40c18b5f0c5218ac09d92730dae1a2c3fd8aef03ae061405780fd04a22d5413c932f16c109e61e483cb071e01649e042518a9e094413c43a396ce2a345788b6d26ce1fac92981f7094a0e8a195caf116ce07dc2528297151a2da448087eb24a617fc5b6832b16ae0e8e09992d52cbd0cae5b3829716d21bdc0778a8d15e212944008131109202ac5ae81d503021f4c6fd83a3065620a22ffcb67094a0a5c5b489010fd6494c546833d16ae3c5430144d195e22d942688a15151a2d9c14b8b690dee04cc23092c10fd6494c6b244d195e22d940c48b67094a13445b483e50bfd183639386d5086d17fe37b85ff1091134626884d30b5a183493089b68c1b2bc42ff8b6503122d9c0fb84a5151a1184b1b4603866a2d6a2ffc1331519173e04d8f08898b) (q (ReplayFast.packedGroup 6 0xb2c15f8fc0889f1b14302444585d60cc4a3b442f826e2522216c6851d820f245ca442b9a56256a20bc0451ba60d1a205c0ff0d022e0a154c14705511016b90833504b10fce00c8011068d0f5e89e9047245209a404d8f4a87970b9c02f43bb951604cc09b8b1a871f29c45038a0d07da04c4188800687130274667434b8696001a1b0cc9b1dc90d76891904720ee425a1a7d2fd173604641b0434d81c20714705804524bd0a361468c2c85bf0ebc06542c5adb22bc2041d57901050ab62a593be855327fc3db800084eb062c5ae4249852e4cac50841cf8d52073a11bc9e11042343a10acbbd143a0f8c5e24213846e01942da4203a45617da0fcc4af18cd04f622683b2821b1cf43d64037862203fa005cc0b0d6d00263958423007e04340058075083600dc00487591c12541c81c403780121cac211803f021a002c03a813d0212104420f875903f200dc00694c9103e109c704803f2a0e5c348069031069a1d8a0fcc109006e0a740fc903b27e244620fcc00d1a86357403bc3b7153100de88793f11c1240da004c72b007e0434005813d0012104438a81f90e5600fc09e81090846043400580750eb2106c38a841f0822002401b8dd904063b2481c95ef222900de8898ecb221a207c88187f321f1002e01b840500ee002c01b803f0e5604f4084800908221d6438a8203aa0e09d203bc9c9001700dc107803f0e5604f4084800b0836107c3ac871d024e487c03b8e19040608544cf821304922074375844d2651092642e8dc6842b487c10a824904264dbc78d42498c160b6c42e94ff0f59085630581050f7a4d0c93842038eb2541c01b921f001a5c3401f872b027a042403b881f2992109c004841f0406415c124907e84071cac01f813d021200dc1018076840f0b6c93c42038c162a049a18a9880ef00dc90f803f0e5604f408480090822106c20f87590e1a01dc836906f243e41c410190130cc60bb421542038cce487c006907305b61ff49a09279001a0fd435d8aa9264210b203bc077040600349f891aa84074fc48d1407784260994927885d01463cda01bc03f0e5604f400584110846107c3ac812700ee0854154800d006e080cb9291a90426493c10388611389080e10a95072d9211e4211800d006e32844ee8d5920be0e3c900820285531d6403b82150822108c38a878b1d6e41d4200843320b61fcc82940c7818e456a10ac4230836541c83e4077807e1cac09e80090016106c2118715024e085420580291ab25b248bf847900ee555c6ea838f24021e8c93340778836108c01f80771de1085601f872b027a002438a8d9f042a10442118eeb007e01da10acd9f007e1cac09e81090016107c38e87150c2a10041568433042a4accb64861508460b141548ef722e21fcc8ad42c59de645b43f99154855315ac02587bb26861304578837d159908562008433084608547ad8e930fe63d5210ac40108665b2423c8427084600fc9b782c505be0e0c6ac82a904ce085487542df842a32341a887a323fe480416f8ef722e2518c8dd42df84ce0e3c86a42c585ae4cfa154c423230635646d14275807e01dc7598eaf0a5e532440f84271d5609262a4835d23fe080e3d18da483f301dc76341d58a860b7cab841b3985a13e4237417796ce2a345ab8b6d058a2d6a0aac33f0c09029610188de8127075455180a5174605541248b9306165a145f98093145207e409b8f77036602f2052c275036609d40bb8b0703aa09245c9862b154604dc3548093145207e405e8dff0c761bb4b33800117ca059c33081c307d62da461880a52af509d65f98b69154607541248b930b3e1fac929809314520b141028bb506662c1a124c1d5012628a419d8331160e22ac5da8177030e2fccaf18890840b12e4058964083ab2fec19f8b0702ee2fcc25a95e3154604cc0498a2903f20cd419e8bb511562e4c0c383cb085e5b1c07b88250d9a474439b80f11746195c32e401f896e007a0bbc1b3017a06940498a29115607d41248bfb0dda12e431084e5176a2a8c0d9833102ed06cea9f8bc482ef2e4c09881a5129d024e5b4834f160e09d45fd8bd30126129425b84f917e5024e1a783890662105c5c98275160e0814049873b0e6e494c3ec87df0fd605dc5f98dc909f6253c5f684690c1a2f920bbc205069e2c1c0f9827517f60aa422887171789024e1a78331082e2e4c1488205160e07cc13a8bfb27f6024c0d981d503022fb40558dc90d4a2fccb688c95017a0eec498968b0fda0c2c3988ba302ee195c2f0830687773724af1438985222df413a8bfb069e2c1c1028bb5030e50dc3cd873f0be50d3e5e9833304ea2ed419d8b9317f608149958bf3058b18acb494275840a09245f981fb067a2e4c5b495e3067e2c1c25a8335176a5a1c1e581870e6e1b343ca936105222df2124d35917a508ee007801904662342117c50b0a36160490842038566092473241e9a552272202fc045068e391c423405d827209a479f4051806e017c646805100b906ee4fe950c80a3000c14c935f248e1a1427d804700e20a743f18fb7068e01440dd91b5216e45bc2a88aed22de109c1ae91ff06761e8c0f497411ef106ee139868509f606ec5b485e3017a2a3450a8b6708ae11949aa90b50b6245aa0ddc50d0d0a06ec05e867318de42d48b58203246a1cbcb09875d0b26109c28383f32532) (ReplayFast.packedGroup 6 0x1144018f651e525c1420382bd28ba3d7a088c0850b6d03a6362808521a5039604285412aa1025e2d98085810a0e7c1d140858232025c14b8085073e03941d780e881cb025c006802502220ed40728023039503962d285ad0b560e7c14b80150b9a504c1ed8213072607ac07241cb810a0a5c48b4111852e02141cf8097075603a69878023122d025e011839f010a243404b94bf0b9a0f6c0f394131cea11ea04bc085073e24342e682970dfa093c00a822f0b521a6c28784e6810b02140ee839f0b9a0f6c0f59413052e0054117930f012e16ac2d68393042603964f98cff0c2627c46734097810a07741cf930f0b9a093c04b839f28260a5c00a822f0b9a16a434d89f3047d025e0ee839f0b9a02141ed80e928261d2a042c0852aae0092042c39f03ba17341ed81eb052e0054117930f077e177404b85ab010a0ebc3af8025100a0d7426782bd001a256c25e4097873e0774987811103ba03941cf85cd07b603a414b8097004a0e8c9fa40e58b9a0a5c2158024812f025c072853f004a003476040e5873e077414b8015045e16e204bce4d012e02f40ee839f0b9a0f6c072930f1a96093c2438297002a08bc4ad83f51e5a0a5204bce4d03ba0e7c98785cd049e0f6c0f38297002a08bc0e5831d092602f44ad83f50a06025c942431d83ba0e7c27c930f0b9a093c1ed81e7052e005424f86df0d3e27646308907166e0c720eec1dd023207741cf837883bb00340ee45039e963d5c7b28f170a063da2267cd5b099e419a29bccb908e5133e6ad896b20a907764e48451073e0df40128227052e2ef42678bbb0b5a2f2429b842126562f0c0fe81dd05261fa47368b708a6f2f24011829317863ac40fe867c8817019c0a3439f881600341cf447b801a0092215cdad2b0d102e14b916908561a144e495570aae0a5c04284fb29ba0a4c23d8ee31f6e14dc613853b056e102c13d8d488a6f272414b8fb71c0911ee4e482930aae0214a5f94dd0856018caab829708f614dc1ba8c270a773b8c7db961c8a6f021423d833b0662155c27d842b0d0a16441af8ad5176111ee2ab8085297e13ec2158685052e14dc1af917308f514de4e4806306ea10fc29b442b8aae0a5c00a853b12b63a442d284fb08561644198833b21862ec22abc6bf099a1b1436486390bea18445cd447b95aa03fa042c3a324d611ec2fa83a3010a21e42cd8557004a0a5c7db82d08a6f3b8c0144085874600941bb85a50b560a5c00a847b010a17d42d68b3b043e14dc13d85688a6f0a5c1d1802506ee3b8a23dc3a30bea16ac14b847b004a0ddc9af853710f2229477182ea8a6f0a5c2d585a50bea11ec012801507460ddc4ad853726be16b42cd84cd0c6e3b8c2b24569817a356c338456585d60c8c83c453787460ddc00a89b1060630b477187cf1c7511ee93583a288c729c423183ec884b0a14666440f94962b945b443c382820a621e0d5152921046614b9168810b38e47084075a07a1594042902f023201d42b483c107560ec478888410f4a47ac48e900d11da109481843c182320f0c03a408582320f0481d847b010a387403a81c70832103c81c903728be5eac1be447b80ea108c7c043c18232107403a41198ad2021429f90350c063c441d783b12ad640cc81d901b166238741e0811908f651ec81b847928aa107c7c041198a5e40ec81987b924021ebc3d1835112ba00b43b290310812046481b43c1810a180c78890350ad25d2c70e852f0a7e55ac80d83b120760ebc81983c124021e8c1a8928d0ec90f0623d949328f640dc1df83c108f214dc81846038c063e0404282e72479180e29f80850c0616042d94603815614fc2b48085076a5a04135841b207114deac28537139115a604285b70acb1b1403a86c90787107481d4085810a0f0c00683fb17750f0e1e1903b082a40e21e1c085205e0f0c00690390ce6003481c8bbb017a13ec44990c28787021414b80150bba40bc75395050f4a27248f583c30ad219bc03a4085810a3c442fa902f0a5e21043d291eb0bba15a42b2866f0a8e01d4452859a810b17d42d68085076240ec20e8e3100e917fe2c690dc8be7108c2078fe08bd3548c2f44435886a2ba217ac2f51989178e61684012a4517860c7833d1711174e62e93e720ce411c82a866f058d16d68b187012151122e29a852f23351186230848a8b63051c1dd80068b3b463423a80fe84ab0954784457b953204cc57e45538cde02f22a8cb670b322fda2a7cde90345141e34b8f0886df0db40b388c503e1063655a840281e7225c079889882ab35041e3892d0e22476c3e540678a0e226c148870102aa019c08080e1067630c41b7814128c20cfcb86854f08e218ec4ff8c2d031a2e0c8298edf21422f7489f454f9b6a1c2c3b4867e86df03840f3836f2d560cfc3b48517af1e11da283c1c328c20e7c0aa8067067e005444d8299050603ac469827f259630c4474833302ee5cdcb908b832e961c2a0aac1c30bf2141c19d91f128c2041c44d8333067e071c1f58169121e195c69587a102aa1cb412f8293077a402c482450791360fac21d8470823304644d6929889ff1cf481044e589423a2a12ec52b20d1008614c825d1ce20082270c063068d023e04787072945133e1be8a1c895f3a6c2118ee689433ab41348ee4891712cc31596350b3d1166842853f10a1115e2ce905088a7))))) (q (q (q (ReplayFast.packedGroup 6 0x8446ad84e5066e0afc18b8ec480430d6c14b835d02823b9401088e316ae17841bd8df704561cf41804021828227242288ed305220c74010837b151a4504a9f846b16ce2d8c0fd9605026e055cb344021852e083411581a9273e00849d183c886f73b9475f833704ce087408c435d9da60a4418e8b8716ba2dc491981a91d7e090c5d4833506662f24af28afb1d36247c4478bc286b70a5c0018105248e017c5c3973516ba3cb4312885d2e42342462c8dc2868f564ca8943379ada3b9218ec29701250c4eb9e913c85e302fc19b4083820a020a021c04309c10ba619980a485bb09ec168c3f51c4d0a7604288a0852b02140188023052e49842fb8a6d014617243ed8f5884bb2abc07f424fa56a369211dc0ff1a3a2aba117c0852a8508ae18f82a4844702142fb4213810a350404285dd1af603ca0f3c08524c1018e3d6841b073100e62f98e58806300e40f38031010a47bc01c81e700620214111918e8073021499080850062466c89d82130062079c833808523361774a438b29057a0b2c08c8d811fcd00c61498031045e08ac11d80390062018c0f38085052e0994127822504ba436c14a91f900790a5604281e700c600c413280410bba106c20890d921ae207c91482cb099d097614b808503ce018c0188039049e032c112957904ca00542ee84a5076602742268cf91d7e00f45698969211a1c04868424f8386072411fc03d083e193a11dc039047600c402080630bba1f1487090db0d560dea11dd2e70072079c042822b007a108c1ad422ba7ce00c201cc0850072088e04d8202807308bc018c1e7006200e4756811900c617745698f6d09fe4042018c1e700623e1c042829719f208ac04e92e7076500c601881e7010a088c2ee8da50f4a47ac6ae823a8063079c82381e71d5a17740938031010a088c0b689d5202225ac935905484770ba4808406383ce0214031906883cf15ac0f34063810a550c11d80630d0616548c84063842208fc117824f004a018c1bb8de2849f0844935823f810a458c83480410bba25aa11dc085227908be1498119045e00e40f380850bba0464b9091ef094209a439e8ad3215108be04285dd045e14f404285dd214a20ec3a8919b0dce458a117c53d06a6429441d8751233637142da42238a620972109c56f0ae217fc8ba4039810a079c2ee81190072084c8f7873d1afe085e9129010842702142ee803b04264f9c83493350a02259a109d3e720cd00e60f38293010a177408c9721042e00e483382132041085e10b902121be437429895331c1e2ca210bc21320ce1e3c8cd4213842641a440485470a964d0480842138a6242943a98751247247ac91d94cb05d216d20f3c293010a0a5c2ee811903ce084c24597410f4e48e491d89a51c1247c487084231f4d084e1498185010a373c149802313921e4c23b41e785260464042913d030a373c19d81e71c12272c05e41e7852e1e4c21041dda94640820bac0852641057680a913c8233088c07d808502ea3d94b90873d1e5217746cb8f1681f705747b4808702ea3c5c08c81dd1d163d2c48480fb1eae1d5c38087130eee3ca20eec15d1ed2077420c8f6083bb3d2c0ba8f171eca26140f3415d8446021c0ba811902ba5c842c6807682bb05d40ae8f4b1eca021c4028dc30d8a144c28f857d03be4d041358f291c5e3d820aece8b03ba021c0ba8f170a7a1c0414c8f29029b03bc09a4087810e3d840a6841b1e0105360a681dd010e05347ab827310063d847949613084e10a47af938f08323da20a6c0871392021c7b0806308363c040228346810f05743328213010e3a2c0ba8f171e9605347b482cd042d05367a58665010e3a2c0ba8f17042e0af415f8f43029a0b2c780414d829a19ec8e781170ed208ec16885d90e15085e0ba8f170a7a201408c8779042e3ca43aa831323a9021e1bb806328c2021c78080131e9608bc40f84111ebd08be0ba8f1703ce3d92109c15d0cca3d5c1398f65042609f42a481751e2e14f44028119252a3c0c745800d2e41084e7b281751e2e3ca491a91fb05e105760ae821302322a5a109c0bd0426254c4c2421382ea3c5c1bb8e8b1eca3d2c9f381752e421cf43718f2882bb084c1d1815d044705d49f38f16842707740068b5d02bb3d9c7b28f5702ea3c5cb90873d02ba3ca20eecf5702ea3c5c29e81191d160164130417584263da40ba8423083a077478042139eca04641119473210238247808013005a3a2c2088f5f2992207c2138f570e1e52b20bacf5f0c8e10440ba4119823208bc1098223130908be780822f1d1605b47a5422f9e96084c08c8e092c35084e08c8f17100a14f47a58311298d072e02285768233084c0e58e091e9604647b0821303963d9478b822f068e004c0228f0105961044a4f8f5f103e3d5a117c8051e2e3d9400d806100c60f0415e82cb274a3c02109cf651ed2072c08c8f611e96079c78b829d1e5204ac7a184231e02045c16e93a483cf3da402082cd1116527c3a78f5706ee191c24184331e5212642008f42839704647b08e8b03963c5c7a5816d1e023d940f388891b7a0f246ad41e78a7a3d8c20e8f6903ce10247af41e790664e3c7ab84270909072e0e58e8b1e9605b47808f69083a191c0eec7bf1ec5072e7458f4b02da05d61118f0082333d2c20c8f6902e23c0411181751d1605c478088051e2e) (q (ReplayFast.packedGroup 6 0x3ee001925f052203ec1de8173894a056e01082972e4e135404940fb8006497c4a180208143000c08380db01ba497cb6d829100420a5c10f85090a1602842f8929309d102867b892d9127a19ac0c5837d02b501e699f807901424acc07240a185ae0b9414b854100f25a04ba595550282000c60f96db26720a444e482211cea30cc0098301086a2d740898cdc80f31504050405980f2000cb6d810724be037407d80592b7635440b9837d16b9016600196db00f2497c08380dd01f647c46a88003020e036c06e925f022605041be817300b2133449e870480b3000c4e4837d02823234593843300b1062e21c914882e736d433f41138006497c148873306760cf4198818a81f7000c1c28307060230b432f837506fa0b5c919407980064ce4b6d82911cea29d4724872880b3000c4df8f9b1d3a29a4a60953a8093000c0778edd026a427a01ac0490bf21dfc0a2402180f2000c1bf807906c6008401a853d01f6044c07795a71ab62eec02c82cd057e459488082531df501e60108079214e00d40778d7080f300d429e804101f6000c4e480ef00f21f2c42a90a300ce00d407d8d75028d01e601a807902260c446ad4035840201e4089800301de3ab401a906702e60b8c808417382e61c0400189c901f6019c682971a82e7080483382a300063ab401a89c901de0df482a87cb2a1e35a207dc22700060a444e48451040201e4089831d05ee00845b880fb02da05cc0d1923f1f0e2f0c6ad9359057a18144a340fb8a6a164417b82270522080403c811301de2d7401080fb02da04d405d80c102020abc7cc42f780060a441008079022603bc0a080212e1a05b409a8e231f31089e100807902260a5c5dd81410346063c19e8227171108068f88003040201e4089829705220bdc19e833523ce08749d0933f0026497c0d191811a0e178217bd1f1040201e408982970b6e063c0d142e3868e0c3c42a4201840201e408980ef091600840b691f12b4e04d402c8f9906c63f5a100c1df041201e40898003052e05042a0974b1c3a16cc2c082f726ee24cc36d8221267e003c0168371095e01e408980ef02da08047f38fd70a72221a0efc003067a35448f3821d267e087c008925f076e07fcbad40a180060284916925e80f301e418e800305c614bc24585350a7217b40a0881b102a1fc440881df067e1b2454384f915961bdc0fb8eed09e9077e0a08ad1233a082414b880d09ba12940ef42e381de1bfc01040798006044c54682e300f22a9c148833d1522089c2d09023080a497c0504227844e251a03cc2e315022a3418e8599123e2a8418b8113000603bc27c92e710f63fa48cd8ee500f241a218bca8d063a247c550800324be5c6c27c8cdb1532129425d901f0f2d0b8e546831d067e494455342af807a39c4a328513064a225207dc1a300060a5c07d84e504d259ba113c0cf0c49068e0018360829b000c6fb83008227000c76980ef022605041139047029a48a439e8d71212d053611390470226050489e913b0a56000c76980ef0eb6068a089cb5d029a000c76980ef044e411c19b81130a7a04d4ad3909700b223b4891422780063b4c0778227212e015c6a88d9d2b4d05360018ed3063a03bc89e8b5d0b2e05341138135212d05365ae9229227a1cf484b831d0b2e000c0a68ed2844f0a440018297044e068c18e87010e520df419e8d25227a4accba589ec8463000c38094b2835334b46a8890e8347425c00182911c462d72082ccdf0bca39ba081ce4f07e9000e1a68231055e000c0d48e51020604140d183b7077a5cb4171831707ea218c237848d0c0e162421d84d310ea1a9a18bc2af000606a4728867e85c7000c0d482af1ca21a0a118c2af000606a4728800d0d0506a60d181a907a20c5a0d4c0032e66068c1578e172c4a199c2378c2d062e11042e888cd0baa153451b41a3869a0abc99584f909f6000c082800d0462068c92395e7000e1ccc14881a907322d720d1c103055e13ec27c800304620034b99973507e604149ac8dc9265635bc194835d0346195c43f8d87127a003c3f041a392da0b8c0d1435d87e604149af87e30a161f1c2f843299ade5894714862f0c6a0edc80b93bc85c70c84175832907e90abe038802105c60abc082834d06ba13dc00683bc86bb000c157835b07e604142648417000e0b141ae800d11e50d762f88ce50a164d7c68e435b9e0a13ec6e4836d0a6d0d360018bba85c7000c5dd82e3020a0efc15784eb000603bc1de83e909920d343e487a506b63c1414884fb101e30b4239435b849e001a171c2af001a13ea157c2af00060d6a157c2af00060cf491942af862e0fcc00197352e660d7415784410522203c6168105052e3c145ae84db05c50abe2208003248e011c3f182af0b760f44b5c8d1f092a11521aec003052e16745e2800324660a4405e8b5d16e213145e4435b8cda000c7f1431780e20082171cf5109fa1414500402180420d74769831724360b8c5ab431780420d7418b8ead05220d6c0a082e3273e0dea18bc02106ba3b4c1ad814127ce356c15e831686b700841ae835b1da50d7614b8003020a03ec5ae835b066e555c9af82af23860c4a1adcb5d063a0d6c3994337852e03ec0ae85052e6d0086010833700060c745ae835b85220cc419e8b7117524cb45e4433780420b8e15e8d5b1d5a0b9417184ae862f) (ReplayFast.packedGroup 6 0x5fc148833d067600746c2924880570284068802b02ff13e40e49233062900ae0158003006a13e41488331067a0cec97382eb065a007417c8c8b0e8e12444aa402b8202030c05d815f1b1e00aa0afd35901a2000c4e480a1006a0a442398dc911c21c0465c402b818200d410582eb023e00ac4908dc908a904e600180ef22ae3b748288711225504161d684f881a300d4001837e816715ec00340a189f200d4105800301421b7408382910472492473a86570ee65a344588019003a37244a240a189f200d4a9f92e10ffa0cc42548bba806b028400180352db613e4180820f2e3602cc0a0953f01a202f41038dbd020a0aac1988929116e26345af813582723502082c0bd00064504115805d0aba189c548403581660504a9f80d101420404b868113006a041409a8511041e148c64084f92dee18f209ac003014202cca9f80d102020504b868113006a04141be89c902fe263427c953f02fe003c09a815f094a0a5c049953f017a1bcc36f86e503161e04148835919e6081c2c6818f091e0cbc0d98a8d15e22db47fd8b5a836706cc54c8bd71ff62eaa0d9cb0b15e6078457c417f826a13e498a817f0dca0f641038d4e82ff13e40afc207060504d63b984f8806b04048d88034822730b44e084010a36143429192b8820b000c07785791d3a3e6c2c396fc8167000c05080b32db630b44e484732a46083c4638bba81a30284616802100060a5c0ed80b32db6057c06894c91392024c0d988f125ce11f408240d1800602ccb6d81eb185a071423981b30bc6077a059cc2d070a1d82050c0b300060284b8d810701a20a5c04980bd09f2044c09a81410d9209245df41358006272406d96db004203bc68e8d4d140208349718259103217942b0850b0a360cc40bd9051213e1904b7e411396be4d642648b488167000c050925f01a256ec382835b0282000c92f80ef19ca5c340798135078d028606880ab02260a5c04980bd2b762e0c27c829106760cf419884a5068205fc3108599284620dc41a873f0eda0284059826e838b13dc0e2882c83bf4b9c66e41138226076e0a082972e1a024c024c1410042000c07780490bca3b6c09a909c8227044c60f84f8831b20b43508cdd10da0632089c0d1000627242398f05020213e497388f1000e0a5c049802100062a5c082886d0bd604cc7398afa81a313ec2288d6f2a7e000c0ef8107177603449958dc916ba2a5c5cc8113158e2f040ed8afa83bf077c6e484f90186129427d84511ade54fc97382010662111a100c7b70e66001a0efd53f177507464d3845308ad02260018088835f14fca0188c307ed016e177805b0cc5068e02081d0814b0214ba24017814a354400b4185a282097200bc293014a008c0a68085052e0cf419a80cf0d7a005c9218d3b030a29b412c81a3047606048a041a3804611c20c2c293014a033c00b833d066a34ec35e92430046219a00bc0852a860cfc14980a50d7a0cd419e814d052e0054042869909ce1ea42e58017034504e6337805d8272017430e41819a3a1eb40b4c5951a81029619e80a5004605a4238808519f505a61498185067e021419a814d052e5e3c69d8b830d3a00945368203030102961498169010a0cd40a68297067e2724011818522d23edc5368259014a09ec0d740a5810a498445480a50b96199c616950c835f1a147168ff90f5a2a0a0d4c08513d1068e5c181819a3a096a0b4c33d067e051a0b2c2fd139105360429321010a0a5cba2833f2af21d1c29640fb8042287457d8bc3003e2d72066cf071e9e05b474740a18972590203cca1516c2212c5b3406f867a087202cc06f00b20cf419f81df1e3e0c32037c05900060a4419e821d043e479c39496db0a1a004caeb405980f2000c1488059101a04044e48cef043a48b416b833b06621434050806f019a1c0469681a906fa32da066c007191a0a5c02480cd1a8a0b12066d631064d01be001922d0a1227240258291041201bc487922f2d1a11d4372837d0462353c0a68c9880df000c916850d0a1632344e4804b0522082469680cd01760124037931d2c4a06d466e406f8006272422880ab05220a5c2dd8955030203ec1be806f2bf210e40cd851881f70a5c07d8d2516b903ee6538b2b112232ba066cb4d0496260c5dd40a180b2000c916821d06760b5c4e4804b0522008405080fb169a0334b52950b013a06bc2f4824b02d2260cb5c890c81f7028402c8079043a0cc419d8cef101a000c4e4829101f6274c4d9815b11460e4c685962508e103ee00189c90522000c26989d313660ecc1be815b079a324448940a180b2000c03c8101245a142410e833106760b5c67789c9009620341488021052e03bc10484eb09f2028425d80bb1bca053407d801b10da0594a9f837d02fe56ec9498093017a0efc2cc82510f9a35f20b2c05904122034001821d245a13e405084bb05221424198833b1bca0b5c0a684a513921144223978f1e0903ee252833100062724228845500562554087816506fa111a050c0590096087419d84f9262a48b4286850905ae203414896a52b8a542c0d780a1185a5a3436f965919e50286125978f2c623c1202cc0790006354414889c901420af419d833101f65b6c99c81a300b2000c08380db01ba272492f8291052e323410092930a2617c42f080488403000c1be8274834734b473a865f1a29))) (q (ReplayFast.packedGroup 6 0x2e2c080884b172105f6002808506fa0d4c0be854128da4e6c0078011031609e40c580850d921afc4c9839f2ce25b041508b7682fb02142c883c91716024c08092030dde1bdc5cb962b1721001623e8005010a0f0a002c47d139213ec227868503760214aab842d000a08048768671080a12b2002c4fb089e00140439767240e0eac9458085066a38741a7400589f6555c227868503760214216800516d231b4bb38184800b13ec04382b72aae113c0dd83ab000a120c242817d034e01d4161841520f9121627d9557010a113c0dd82f10859120e22780ff083255ea15bc4fb2aae021c22786850376021421692072e4e43b4100827b0ce236040d383b52af61b241ac42b3810a38720ddc1bb09060adc1598085066a3872241c2e3139106ee042847d038a120c61681bb0a2a21e42ec950c8377272417182b9066a0214ba58483185a08ac0dd448393920b8c33380ec88fb27241e8c00d07a111ee26f81c488eb02140e240c1987a30ec5ff80c126362c3a22ec3e525da5d92062c0c50231021e088845d010a071423182af010d118e19f83d888bb0cfc0654459810a1b4a22bc0852f460eac7ae83a288a7021422c41d7905e075c9c0444d810a16ccb408d0281f703ec5e44441aa6a0ed2164c2c9183110ee99f827a88630ddca09442b84b2073a214d41304dd0d261a490668843216400343498962411a06ac34901aa18fa20dd01b04ce3c420d7c6730f5901e690381c4802b00540d74003800601e216fc00305bd103e0019754880f000c20744058006118a122c00304890e3e001838e87f3000c507438980060e2211bc003046d0fde001880a827b005409e421580060852054c003015107a600181e88297000c0a5435780060d5a062c0030189022e001808a87db000c95b43e9800620c21efc0150bad0f6e001896087b3000c22e413f802a04fa0bdc01502f50dce00a83728593000c16443d1800645a21e6c01507f10f060018ee8873f00542934387800642ca1bfc015236d0a1e001828686f7000c58e436d800631321b2c01515cd0d8e00a8e3686c3000c532435d8006315a1adc00307d90d660018cf6869b000c56f4225800608921a3c00308410d060018820866f000c2e3432f80061a8a196c003122d0ca600a9210864f000c941431d80063d6218bc00312f50c560019578861f000c5214303800629ca180c015202d0bde00a917a85e3000c61242ef80062832171c0031f6d0b1600a8a34855f000c80542ab8006278214cc01512710a5e0018cf88523000c667427580062862137c00311d1097600a849a84b7000c4c0425980062542129c0150a99092e001959e84930054473424380060e1a11dc01511b9066e00a819a84730054630423180065392113c01511ad083e00a88c2841b000cb10420b8006571a104c00313f5081e00195b88407000c8e44201800629c20f0c0151165077e00a88ae83b700542dd40c980060322065c0030195071600182988367000c429417f800628f20b9c003149905be0018a3e82bf000c51d415b800629120aac0031491050e00189f88283000c50a41398006288a083c003143d04060018a1681df000c50440e1800628ba06fc00314ad03760018a5881b7000c52840d98006286a068c00314a9031e0018a1c8187000c52e40c1800628e205fc003144d02ee00189f68173000c52040b38006282a050c003145901ce0018a7e80cb000c53e40598006294a024c00314dd00d60018a468043000c51240158006005200ec0c720a5000e0018035052e0074010804924be5c72024c021052e007400180352db64ce46fd8f7103e2036c06e8291028227241be83b7127a062c92c84e6806b012454b801d00922f0c14b8093006a012457d80ab0185012605980bb018202ac01a82970126000c4e48451003a0504148806506fa0d4c1af870108e21c2402c970d009201cc05c86f703f602845808af708620c2c3ea8af50fd20cf44d984f081730a4401a8297012600745b383dd067a0cc44d984d080e72a845408a9d15261bdc48892c080cb007405f814100420a5cb938101012600d469c8291016602ec0558d8f017204cc0688bdb16f60364039855117ee26cc0ad90010f220cc42698241039e33c40324073803a000c1488b7b069207cc19a82591766090c0c380731d2d034600e80bf00420a5c04980351a72030e00189c908a2028637b84b5014102fe14b809300422a6c1ef8aa0817304cc6c78006816702ac00e8035052e024c00189c908a22bf454c8bd10dee37f4050d2dd2c8101965508141000603bc33281331f3e3a8442a9004806b000c0328e6b020e00d45dd80bf017221bc1be40658006272400e8021052e0384b8e806500ce0df2032c021052e00740708f71067e000c06180df1c2a0ccc0b94035852e024c0018e6b020e2eec0a088f5006a0164b86804906763c7a00ec059003900d608082f080574b7cbc583652525007601a8003052e028400e81072e365b6c99c806501b61b743808a7509f25c2ca9787470a12144c67f820702de1b044f8898f0b663a0c2548533068602cc15e802b1a822d7a015c00301de364c0aa8b5e803b00d405080d1005600740af82bd0176030c06093590006272414b8473254e1ec46c2817f00da024c6388f05000e04e416281430b3204cc597417f847a198445f401d8006) (q (ReplayFast.packedGroup 6 0x55548ef407b810e01e405b802916ba03ac8c4845308d6024415e948300f60ec408c803b216210ccaab85d280f746548cc913920ca19bcaab95551d0e2aca014c47d01d6059405b80851c3a01e4014816702c207ac048807b03b606ecab585b308f627220ddc8db0a7e0e04022961c80f702dc0428e1d00f200a40b3816101d602446f4807b0a7e1504b0e407b83d60794042956b18be16ca014c0eb03d201e405b808500f636a4a76802880f7272403c807b087e02dc0428e1d01d602440439557038a0bf4171840323ae12240dd8445051a0baa0ddc085186901ee05b808508fa01e4075809100f6112496194ed1392555cbd5844481d70cec048c08700f202442d385af000607bc1b481e106d606ec04280eb06e507be001941308e906ee001808507ed0246001808507ee002a03cc085016e01e40dd96812e8e0244002808507ea3422048c079016e02420ddc079016e14fc048407980f2021405b897f0a825a04ba585b30b0207bc0dd4209866226220f7c1c5240e39820ddc3a300f2555c23789c8834f0fcc22a883e828b0f945b44079816e021470e80b700f20ff40a2833b09a606ec68281a68377114c48941a7816e0514229847112ea01e419d8e7709a658946e98de9010a02dc19d84510b22071450283311aae2cfc4fe826f07a505160d3807907fa05120d3c0b7010a069cba58079010e01f411c833b09a627241bc82bb0881069e03c83fd07a2069c4e480b708a5069e2378145816e01e419d84d3173502de05b80870b5e169c3648085066a158c0e294130bf627f2095cac104120f941aa40eb8bb20712074c189095634ca03cc087010a071403c932f016f0cf40014079810a07140438079016d037e5a09395169d01e603c80c10a82037a060c0851c3a5d1c06085b281bf02140438079038a4cbc19d82bd04de1ed2060c5812c0d02de997800280f302dc00992970182021c26080851c3a02dc03c929d0802037c22989c881bf0bac04840c185c602de04384c1010a5d2c05b80c107a20714997950c8183272405bc0b7010e13040428e1d25325d2c1d5847108de114cb12897507220e8c3f3837714d2337474e86e31f3502de04384c1010a387494c974b09860eac0a28dd3008a02dc238846f08a60df44ba962507220dd205bc087098607a203cc08707561304042974b0026006c1b1837f0a7e15044ba8079010e1304048847123e901e604384c1010a5d2c1d5801b00260d8c29f837f12ea130c23881e880e701e45ca82ab010a164412b84f10fd6494c03980b716d24c8c61c40b7810a02c4326960912c501ce03c8b950556164403990590662037a03cc2bd00f102460058003010a16dc1f6809106be38740e2932f016e481a048c0050006021420583ec80f30014005808500065afc1f64027836a5082005c005010a002c0888085000a3874ba58003012201e46e484691182009c05bc3fd0756244a03cc085000a0244ba58079000611d4a0995d9016e0e148e2833301f502de048800308ea504cbc7933a81232e1c0488111265611dc002409180f204440018091240e03ac1cb83af089a04642a082c9079225e45ae4091812201e404280930ace0014228859109f203042e085ef10361fc405b80e91c864662074cc1b0c46091205bccab19ea2cba048c079010a024c2b3811100060efc1d883ab02320b24628803b0b2244fc725919d22ee1584334809106a21e8c900838d0ae6104a03cc003010a02dc27c8111075601e2013d625004d02de042834c801714fc3ee863a8007000c042800b17765c74074932b118248f420795e712920d82005c0e90006021470e800b016e53f4095953f06060d6c0a3842e8257001407480852e96000c05b8147071e38740958c770746043e0879292825702140748e1d29fa02dc0a3843b001502de07480851c3a53f4005974b0006001405b953f06060d6c21794a50e160e8a05bc0e9010a002c2db80030b2202dc995830306b6274405f40b7810a03a470e94fd001616dc001800508a21644995830306b20d6c100842f026e0c446c0961f016e3d52005c0e9010a16dc00190ed2656021400190ed01d20014236884f08ce38742db8147001613e418b84bb07fa04ac2158172825726fc20380b107c62c52074d62b000601d6042826e8007000c03a80e90d92346c99f907a81d301d468d8003267e3cb4364822b067e3414074906b083a4192074c12b27cd000e03a8d1b267e000c0748d5b030b41ac2118f8681d34cfc074800300ea143468d95bd121e2e540becd5b0691000e07480751a364cfc79692e90a1a564418f95bd00ea346c99f80051e5a045c22880850b22024c147890f09f2341405e8003069204aeb9b82cd056103a603a8d1b267e02142d981110b0204ac79680e9028d04ae04280751c3a30cc63b85b30b025d2c088812b2b7a03a433082c507d104ae04280751a3630ccb4080050072048c21a40e9838633aa062c28501d902a606580c480eb4cfc074807502fa04acb15887b0222046499580a882fb13e4074412b81d202141e486250d8a230486940e9889e04aa03ac075000a03a423392df06560012074c07501d204ae0028451010a164499f83c9030a024a074c0e9010a421429f800508a605ec21281ee80eb001403a86c508a501d60be939d07921bd46ad807520d640440959066830b) (ReplayFast.packedGroup 6 0x22e18a91c70115010e0558071030a1864044804308a20ddc151906720aa15241e5800d1f0e5c8c834822306a21e8c0918227083e419404981b312062f4405f83ad01f24174391856f104608ba0d9c04301120ddc0c283cb1f0e02ac0388451001a419c111841f0f861fb4411906505465c8c1a887a320d241542a4861901261fdc0d98107075a41742b7822f8e9a19148f1805b1aba4042113c46705c65322091c1850796335a02dd06706a21e8c8ff91e10ec6016ca3f8427206a0bb48e78f870822418409194c88087010c8314223824e5c8c1639054808711440218379011106160cf8184842b00540ae913903920462019c03320d1084ea09802c841f427c1c5912a84072f242cc809280cb2ae40a183e500c90396072845681c3481c0164017802e0382095c0170255080600b842883f3005c49a41ef802e0852049c0170125014600b805083cf005c5b4414b802e052a0e9c01709b5063e00b818e838b005c1e041c3802e0dea0d8c01706d906a600b835c8347005c1ad418b802e0d320bdc017061d05d600b830282c7005c1784151802e0bba0a6c017055d051600b826e827b005c14440fd802e080a069c0170401021600b85da80cb005c55d4063802e019201fc01716a100c600b8c7e805b005c0e2402585fe57aa011c361002f005c01882930f260a4c0698031010a00941db858d077a088c6d7803f004617242e580fd03ce0fcc171866b2762018c1bb802d08e20a7c6cd813d1966084a09ec0fd015d00b61f98031045e0094449942105ee56ec01680470425018e14980d30062021401283b70b1a088c2e581e706f2543414e87e3243a018cadd403f827a034c0188223000a008c2e4822f01fa079c012808507e60b8c33593b1000e093c01f87ab0eb2051470480470fc60a7c17b8a78828b001c14980d3010a009407e816315e239bc98f813b0ef904f6018829300e21e4a07ec031052a0fea018c02303ce0cb401840d383ce00c4011831c814b034c07e4025804a0a5417e40258046272409e8175014a088c0f385750b9600943c986dd10ee0dbc237413d827a15ac0a680850526008c19d8333038651940a288670d720ba431d827b16ae2e545cb86210039051619d8023139227ac35c8470827b0c5404282930ecd03de14389210a423a92078c22923a903a69378c8e81ab114c039407d80c209f41f9952e807700340394015a08e09a41eb95350231001601d8edd00520354364811109760acc0028edf08463a049578006800b00141728d751d51001601d8edd0a7e00140bd88cf00fa1b2408a8ed9002a10243048ed481ab00ec76e805389f200a201dc03b23e2014c946803a80a73a2441d8ea88077001c01d800700a6107c76c405380a603541218ed3101a3b6c2c88ea901d20e8429240e9874240940d140d59d723b6c06a8ea911ee3b4a06accef000e2034029c4231dbd00ee0938e89007614d42118411083e23cc76f8ed51db218241a887a323fe480406a842708663b3c3b180531d7103561fe94af08f247a4768405380a63b6c2f28ed280a73a2406a8ea900a61cf475e4053807614d402981d3034a0af409d824c81ab00ec6b08ebd04ce15c499a40ad822a1a1203cc6ed0c9210dc03c83c52ee61f542ef8674811f12dc93487eb1022494c3f487950fea0f943788345289650ec0c393170d1e1e7405686b10bfa054406a865501a6023a054c0f1067a02a4228801706da0cfc014811502de2c4c62580e9188a07fc62440f1867a2d5a074c0b101d102a619e846b08a200a408a833f002e0cd4054835d06f607fc07080f7027a03c207bc25902aa056c0bf80351aca1a541f8934d0cf103c61bd82ab016205141dd8c63157223ec07b8157068a061c0788658828b02c41f281ef157631940c484d928510386603814501c102a6014815301522d5a0a9c115261502a62528115067e005c19a846b0052243c33f864302a604040588b17150a02a458d4153838a04648e282fd062a062c1be40a988a20d0427787ed0fb2045421b80a903fe2c640f78c04827b00a408a84a50d9606a434d837b07f207e208ac115139208e43434115822a1a1c319833f028e1b1c318862d041e1cd40a981150cf6022465e8003019e0cd4a29969f025a032c7b881b10c4a300a096c3bd044a0c5409e41158c6218b43638e910c661a0c329927f28a6033c19f8227028e04546ad812c844f089c51894c92e9a5cd41cd950c847318b431881530e6a07120f7cab7006a31a409981d787ca02c437b81d6802b005400141e9826e11820f1c08504d50786042827883b70cfc695402b80da00aa0ecc6e5086906ee01881c482fb1b943a14161ac5600a203ec08500f903ae042974a81cb58c401440df868a078a06dc02925a502de14d827a812300a44de405384ce014a043c2bd0f1901ae035870080f7253406d40798dda076203ac39908460172039c4fb005301e4042816107ee01d40b0802900f602dc03c8453010a11ac22880eb01220af4043859101ca12941d883f7023206ec0be8327068201cc06f41bb810a555c2a084f306f903960b08029016e01e4229808508d65d2c0758091057a06ec73b89b502fa555c2a080e521620b7c12e41bb874610cc5bc4161816e00a4229851700f101ee5ae8079010a01ec1fb972680f702dc014845301220af4a41807b0072)))) (q (q (ReplayFast.packedGroup 6 0xdf4194832d040620e2020c0b7043a0cfc946801d03b636dc31d86650ed2114c0e481bd00120254906860901024c440e88bd901d2107c4f78087057e3efc7d18f9504ca01048774087883e114c0e88f8f010e3df43718e95001a080a043c1e70bca021a074c0e905820b2c81d40e99f7a0afc7c640958c7619ec3b481c900124a6c16582bf01d23ef440e946f012a047a074c1c908a603a40ed8db708121f147d440e9938e400205bc21d03920024946801d04f648344894099850600b200ec01d0666341200ec01d06620872041c3ff1225007604c80ab06660cd4112831500e2007404180b7005a2d74074941301f32bec0498bbd17924aec06340e986620cd407489fd0ed20dc2074c32507c2173a05bc02d06620cd40058009016e07e40e840b786620312041c099066601c400e80cb0662089419a80d50106001c07480b7003625c2074c37d103e21141d6943e816f39dc2698fff1f1a3a7c37193e71f3a1cf40bc408386660cc43db4071801a020a00ec331001200b41998335016e089413d80c513fa000c43880e900e203e4211801c81f3161c16790190dc6421a038c871000e161c7be86e300e103a61998af10662002419a813b000218ac5b6409981d2065404c9535139103a619c89c881c30cec00440c3801249f4a7581d081735d9c0164009817200249958b8881730024059c07b003618ec154408f811e04a4424408fa4d21fac92981fd011e04bc96a400996ae04045c88093001212d432640098126002457a833f172d00265c893ef001202e45c8859901660ccc0bf868f139902e65c881fb03fa050a05ac11503fd01960068088806b0144002401780a20222004c1630012006c5ca4009817202d4032815b001201ec0b98665002e11440a1964b00f2372401a40b9816a02e2032c0b50012005c233816e802f13ec004c0b501d2002419f81728013002405a8155018600d4253845f070e06c4332964b00ca01e42cf869302b61fb40af835f0fa23104a10400981c20e0c07481a5016a030c01a81550cca005c19f863b02e6592c07c8127264e1044933847f0f561f7c00487e90b3d03e634684a70d5a104441b879f08fd005e07080e9016a05540618035094e06a40148665075a005c19f863b02e616644ed40e181c20e1a074c0b502aa030c01a84a7035200a43798665038619dc0c481f70fd21fac3ef925301d20e0c1db80ab04b206b2074c18902aa129c1c381b1105612040ad83ef06be5084032812b2d12057a061c0b502aa117c1c381a9005219941c983b70766130c260817306ae21140a7842a816b058c05a807b0cca030c62d8c5309f613e42288a991976112c03c8afd097e3152061cdc9016a13ec9958451028e01ec33280c301d231ac58c8133039d03a603d8b970cca073cb25813300f22c5a061c07b0cca2adc5428abd24de2a0c0e740b58cca02d4b188c46816b01ecbd38c4517924cac0a395e7039d006ea9f84fb005a2eec6b784f9048e02d403d84bb03de006c061974d03f220e2061d625174a00e205acd6f09f21144252888f11120cc44878bbb0976111a051c8b9125a0b1c6a04085850a021204ac1eb0dba0c1a03ed51d00ae273a023c047011101ee9ac84fb177611b419e84cb0185016e023800d00b619c410c40719f1e0b3c843405b8636014600680ff11e6106420a805103964552028c00d079623ca023ce09008e003403980510b86105c479866f05e9011e0068218808734741658398807b00a41d584f8801b03a40068095008600f492380470b8604b2023c00d01463824028935f0a1a011c04a8451039602d402d84231fd1016e252809300e2166403d807d00b502d607c809480b7016c050407d81261bdc67680b126aa2bfc19f8be080f7024c2a8805b807213041718402807b010c051800d007a129402d8215227900f6051800d012a0ecc09683bd033e00f4199928a80b7028c02181bb001a02540e5805b00fa0a0403d83b719ca02d494595470bd219944dd407b85f61d2202dc03d2e41010e051800d091602541bb93e700f6043c833906920aa010c2a483bd023220149df97410ba6016c33287a3081a47dc9a0827304fa0772087c093012a1144038804716c2050492380d708ba2d9c27c80f989760b8c0d3407b8146024c006809500f603e41de81cb1c12310a07cccef245a001c2a18c3e8147028c074814507e611b405e800d012a0ddc1de8ce50be2131c28594ef01f24d7c09a8d1c81f3024c01681412826293a04ac09502f603a6218802c812b1ef408c84630129030e8b9830c812b0b8c1f9800d0f7a030c27c80e90666092419d81970b8602548cb817681d32a6420b849715fa04cc7f240c383960ddc17187bd0232030c236846707b214cc19d83ff24f200e2061c02d28260fcc006811909ae549c19d8333107e170c0bb972102ba0f6c6e5873d27fa3c7c089952480b74f9c2e9905500b6404201ed229007a010a05ac119100a47bc1568216807b356c165803c80f74f9c05a401b8052164403984f902c2129443d811102320eac99584bb08a6006400582bd0662006c1048433087207848f9401b81262f2403d86ef289620d440b85ef0b7a16fc1ea80c3164a03a46084019805201cc0b080eb09f2044425d80f900060e8c949810f0032006c22a40f9805213e40b081110756038206ac6c501a9) (q (ReplayFast.packedGroup 6 0x164012805300ca018402e860b05b631dc01682850506210c8ae406180c200bc03d8111004a008c036c0e5076901860368053005e13ec0328059005e01ec01284531a3a0b6c004863b011235bc99d806080db014c02c802f00f60094032805d00160af402c8065004a00bc03d805d0222000420f882709765b242bf4065863e0c62029c02f00b2015403d8065057a1814029406b80f611b431d405380ca0164012873d00a60e641608d1c80cb016402a800906760f64012802300ca00ec1db4065805a0a140128023139201940f183b680cb009401183b480b300bc03d802d05060164088933f252e15040f080eb05ae003c0088013047a48bc17f81f108aa12ec0604059809200bc023802500460edc5758bbb00560df2029c04308360742024c047139100be0178025004600a41db403d8aa63502017c02f07ce008c01e402f804600bc01ec03d15d60c7201ec029004a008cb908119008e35448f88313005a2724228803d1a0e002419e833b0662029c19b80b10296012441e8058805f09f40468b0d005e04f407b85c4804b0094032806b251a007418c807500a6032c103804100d9014e0328075003a01ac946802300a601fc3638225062a01c41a1881d010200b41428283240e22940da80f1010e0df431a8476810300740328075004601fc02986c7068601ac0388315003612a411e8c7108e635cc711407580524e4422c406b9aba2722029c05307650196012802d0e7a4a3400e8285050601540be84e7023e031445a82f9108608d4453806508aa08ec029854480cb31ec105405585d609ec0044025808e27249168509256600b4406821d0096008c0128055037e096a02ac283050a07c41ce806b02ce243ca59402587660cec065402380460254012403d85060b5c08f80c4804b008c02a802d050a011c4e48025274225f48f3890f002603b47ee402580460cec012803d077a0cc40328921091e39a2032c023067a0b5c19d80471392009401e83bd00aa00b414284d301b6123407889e3140a42ba02ac023007a00b41418285008e0094275801b23e2041402a821f0442236c00780111aa20cc427c84bb095207040da823d03e20bfc4d485f1077e337453489bf1d3a00e404980bd228e17941284055804a4cac011803d004a0ef401185430a1200b4142828323e201548f38331019a0b5c02389c90a1a006c27580250976042c917847306fa00ac1df8065017a10840c689bf1d3a00e40b6914680cb150c53440558046086c059403d805201ec2c08541012d008e012803d00aa3574032892300aa00941d6802300db001c034c41f21910196011802500aa0eb4491823f139200b41418055003a00941d684f9004601940c58201028a089430b835f07260e5427c847101060454129834280cb2724020c33b008101564919721004601942ae80bb01260f8c016805528260df456240559246009401180650aba5c8401683bd094a013c14182850176024c1e380f51d0601b42ad91d504ee08a49178393072e0e541b284e30322077c67f8109024a14a42a281991a82496c13086c7152a17942f38a810f46015406f8aa680cb248c68e802307325c8403287ad09f605c405d809307ca2a82030cd41078e54143d58715117224b405183112959008e0308029004600941cb809901020fac0348074810300940118061251a051c19e80da80eb071c2fc813f11760522030d28d004a008c1c9892300c25e9c03a801b09f25584a78888f00ba0af46ad83a880eb00f40124061804a008c1cb839300c2156c1e784fb0bf25764447845503e101861098023804a248c030803d00ea0cb403d8023251a006ca7580fd0c42017203ad721013a0a5a030c025007a0184040802512464a341de9721010a01d4b1884fb25be00341be4085a51a34740048101022e0732040c5850aaa021203ac923251a071c02e833d09a60714247848d01a62484b128a0480c3009406a928d11120ef2012c061005a0a1401280e9114a01d411880cb003a0cec19f881d031e030a03ac0251aa201d403080e91246019404094eb29e201ec1318bd1067e37f2040cd5101d2157454c407580c200940748923210227246eb810d02d23472030c075139201842c7407580ea006c0128115005a0a0c14280e9124619ec081830903e202040878263003604544fa410f81964a3419d8041069501d66a8802580ea03240168283050a043c01291e70442142428591f1067a0cc406689131b7207c41ce82ff10d103364368121119607c417f839c809b060c0044025801e00b414282e100ea011c01682850192043c008800f050603a4491804d00f6033416b821b004a044c15a8bbb245e0f7c1e692ce822700b4008800f0506475411e85130a2a0c041d240258026004422a914503e2156401240cd802600440168923043e03141a1850b11a9013654c804713920134064847108ee044c19e849709ae0f64066411392fa217c69440c9813a012c064410f80ea011c4e4802d23e20cec10f897d23ce34a4285890f1776004442f83a70a6611c203ac07501960cec05b4075924601d4074805d1a3a3504337802d050a0a0c2fc8101057a0cec19e80bd121e4b840748d4123aa4a8c49683c70a920f640c781ed1e41040668e800901da073203ac07501d300a403d811080eb248c03a409587120cec10e40878486) (ReplayFast.packedGroup 6 0x2c00185e90a0e30842698e772742098a000c1470012006c33f89752c4a194400084d303420244009400192261a844e08ba5000209fc0ac401b828e002420083210646244c009c4d709a6128c1c9803902ea10bc0d1400d803213ac00a800f001600340098093004e006c054833d02a600ac19e8147001600bc200827b13ca110c00080b5061900be19e8cdd0b0e5c944f2890f28b60002015c6f708a20d0425284f10fd61dac0a384eb0152002c00180ab0196089405a83ff0072337474e8f9b07ca161c02b96b504e1009e009801909d6005408a8470803700642758026802700640078451068200b401d80132c2212cc3f5881101261664276939501a24c6c590401389d605d400d80131615006e01f8063006212d405896c680271bdc25a92c10c9a004c3f580dd0266594200cc0930032006c0168015017e2f8c155802301622fdc5508157066a00ec5d9814517b60d140c381b6804f00542384023805a02fc058926f0e422f445f5932f17b5006e00780230036009c0498599016600ac4929347040900ae3768ffb06620362013c01b03e601ec00a800f01662fa4099815700f60284058802d066200ec5dc8be1068a061c0d580d70235006e03d8a9909f212ec5538093017649bc54f40198032006c00a800f017a2c04007807b161600b432486ed0c42024c059859906622be401d83450d1e2bfc35785bf0b0500660078b04802b003c2338015160a1144007846b08ce005454080b9046e0544016809315fe58143f487c104e6109c00180bd01de36ecb099371185a2bda00ac467002a004c550401588d6005400c80bd026612d404981d704ea201a00cc00318590056233846b0266006401a800f0016000c0168273000e16c49468de923e20cf4a758d1d1e1210e46468015041d0066233846b00060d9a009c4b5005d003e0078011800a00b2007c33b0666003c4f2816b054a002419f80110b160b740078003005a00440718f090a16144c19d833313ca027c0b582a5251600240e381b907d60a6421e84e303b60672008c3330676003c4f2825f0e5a0a94004800304f64c6493c846b0cf6548c283400f867600241998019001600f401680050076003401391f1043e479c284850b0a1a003c008801305720004015837d0fb64a4c18e4027805a00140068273007a0cec00480190016000c68e80f300ba0f1c16782cd07323ad4033838b12590006005802700020b0c77e8fa304ce3f0201ec02d06660cec00c800b04e6001401d800d2742350401e806b028a5c8201ec00b000603cc1e38e830aba01f200cc33f00164a3400e802d00320cec02081c9016e001c0348281013621cc168825e8077000cba940338b322742017c0930c9a02ea015c00b1ad50066025802b05220014023837d0032260c453402b80920104019802b075a0322015c04b009200cc002803b005600142338019099200ba015c005009200cc01d920704e600d4015831d19de001c406811d2e0500ae0058003227a425c015913a8077011c1be403399de2034350402f800608c4125832f238e039a00cc003011500562a88092800b000c00289fd002a0cf419d805e802b00ec002801522ce009200ac00b227a0c4c914820300de0462002c03b004a19940058019178600cc115923321ea44ec89e81d3067e279c00280151391001601d80252276024c005913d0bbe164c2af85611bea000c84b80c703fa23bc379827308a20224bb287e90fde1c94002802f00ae0bcc30085a280670cf419d80fa803300ec012866504e6002c001807b04060064044919b1dca00cc854913d00fa05b44e5804d05ce3fa201dc00303de062c4fe9207282613ec945824708720952017d51d014a498a015c6cf2a39009e167895e804b008c012833f1792024c06393ef1785009605e8003005a009408a833d0112272401389e70ede47c48f389fd00260cb40ec8038804f009419e8115001200b4001889d00aa08ac4fe832d1e5900960c580fa8033080c02382110126000c01689c908a2031c00c8bc32eca07f43f593950ed62ef44fe824104d90066063809317921bbc101800b0036354405e801915f6242c5e08dc91775006600d833b001248ccada400b805201ec00c800b0676009433280930ace2f240888591018e2bec485856c804b00a4011c01b0179000e01780430c3201ec01e80eb05660164011802d0506481c001833b004a08f41ce800f1c163c92012c02f007a008c03d8111005a481c001833b0662010c30c8073005600ec14182850e7a0acc02c8025004e013c2fc82d9253a014c36f82ff03e21a442a7405f868e03e2029c07b060a139c0f28ce709761272027c23300aa05f442184e719ce013c0cd403d8e7a01640128d1d008600bc00d803c808700bc02f801b00a60184032802500b2350468e8043017a00340d7405f804a0164029806100ca008c021805f0aba01da021c059004a014c030806500ba00bc03d82031e4201ac032805300c2016401280431ab501960328073005e01ec2294065804600b49038003057a014c02c80251ab63c8a030c059005e01ec012806500364b6c004863b0325014e02c802f004a014c030873d00ba01ae173807b003618ea030c02f00f6014c02f800b06760d1a02fc02f00f60094011873d00be01b4088405f80b200bc012805d05ce01ac02f838080a7))) (q (ReplayFast.packedGroup 4 0x2d7a002c00b005a001427d4007867a0cfc03d8007017e2c1400d8b66800f0cfc003400b80222d72003c007004602f400c804d08ca002400c80ff0016004caf2800115e1008e03d802902a5001e03d80070cca02bc01280010159001e3db814700320134003401980322a8405d809300462a3419f93ef154d008e05d801915020074546401989d62a34008801909f5007600880011392007400d81f50126008c5fb401d803a0f94049401d8162069417e81188037006c00880b1034a007402d833d0012011c946804523ca064a00ec0110002272200dc01100024204008800113920144058801b0052033c3638115066a0cf400e928b013e0ee400481a5122a2a6409889a1057e3bf200ec0010301006e0088001034a059200ac62b03d227443fc889f0d125d0441d87a305aa1dec1534013801204c4188800a801b0cec01b8008801703fc00381470666051c19f800b000200b400281768017002c332802516b9002e23b84f9028e13240078c0e800b0034002846d08ce114403d8dc903ce2d8c05e8b6d16ca002c546400d96be001600080048017188403c4003830e1bbc1f284b71c06023a000c015003213ac238800d003a00642758015001e002c19a8331028e0004001831f03aa08b2001c00d066a0cc40078015003213ac00e80010cf6) (q (ReplayFast.packedGroup 3 0x1c05e851d0019001e005800500222d9c0008093000e15440018b05001e1bbc00c833b0012338c315813717420f741998bb319a60b4c3c386ae8023003c259800f0006006400880ef0282038401980928023003c0018005000e00445788333067605da008d3d10125003e00380031616006419d8b6d0012003c4e48017009a0c2c6718ba68007001c0018005014200745b64003803200140058011000602fc10680930282247c2cc802d028a5d9c99781390042116c1454003800a001c00c8093003a2d9c8b088d90006024c93487eb10221fb43c2873107ca2d6c1988009100204c400a4011800a05345e88107003e) (ReplayFast.packedGroup 0 0xc002800b003200445b38b050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38886 : (runProg 6 (evenMask 217) (s38886,get4 s38886 0) p38886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h36 h38 h42 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s38886 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,Z7168,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2133 u106 106),(R (R Z5330 u36 36) u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2930 49),(R Z6488 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4048,Z7288,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2317,(R (R Z5753 u36 36) u38 38),Z2317,Z2317⟩,⟨(R (R Z3120 u92 92) u128 128),Z6712,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4236 u20 20) u84 84),(R Z7598 u104 104),(R u88 Z382 88)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5067 u20 20) u84 84),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u49 Z2514 49),Z5968,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,(R Z6894 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z618,Z4482,Z7814,Z618⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z5221 u20 20) u84 84),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2732 113),Z6164,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,Z7040,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R Z7195 u104 104),(R u65 Z28 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4776 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u42 Z2155 42),(R (R Z5385 u38 38) u86 86),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u42 Z2977 42),Z6599,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4100 u76 76),(R Z7342 u92 92),(R u65 Z233 65)⟩,⟨Z1256,(R (R (R Z4933 u20 20) u76 76) u84 84),Z1256,Z1256⟩,⟨Z2345,(R Z5779 u36 36),Z2345,Z2345⟩,⟨(R u127 Z3163 127),Z6746,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4280 u38 38) u86 86),(R Z7652 u92 92),(R u65 Z450 65)⟩,⟨(R u94 Z1479 94),Z5130,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2537 113),Z6032,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,Z6915,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z660 79),(R Z4580 u36 36),Z7833,(R u79 Z660 79)⟩,⟨Z1918,(R (R Z5243 u20 20) u84 84),Z1918,Z1918⟩,⟨(R Z2778 u38 38),Z6215,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3620,Z7067,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3883,Z7226,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1023,(R Z4817 u38 38),Z1023,Z1023⟩,⟨Z2230,Z5518,Z2230,Z2230⟩,⟨(R Z3017 u106 106),(R Z6636 u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z286,(R Z4152 u36 36),(R Z7425 u92 92),Z286⟩,⟨Z1291,(R Z4988 u76 76),Z1291,Z1291⟩,⟨Z2382,(R Z5807 u38 38),Z2382,Z2382⟩,⟨(R u94 Z3213 94),Z6788,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z502,Z4348,(R Z7673 u92 92),Z502⟩,⟨(R u94 Z1545 94),Z5170,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2574 113),Z6084,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3458,(R Z6959 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u94 Z707 94),Z4636,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1978,(R (R (R Z5272 u20 20) u36 36) u84 84),Z1978,Z1978⟩,⟨(R u63 Z2815 63),Z6275,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,Z7105,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R Z7272 u104 104),(R u65 Z117 65)⟩,⟨Z1075,(R Z4863 u36 36),Z1075,Z1075⟩,⟨(R u42 Z2255 42),Z5572,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3063 127),Z6669,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4196 u20 20) u84 84),(R Z7473 u104 104),(R u79 Z335 79)⟩,⟨Z1324,(R Z5033 u76 76),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5856,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6864 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4406,(R Z7776 u104 104),(R u79 Z551 79)⟩,⟨Z1797,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1797,Z1797⟩,⟨Z2658,(R Z6124 u92 92),Z2658,Z2658⟩,⟨Z3506,(R Z7017 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z738 15),Z4708,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2039,(R (R Z5291 u20 20) u84 84),Z2039,Z2039⟩,⟨Z2865,(R Z6404 u92 92),Z2865,Z2865⟩,⟨Z3735,(R Z7152 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3811,Z7172,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4751 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u42 (R u34 Z2141 34) 42),(R Z5337 u86 86),(R u42 (R u34 Z2141 34) 42),(R u42 (R u34 Z2141 34) 42)⟩,⟨(R u113 Z2946 113),Z6572,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4056 u20 20) u76 76) u84 84),Z7292,(R (R Z192 u76 76) u84 84)⟩,⟨Z1168,(R (R Z4912 u38 38) u76 76),Z1168,Z1168⟩,⟨Z2327,(R (R Z5758 u36 36) u38 38),Z2327,Z2327⟩,⟨(R u63 Z3125 63),(R Z6719 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z406,(R (R Z4242 u20 20) u84 84),(R Z7612 u104 104),Z406⟩,⟨(R Z1393 u95 95),(R (R Z5071 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2525 113),Z5996,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,Z6899,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z622 15),Z4504,(R Z7821 u104 104),(R u15 Z622 15)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R (R Z5226 u20 20) u38 38) u84 84),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2743 113),Z6175,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,Z7047,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7199 u116 116),(R u65 Z32 65)⟩,⟨Z937,(R (R Z4781 u20 20) u84 84),Z937,Z937⟩,⟨Z2191,(R Z5394 u86 86),Z2191,Z2191⟩,⟨Z2983,Z6608,Z2983,Z2983⟩⟩,⟨⟨Z244,(R Z4116 u76 76),(R Z7381 u104 104),Z244⟩,⟨Z1262,(R (R Z4938 u76 76) u86 86),Z1262,Z1262⟩,⟨Z2351,(R Z5784 u36 36),Z2351,Z2351⟩,⟨Z3177,(R Z6752 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z460,(R Z4294 u86 86),(R (R Z7657 u92 92) u116 116),Z460⟩,⟨(R u94 Z1483 94),(R Z5153 u36 36),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2541,Z6040,Z2541,Z2541⟩,⟨Z3399,(R Z6925 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z689,(R Z4592 u38 38),Z7839,Z689⟩,⟨Z1923,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1923,Z1923⟩,⟨Z2790,(R Z6223 u116 116),Z2790,Z2790⟩,⟨Z3639,Z7076,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3950,(R Z7232 u92 92),(R u65 Z66 65)⟩,⟨Z1032,Z4822,Z1032,Z1032⟩,⟨Z2237,(R Z5546 u36 36),Z2237,Z2237⟩,⟨(R u63 Z3024 63),(R Z6647 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z296 u86 86),Z4168,(R Z7430 u92 92),(R Z296 u86 86)⟩,⟨Z1298,(R (R Z5016 u36 36) u76 76),Z1298,Z1298⟩,⟨Z2389,(R Z5813 u38 38),Z2389,Z2389⟩,⟨(R u94 Z3223 94),Z6813,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4368,(R Z7677 u92 92),(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5187,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6092 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z6974 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u94 Z717 94),Z4646,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2001,(R (R (R Z5276 u20 20) u36 36) u84 84),Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z6292,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3690,(R (R Z7111 u92 92) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u36 36),(R Z7276 u104 104),(R u65 Z128 65)⟩,⟨Z1095,(R Z4872 u38 38),Z1095,Z1095⟩,⟨Z2274,Z5578,Z2274,Z2274⟩,⟨Z3080,Z6683,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4204 u20 20) u84 84),Z7484,(R u79 Z344 79)⟩,⟨Z1334,(R Z5047 u76 76),Z1334,Z1334⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5864,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z6872,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4424,(R Z7788 u116 116),(R Z562 u76 76)⟩,⟨Z1808,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1808,Z1808⟩,⟨(R (R Z2672 u20 20) u36 36),Z6140,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3527,(R Z7021 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z750 79),Z4718,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5302 u20 20) u84 84),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2880,Z6444,Z2880,Z2880⟩,⟨Z3758,(R Z7156 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7181 u104 104),(R u65 Z20 65)⟩,⟨Z864,Z4764,Z864,Z864⟩,⟨(R u42 (R u34 Z2145 34) 42),(R (R Z5374 u36 36) u86 86),(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,⟨(R u113 Z2955 113),Z6580,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4068 u76 76),(R Z7320 u92 92),(R u1 Z201 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2331,(R Z5764 u36 36),Z2331,Z2331⟩,⟨(R u63 Z3137 63),Z6729,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4250 u20 20) u84 84),Z7622,(R u1 Z426 1)⟩,⟨Z1410,Z5102,Z1410,Z1410⟩,⟨(R u113 Z2529 113),Z6011,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,Z6904,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4556 u36 36) u38 38),(R Z7825 u104 104),(R u79 Z645 79)⟩,⟨(R Z1897 u33 33),(R (R Z5231 u20 20) u84 84),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2753,Z6199,Z2753,Z2753⟩,⟨Z3579,Z7051,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7218,(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R (R Z4790 u38 38) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2214,(R Z5410 u86 86),Z2214,Z2214⟩,⟨Z3002,(R Z6619 u116 116),Z3002,Z3002⟩⟩,⟨⟨Z261,(R Z4126 u86 86),(R Z7389 u116 116),Z261⟩,⟨Z1274,(R (R Z4948 u76 76) u86 86),Z1274,Z1274⟩,⟨Z2358,(R Z5788 u36 36),Z2358,Z2358⟩,⟨(R Z3200 u30 30),Z6759,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z471,(R Z4304 u86 86),(R Z7662 u92 92),Z471⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5157 u38 38),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u49 Z2545 49),Z6067,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,(R Z6934 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R Z695 u30 30),(R Z4608 u38 38),(R Z7843 u116 116),(R Z695 u30 30)⟩,⟨Z1970,(R (R Z5253 u20 20) u84 84),Z1970,Z1970⟩,⟨Z2800,Z6244,Z2800,Z2800⟩,⟨Z3645,Z7081,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3980,(R Z7236 u92 92),Z88⟩,⟨Z1048,(R Z4839 u36 36),Z1048,Z1048⟩,⟨Z2242,(R Z5550 u36 36),Z2242,Z2242⟩,⟨(R u127 Z3045 127),Z6655,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4176,(R Z7454 u104 104),Z300⟩,⟨Z1308,(R (R Z5020 u36 36) u76 76),Z1308,Z1308⟩,⟨(R Z2396 u106 106),Z5824,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3234 63),(R Z6821 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4386 u38 38),(R Z7681 u92 92),(R u15 Z513 15)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5191,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u49 Z2610 49),Z6100,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R (R Z6979 u92 92) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),Z4680,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2019,(R (R (R Z5281 u20 20) u38 38) u84 84),Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R Z6324 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3710,(R (R Z7115 u92 92) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,Z4026,(R Z7280 u116 116),Z141⟩,⟨(R (R Z1102 u24 24) u30 30),Z4881,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5612 u36 36),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3087,(R Z6692 u116 116),Z3087,Z3087⟩⟩,⟨⟨Z360,(R (R (R Z4214 u20 20) u36 36) u84 84),(R Z7569 u92 92),Z360⟩,⟨Z1350,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1350,Z1350⟩,⟨Z2477,Z5869,Z2477,Z2477⟩,⟨(R u63 Z3267 63),Z6877,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z581,Z4448,Z7796,Z581⟩,⟨Z1814,(R (R (R Z5212 u20 20) u36 36) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2707 49),Z6148,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z7029,Z3536,Z3536⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4730,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u42 Z2084 42),(R (R Z5306 u20 20) u84 84),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z2884 u24 24),(R Z6460 u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3762,(R Z7160 u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,Z7187,(R u65 Z24 65)⟩,⟨Z889,(R (R Z4771 u20 20) u84 84),Z889,Z889⟩,⟨(R u42 (R u34 Z2150 34) 42),(R (R Z5380 u36 36) u86 86),(R u42 (R u34 Z2150 34) 42),(R u42 (R u34 Z2150 34) 42)⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4086 u38 38) u76 76),(R Z7337 u92 92),(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2341,(R Z5774 u36 36),Z2341,Z2341⟩,⟨(R u127 Z3152 127),(R Z6736 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4266 u86 86),(R Z7627 u116 116),(R u65 Z441 65)⟩,⟨(R Z1469 u30 30),Z5110,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2533 113),(R Z6019 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,Z6911,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),(R Z4570 u36 36),(R Z7829 u104 104),(R u79 Z656 79)⟩,⟨Z1906,(R (R (R Z5237 u20 20) u36 36) u84 84),Z1906,Z1906⟩,⟨Z2768,(R Z6207 u104 104),Z2768,Z2768⟩,⟨Z3594,(R Z7061 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z7222,(R u1 Z41 1)⟩,⟨(R Z965 u84 84),(R Z4803 u36 36),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2223,(R Z5417 u86 86),Z2223,Z2223⟩,⟨Z3013,Z6628,Z3013,Z3013⟩⟩,⟨⟨Z275,Z4136,Z7397,Z275⟩,⟨Z1286,(R Z4975 u76 76),Z1286,Z1286⟩,⟨(R u42 Z2367 42),(R Z5802 u38 38),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3208,(R Z6767 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z476,Z4324,(R (R Z7669 u92 92) u104 104),Z476⟩,⟨(R u94 Z1536 94),(R Z5164 u38 38),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6076 u104 104),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3452,Z6941,Z3452,Z3452⟩⟩,⟨⟨(R u94 Z703 94),Z4628,Z7851,(R u94 Z703 94)⟩,⟨(R Z1974 u104 104),(R (R Z5257 u20 20) u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2804 u86 86),Z6264,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3663,Z7101,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3986 u86 86),Z7263,(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),Z4848,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2248,(R Z5556 u38 38),Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R Z6663 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4189 u20 20) u84 84) u86 86),(R Z7469 u104 104),(R u15 Z320 15)⟩,⟨(R u94 Z1320 94),(R (R Z5026 u38 38) u76 76),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2401,Z5835,Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R Z6825 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4398,(R (R Z7686 u92 92) u116 116),(R u15 Z524 15)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R (R Z5195 u20 20) u84 84) u86 86),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2635 113),Z6111,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,Z7007,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z733 15),Z4694,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z2027 u104 104),(R (R Z5287 u20 20) u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),Z6335,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3719,Z7139,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4034,(R Z7284 u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),Z4900,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2295,(R (R Z5663 u36 36) u38 38),Z2295,Z2295⟩,⟨Z3096,(R Z6703 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4222 u20 20) u84 84),(R Z7574 u92 92),(R Z376 u24 24)⟩,⟨Z1381,(R (R Z5061 u20 20) u84 84),Z1381,Z1381⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z5882,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨Z588,Z4460,Z7803,Z588⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z5217 u20 20) u84 84),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2718 49),Z6156,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3543,(R Z7035 u116 116),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z763 15),(R Z4737 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2121,(R (R Z5310 u20 20) u84 84),Z2121,Z2121⟩,⟨Z2912,(R (R Z6468 u92 92) u104 104),Z2912,Z2912⟩,⟨Z3767,(R Z7164 u116 116),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,Z7169,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4747 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2134 u106 106),(R (R Z5331 u38 38) u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6491 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4050 u76 76),Z7289,(R Z189 u76 76)⟩,⟨(R u88 Z1161 88),(R (R Z4905 u76 76) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2318,(R (R Z5755 u36 36) u38 38),Z2318,Z2318⟩,⟨(R (R (R Z3122 u92 92) u116 116) u128 128),Z6713,(R (R (R Z3122 u92 92) u116 116) u128 128),(R (R (R Z3122 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4237 u20 20) u84 84),Z7601,(R u88 Z385 88)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5068 u20 20) u84 84),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u49 Z2515 49),Z5972,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z619 15),Z4484,Z7817,(R u15 Z619 15)⟩,⟨Z1871,(R (R Z5222 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z6167,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3563,(R Z7041 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,Z7196,(R u65 Z29 65)⟩,⟨(R Z914 u84 84),(R (R Z4778 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u42 (R u34 Z2156 34) 42),(R (R Z5386 u38 38) u86 86),(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,⟨Z2978,Z6600,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),(R Z4104 u76 76),(R Z7363 u104 104),(R u65 Z237 65)⟩,⟨Z1259,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1259,Z1259⟩,⟨Z2347,(R Z5781 u36 36),Z2347,Z2347⟩,⟨(R u127 Z3164 127),Z6747,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4282 u86 86),(R (R Z7653 u92 92) u104 104),(R u65 Z452 65)⟩,⟨(R u94 Z1480 94),(R (R Z5148 u36 36) u38 38),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2538 113),Z6035,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3394,Z6916,Z3394,Z3394⟩⟩,⟨⟨Z669,(R Z4584 u36 36),(R Z7834 u116 116),Z669⟩,⟨Z1919,(R (R Z5244 u20 20) u84 84),Z1919,Z1919⟩,⟨Z2781,Z6216,Z2781,Z2781⟩,⟨Z3632,Z7069,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R Z7229 u92 92),(R u65 Z62 65)⟩,⟨Z1025,Z4818,Z1025,Z1025⟩,⟨Z2231,Z5528,Z2231,Z2231⟩,⟨Z3018,(R Z6639 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z288,(R Z4156 u38 38),(R Z7426 u92 92),Z288⟩,⟨Z1292,(R (R (R Z5012 u36 36) u38 38) u76 76),Z1292,Z1292⟩,⟨Z2383,(R Z5810 u38 38),Z2383,Z2383⟩,⟨Z3220,Z6791,Z3220,Z3220⟩⟩,⟨⟨(R Z506 u76 76),Z4352,(R Z7674 u92 92),(R Z506 u76 76)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5183,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2576 113),Z6087,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3460,(R Z6964 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u94 Z714 94),Z4637,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1980,(R (R (R Z5273 u20 20) u36 36) u84 84),Z1980,Z1980⟩,⟨(R u63 Z2821 63),Z6276,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3684,Z7106,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R Z7273 u104 104),(R u65 Z118 65)⟩,⟨Z1082,(R Z4866 u36 36),Z1082,Z1082⟩,⟨(R u42 Z2258 42),Z5573,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3068,Z6672,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4198 u20 20) u84 84),Z7478,(R u79 Z340 79)⟩,⟨(R u94 Z1331 94),(R Z5042 u76 76),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5858,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6865 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4408,(R Z7780 u104 104),(R u79 Z555 79)⟩,⟨Z1798,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1798,Z1798⟩,⟨(R Z2668 u36 36),Z6135,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3517,(R Z7018 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z741 15),Z4712,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2040,(R (R Z5299 u20 20) u84 84),Z2040,Z2040⟩,⟨Z2870,Z6416,Z2870,Z2870⟩,⟨Z3739,(R Z7153 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,Z7173,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4754,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2142 42),(R Z5339 u86 86),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2947 113),(R Z6575 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4058 u76 76) u86 86),(R Z7295 u92 92),(R (R Z193 u76 76) u84 84)⟩,⟨Z1171,(R Z4917 u76 76),Z1171,Z1171⟩,⟨Z2328,(R (R Z5759 u36 36) u38 38),Z2328,Z2328⟩,⟨(R u63 Z3126 63),(R Z6724 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4244 u20 20) u84 84),(R Z7617 u104 104),(R u1 Z411 1)⟩,⟨Z1397,(R (R Z5072 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u113 Z2526 113),Z5999,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,Z6900,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z630 15),Z4510,(R Z7822 u104 104),(R u15 Z630 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z5227 u20 20) u84 84),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2744 113),Z6176,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,Z7048,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,Z7200,(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R (R Z4782 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2197,(R Z5404 u86 86),Z2197,Z2197⟩,⟨(R u42 Z2984 42),Z6611,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z247,(R Z4120 u76 76),(R Z7382 u104 104),Z247⟩,⟨Z1264,(R (R (R Z4942 u36 36) u76 76) u86 86),Z1264,Z1264⟩,⟨Z2352,(R Z5785 u36 36),Z2352,Z2352⟩,⟨Z3194,Z6755,Z3194,Z3194⟩⟩,⟨⟨Z462,(R Z4296 u86 86),(R Z7658 u92 92),Z462⟩,⟨Z1491,(R Z5154 u36 36),Z1491,Z1491⟩,⟨(R u49 Z2542 49),Z6043,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z6927,Z3420,Z3420⟩⟩,⟨⟨(R Z692 u30 30),(R Z4600 u38 38),(R Z7840 u116 116),(R Z692 u30 30)⟩,⟨Z1958,(R (R (R Z5249 u20 20) u38 38) u84 84),Z1958,Z1958⟩,⟨Z2791,Z6228,Z2791,Z2791⟩,⟨Z3641,Z7077,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3954,(R Z7233 u92 92),(R u65 Z67 65)⟩,⟨Z1037,Z4823,Z1037,Z1037⟩,⟨Z2238,(R Z5547 u36 36),Z2238,Z2238⟩,⟨(R u63 Z3025 63),(R Z6649 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z297 u86 86),Z4170,(R (R Z7431 u92 92) u116 116),(R Z297 u86 86)⟩,⟨Z1302,(R (R Z5017 u36 36) u76 76),Z1302,Z1302⟩,⟨Z2390,(R Z5814 u38 38),Z2390,Z2390⟩,⟨(R Z3224 u128 128),Z6814,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R Z510 u106 106),Z4372,(R Z7678 u92 92),(R Z510 u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5188,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6095,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R (R Z6975 u92 92) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z719 u80 80),Z4648,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2002,(R (R (R Z5277 u20 20) u38 38) u84 84),Z2002,Z2002⟩,⟨(R u127 Z2837 127),(R Z6304 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3691,(R Z7112 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4016 u38 38),(R Z7277 u104 104),(R u65 Z129 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4873 u38 38),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2276,Z5580,Z2276,Z2276⟩,⟨Z3082,Z6684,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4206 u20 20) u84 84),Z7485,(R u79 Z346 79)⟩,⟨(R Z1338 u92 92),(R Z5051 u76 76),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2454,Z5865,Z2454,Z2454⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z6873,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z573,(R Z4432 u36 36),Z7790,Z573⟩,⟨Z1809,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1809,Z1809⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6143 u104 104),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3528,Z7026,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z751 79),Z4720,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5303 u20 20) u84 84),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2881 u24 24),Z6445,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3759,(R Z7157 u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,Z7182,(R u65 Z21 65)⟩,⟨(R Z886 u20 20),Z4765,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u42 Z2146 42),(R (R Z5376 u36 36) u86 86),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u113 Z2956 113),Z6583,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4072 u76 76),Z7331,(R u1 Z212 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2338,(R Z5765 u36 36),Z2338,Z2338⟩,⟨(R u63 Z3139 63),Z6730,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4252 u20 20) u84 84),Z7623,(R u65 Z434 65)⟩,⟨(R Z1418 u20 20),(R Z5105 u36 36),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2530 113),Z6012,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z6905 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z646 79),(R Z4558 u36 36),(R Z7826 u104 104),(R u79 Z646 79)⟩,⟨Z1899,(R (R Z5232 u20 20) u84 84),Z1899,Z1899⟩,⟨Z2757,Z6200,Z2757,Z2757⟩,⟨Z3585,Z7052,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,Z7219,(R u1 Z38 1)⟩,⟨Z960,(R Z4791 u86 86),Z960,Z960⟩,⟨Z2217,(R Z5412 u86 86),Z2217,Z2217⟩,⟨Z3004,Z6623,Z3004,Z3004⟩⟩,⟨⟨(R Z269 u38 38),(R Z4128 u86 86),Z7390,(R Z269 u38 38)⟩,⟨Z1282,(R (R Z4950 u76 76) u86 86),Z1282,Z1282⟩,⟨(R u42 Z2360 42),(R Z5792 u38 38),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3201 u30 30),(R Z6761 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4310 u86 86),(R (R Z7664 u92 92) u116 116),(R u42 Z472 42)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5159 u38 38),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2546 49),Z6068,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z6937,Z3437,Z3437⟩⟩,⟨⟨(R Z696 u30 30),(R Z4612 u38 38),Z7845,(R Z696 u30 30)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5254 u20 20) u84 84),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R Z2801 u86 86),(R Z6248 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3649,(R Z7095 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3981 u20 20) u84 84),(R Z7237 u92 92),(R u1 Z89 1)⟩,⟨Z1049,(R Z4840 u38 38),Z1049,Z1049⟩,⟨(R u42 Z2243 42),(R Z5553 u38 38),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3049 127),Z6656,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4180,Z7459,(R u15 Z305 15)⟩,⟨(R Z1311 u30 30),(R (R Z5021 u38 38) u76 76),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2397 u106 106),Z5828,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3235 63),(R (R Z6822 u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4388 u38 38),(R Z7683 u92 92),(R u15 Z517 15)⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6103,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z6980 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z730 15),Z4684,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2022,(R (R (R Z5282 u20 20) u38 38) u84 84),Z2022,Z2022⟩,⟨(R u127 Z2847 127),Z6327,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3715,(R Z7116 u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z146,Z4028,Z7281,Z146⟩,⟨Z1129,Z4882,Z1129,Z1129⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5621 u38 38),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3091,Z6695,Z3091,Z3091⟩⟩,⟨⟨Z366,(R (R (R Z4216 u20 20) u36 36) u84 84),(R Z7570 u92 92),Z366⟩,⟨Z1356,(R (R Z5058 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2478,Z5870,Z2478,Z2478⟩,⟨(R u63 Z3269 63),Z6880,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z582,Z4452,(R Z7797 u104 104),Z582⟩,⟨Z1815,(R (R (R Z5213 u20 20) u38 38) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2712 49),Z6151,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3538,Z7032,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z759 15),Z4732,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u42 Z2086 42),(R (R Z5307 u20 20) u84 84),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R Z2885 u24 24),(R Z6464 u92 92),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3763,Z7161,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,Z7189,(R u65 Z25 65)⟩,⟨Z910,(R (R Z4772 u20 20) u84 84),Z910,Z910⟩,⟨(R u42 (R u34 Z2151 34) 42),(R (R Z5381 u36 36) u86 86),(R u42 (R u34 Z2151 34) 42),(R u42 (R u34 Z2151 34) 42)⟩,⟨Z2966,(R Z6591 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4088 u38 38) u76 76),(R Z7338 u92 92),(R u65 Z226 65)⟩,⟨Z1235,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1235,Z1235⟩,⟨Z2342,(R Z5775 u36 36),Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R Z6741 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4274 u36 36) u86 86),Z7629,(R u65 Z446 65)⟩,⟨(R Z1470 u30 30),Z5111,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2534 113),Z6024,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z6912,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z657 79),(R Z4572 u36 36),(R (R Z7830 u104 104) u116 116),(R u79 Z657 79)⟩,⟨Z1911,(R (R (R Z5238 u20 20) u38 38) u84 84),Z1911,Z1911⟩,⟨Z2771,(R Z6208 u104 104),Z2771,Z2771⟩,⟨Z3595,Z7062,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3880,Z7223,(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z966 u84 84),Z4813,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2224,(R Z5469 u36 36),Z2224,Z2224⟩,⟨(R Z3014 u106 106),(R Z6631 u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z277,Z4140,(R Z7411 u92 92),Z277⟩,⟨Z1287,(R Z4976 u76 76),Z1287,Z1287⟩,⟨Z2376,(R Z5803 u38 38),Z2376,Z2376⟩,⟨Z3209,Z6774,Z3209,Z3209⟩⟩,⟨⟨(R u42 Z478 42),(R Z4332 u36 36),(R (R (R Z7670 u92 92) u104 104) u116 116),(R u42 Z478 42)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z5167,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u49 Z2550 49),Z6079,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,Z6942,Z3454,Z3454⟩⟩,⟨⟨Z704,Z4630,(R Z7852 u116 116),Z704⟩,⟨(R Z1975 u98 98),(R (R (R (R Z5268 u20 20) u36 36) u38 38) u84 84),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2805 u86 86),(R Z6268 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3665,Z7102,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,Z7264,(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),(R (R Z4859 u36 36) u38 38),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2249,(R Z5558 u38 38),Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R Z6664 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z7470 u104 104),(R u79 Z328 79)⟩,⟨(R u94 Z1321 94),(R (R Z5027 u38 38) u76 76),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5836,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z6826 u92 92) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4400,(R Z7687 u92 92),(R u15 Z525 15)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R (R Z5196 u20 20) u84 84) u86 86),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2636 113),Z6112,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,Z7008,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z734 15),Z4696,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2028 u104 104),(R (R Z5288 u20 20) u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,Z6336,Z2855,Z2855⟩,⟨Z3722,Z7144,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4036,Z7285,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),Z4901,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2300,(R Z5668 u36 36),Z2300,Z2300⟩,⟨Z3100,(R Z6707 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4224 u20 20) u84 84),(R (R Z7575 u92 92) u116 116),(R Z377 u24 24)⟩,⟨Z1382,(R (R (R Z5063 u20 20) u36 36) u84 84),Z1382,Z1382⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z5955,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3318,Z6886,Z3318,Z3318⟩⟩,⟨⟨Z589,Z4468,Z7804,Z589⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5218 u20 20) u84 84),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u49 Z2719 49),(R Z6159 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,Z7036,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z765 15),(R Z4738 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2122,(R (R Z5311 u20 20) u84 84),Z2122,Z2122⟩,⟨(R u49 Z2920 49),(R Z6472 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3773,Z7165,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,(R Z7170 u116 116),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4748 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2135,(R Z5335 u86 86),Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z6492 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4052 u76 76),(R Z7290 u116 116),(R Z190 u84 84)⟩,⟨(R u88 Z1162 88),(R Z4907 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2319,(R (R Z5756 u36 36) u38 38),Z2319,Z2319⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6714,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4238 u20 20) u84 84),Z7604,(R u88 Z391 88)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5069 u20 20) u84 84),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u49 Z2518 49),Z5980,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z6896,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z620 15),Z4498,(R Z7818 u104 104),(R u15 Z620 15)⟩,⟨Z1885,(R (R Z5223 u20 20) u84 84),Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6168,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,Z7044,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,Z7197,(R u65 Z30 65)⟩,⟨(R Z915 u86 86),(R (R Z4779 u20 20) u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u42 Z2159 42),(R (R Z5387 u38 38) u86 86),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u42 Z2979 42),(R Z6603 u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4106 u76 76),Z7365,(R u65 Z238 65)⟩,⟨Z1260,(R (R (R Z4935 u20 20) u76 76) u84 84),Z1260,Z1260⟩,⟨Z2348,(R Z5782 u36 36),Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6749,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R Z4284 u86 86),(R Z7654 u92 92),Z455⟩,⟨(R u94 Z1481 94),(R Z5149 u36 36),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2539 113),Z6036,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3395,Z6917,Z3395,Z3395⟩⟩,⟨⟨Z671,(R Z4586 u36 36),Z7836,Z671⟩,⟨Z1920,(R (R Z5245 u20 20) u84 84),Z1920,Z1920⟩,⟨Z2782,Z6219,Z2782,Z2782⟩,⟨Z3633,(R Z7070 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R Z7230 u92 92),(R u65 Z63 65)⟩,⟨Z1026,Z4820,Z1026,Z1026⟩,⟨Z2235,(R (R Z5542 u36 36) u38 38),Z2235,Z2235⟩,⟨(R u63 Z3019 63),(R Z6640 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z291,Z4158,(R (R Z7427 u92 92) u104 104),Z291⟩,⟨Z1296,(R (R Z5013 u36 36) u76 76),Z1296,Z1296⟩,⟨Z2384,(R Z5811 u38 38),Z2384,Z2384⟩,⟨(R u94 Z3221 94),(R Z6811 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4356,(R (R Z7675 u92 92) u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5184,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6088,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3462,Z6970,Z3462,Z3462⟩⟩,⟨⟨Z715,Z4640,Z715,Z715⟩,⟨Z1983,(R (R (R Z5274 u20 20) u36 36) u84 84),Z1983,Z1983⟩,⟨(R u63 Z2824 63),Z6280,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3686,(R Z7109 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R Z7274 u104 104),(R u65 Z126 65)⟩,⟨Z1083,(R Z4867 u36 36),Z1083,Z1083⟩,⟨Z2261,Z5574,Z2261,Z2261⟩,⟨Z3071,Z6675,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4200 u20 20) u84 84),Z7479,(R u79 Z341 79)⟩,⟨(R u94 Z1332 94),(R Z5043 u76 76),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5859,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6867 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4418,(R Z7781 u104 104),(R u79 Z556 79)⟩,⟨Z1799,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1799,Z1799⟩,⟨(R (R Z2670 u20 20) u36 36),Z6136,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3519,(R (R Z7019 u104 104) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z747 79),Z4714,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2050,(R (R Z5300 u20 20) u84 84),Z2050,Z2050⟩,⟨Z2871,(R Z6423 u104 104),Z2871,Z2871⟩,⟨Z3741,(R Z7154 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3816,Z7175,(R (R u1 Z18 1) u33 33)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4760,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2143 42),(R (R Z5353 u36 36) u86 86),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2952 113),(R Z6576 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,(R (R Z4060 u76 76) u86 86),(R Z7300 u104 104),Z194⟩,⟨Z1174,(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),Z1174,Z1174⟩,⟨Z2329,(R (R Z5760 u36 36) u38 38),Z2329,Z2329⟩,⟨(R u63 Z3127 63),Z6726,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4246 u20 20) u84 84),Z7619,(R u1 Z414 1)⟩,⟨Z1398,(R Z5074 u86 86),Z1398,Z1398⟩,⟨(R u113 Z2527 113),Z6007,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,Z6901,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),Z4512,(R Z7823 u104 104),(R u15 Z634 15)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z5229 u20 20) u84 84),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2745 113),Z6184,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3577,Z7049,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z7201,Z35⟩,⟨(R Z939 u20 20),(R (R Z4783 u20 20) u84 84),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2203,(R Z5406 u86 86),Z2203,Z2203⟩,⟨Z2992,Z6615,Z2992,Z2992⟩⟩,⟨⟨Z249,(R (R Z4122 u20 20) u84 84),Z7387,Z249⟩,⟨Z1265,(R (R (R Z4943 u38 38) u76 76) u86 86),Z1265,Z1265⟩,⟨(R u42 Z2354 42),(R Z5786 u36 36),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3198,(R Z6757 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z465,(R Z4298 u86 86),(R Z7659 u92 92),Z465⟩,⟨Z1492,(R Z5155 u36 36),Z1492,Z1492⟩,⟨(R u49 Z2543 49),Z6044,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,Z6930,Z3432,Z3432⟩⟩,⟨⟨Z693,(R Z4604 u38 38),(R Z7841 u116 116),Z693⟩,⟨Z1959,(R (R Z5250 u20 20) u84 84),Z1959,Z1959⟩,⟨Z2793,Z6231,Z2793,Z2793⟩,⟨Z3642,Z7078,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3976 u76 76),(R Z7234 u92 92),(R u65 Z69 65)⟩,⟨Z1044,Z4825,Z1044,Z1044⟩,⟨Z2240,(R Z5548 u36 36),Z2240,Z2240⟩,⟨(R u63 Z3036 63),(R Z6651 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z298 u86 86),Z4172,(R Z7432 u92 92),(R Z298 u86 86)⟩,⟨Z1303,(R (R Z5018 u36 36) u76 76),Z1303,Z1303⟩,⟨Z2394,(R Z5816 u38 38),Z2394,Z2394⟩,⟨(R u63 Z3232 63),Z6817,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4374,(R (R Z7679 u92 92) u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5189,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2608 49),Z6096,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3467,(R Z6977 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z726 15),Z4676,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2015,(R (R (R Z5279 u20 20) u38 38) u84 84),Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z6315,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3696,(R Z7113 u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4018,Z7278,(R u65 Z130 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4874 u38 38),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2285,Z5581,Z2285,Z2285⟩,⟨Z3085,Z6688,Z3085,Z3085⟩⟩,⟨⟨Z349,(R (R Z4208 u20 20) u84 84),(R Z7486 u116 116),Z349⟩,⟨Z1341,(R Z5052 u76 76),Z1341,Z1341⟩,⟨Z2475,Z5866,Z2475,Z2475⟩,⟨(R u63 Z3265 63),(R Z6875 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z579,(R Z4436 u38 38),Z7793,Z579⟩,⟨Z1812,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1812,Z1812⟩,⟨Z2700,(R Z6144 u104 104),Z2700,Z2700⟩,⟨Z3531,Z7027,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z753 79),Z4724,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5304 u20 20) u84 84),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2882 u24 24),Z6447,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3760,Z7158,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,Z7183,(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R (R (R Z4768 u20 20) u84 84) u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u42 (R u34 Z2147 34) 42),(R (R Z5377 u36 36) u86 86),(R u42 (R u34 Z2147 34) 42),(R u42 (R u34 Z2147 34) 42)⟩,⟨(R u113 Z2958 113),Z6584,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4076 u76 76),(R Z7334 u92 92),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2339,(R Z5766 u36 36),Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z6731,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4258 u86 86),(R Z7624 u116 116),(R u65 Z437 65)⟩,⟨Z1447,Z5107,Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6015,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,Z6908,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z647 79),(R Z4560 u36 36),(R (R Z7827 u104 104) u116 116),(R u79 Z647 79)⟩,⟨Z1900,(R (R Z5233 u20 20) u84 84),Z1900,Z1900⟩,⟨Z2762,Z6203,Z2762,Z2762⟩,⟨Z3589,Z7055,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3877,(R Z7220 u104 104),(R u34 (R u1 Z39 1) 34)⟩,⟨Z961,(R Z4795 u86 86),Z961,Z961⟩,⟨Z2218,(R Z5413 u86 86),Z2218,Z2218⟩,⟨Z3006,Z6624,Z3006,Z3006⟩⟩,⟨⟨(R Z270 u38 38),Z4132,Z7391,(R Z270 u38 38)⟩,⟨Z1283,(R (R Z4970 u38 38) u76 76),Z1283,Z1283⟩,⟨(R u42 Z2361 42),(R Z5793 u38 38),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3202 u30 30),Z6762,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z473,(R Z4312 u86 86),(R Z7665 u92 92),Z473⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5161 u38 38),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6071,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3445,(R Z6939 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z697 u30 30),(R Z4614 u38 38),(R Z7847 u116 116),(R Z697 u30 30)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5255 u20 20) u84 84),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2802 u86 86),Z6259,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3651,Z7098,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3982 u20 20) u84 84),(R Z7258 u104 104),(R u1 Z90 1)⟩,⟨Z1063,Z4841,Z1063,Z1063⟩,⟨(R u42 Z2245 42),(R Z5554 u38 38),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3050 127),Z6659,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4186,Z7467,(R u15 Z308 15)⟩,⟨(R Z1313 u30 30),(R (R Z5023 u38 38) u76 76),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2399 u106 106),Z5833,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3237 63),(R Z6823 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4390,(R Z7684 u92 92),(R u15 Z518 15)⟩,⟨Z1782,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2633 113),Z6104,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z6981 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z731 15),Z4688,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2024 u104 104),(R (R (R Z5283 u20 20) u38 38) u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),Z6328,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3716,(R Z7117 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4030,Z7282,(R (R Z164 u20 20) u36 36)⟩,⟨Z1142,Z4894,Z1142,Z1142⟩,⟨(R Z2293 u76 76),Z5643,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3092,Z6696,Z3092,Z3092⟩⟩,⟨⟨Z371,(R (R (R Z4218 u20 20) u38 38) u84 84),(R (R Z7571 u92 92) u104 104),Z371⟩,⟨Z1364,(R (R Z5059 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2479,Z5871,Z2479,Z2479⟩,⟨(R u63 Z3270 63),(R Z6881 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z585,Z4454,(R (R Z7800 u104 104) u116 116),Z585⟩,⟨Z1817,(R (R Z5214 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u49 Z2713 49),Z6152,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3540,Z7033,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z760 15),(R Z4733 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2089 42),(R (R Z5308 u20 20) u84 84),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u88 Z2889 88),(R (R Z6465 u92 92) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3764,Z7162,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R Z7190 u92 92),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z4774 u20 20) u36 36) u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u42 (R u34 Z2153 34) 42),(R (R Z5382 u38 38) u86 86),(R u42 (R u34 Z2153 34) 42),(R u42 (R u34 Z2153 34) 42)⟩,⟨(R u42 Z2968 42),Z6595,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4092 u76 76),(R (R Z7340 u92 92) u116 116),(R u65 Z227 65)⟩,⟨Z1236,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1236,Z1236⟩,⟨Z2343,(R Z5776 u36 36),Z2343,Z2343⟩,⟨(R u127 Z3154 127),Z6742,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4276 u36 36) u86 86),(R Z7631 u116 116),(R u65 Z447 65)⟩,⟨(R Z1471 u30 30),Z5112,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2535 113),Z6027,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z6913,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z658 79),(R Z4574 u36 36),(R (R Z7831 u104 104) u116 116),(R u79 Z658 79)⟩,⟨Z1912,(R (R Z5239 u20 20) u84 84),Z1912,Z1912⟩,⟨(R Z2774 u38 38),Z6211,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3596,Z7064,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7224 u116 116),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z4814,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2225,(R Z5472 u36 36),Z2225,Z2225⟩,⟨(R Z3015 u106 106),(R Z6632 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z282,Z4142,(R Z7416 u104 104),Z282⟩,⟨Z1288,(R Z4978 u76 76),Z1288,Z1288⟩,⟨Z2377,(R Z5805 u38 38),Z2377,Z2377⟩,⟨(R u94 Z3210 94),(R Z6781 u92 92),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z480,(R Z4336 u38 38),(R (R Z7671 u92 92) u104 104),Z480⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5168,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6080,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3455,(R Z6943 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u94 Z705 94),Z4632,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R (R Z5269 u20 20) u36 36) u84 84),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2806,Z6271,Z2806,Z2806⟩,⟨Z3668,Z7103,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,(R Z7265 u104 104),(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),(R Z4860 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2252,Z5562,Z2252,Z2252⟩,⟨(R u127 Z3061 127),Z6667,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4192 u20 20) u84 84) u86 86),(R (R Z7471 u104 104) u116 116),(R u79 Z331 79)⟩,⟨Z1322,(R (R Z5028 u38 38) u76 76),Z1322,Z1322⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5853,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6827 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4402,Z7770,(R u15 Z531 15)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R Z2645 u116 116),Z6120,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3500,Z7010,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z735 15),Z4700,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2029,(R (R Z5289 u20 20) u84 84),Z2029,Z2029⟩,⟨Z2859,Z6344,Z2859,Z2859⟩,⟨Z3724,Z7146,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z174,Z4040,Z7286,Z174⟩,⟨(R u88 Z1156 88),Z4902,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2312,Z5705,Z2312,Z2312⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6708 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4230 u20 20) u84 84),(R Z7576 u92 92),(R Z378 u24 24)⟩,⟨Z1383,(R (R (R Z5064 u20 20) u38 38) u84 84),Z1383,Z1383⟩,⟨(R u49 Z2509 49),Z5960,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,Z6888,Z3320,Z3320⟩⟩,⟨⟨Z590,(R Z4476 u36 36),Z7807,Z590⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z5219 u20 20) u84 84),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2727 113),(R Z6160 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3559,Z7037,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4741 u36 36) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2130 u106 106),(R (R Z5312 u20 20) u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6476 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3774,Z7166,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R Z7171 u116 116),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4749 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 (R u34 Z2138 34) 42),(R Z5336 u86 86),(R u42 (R u34 Z2138 34) 42),(R u42 (R u34 Z2138 34) 42)⟩,⟨(R u113 Z2943 113),Z6571,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7291 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1167,(R (R Z4911 u36 36) u76 76),Z1167,Z1167⟩,⟨Z2326,(R (R Z5757 u36 36) u38 38),Z2326,Z2326⟩,⟨Z3124,Z6716,Z3124,Z3124⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4240 u20 20) u84 84),Z7611,(R (R Z401 u80 80) u104 104)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z5070 u20 20) u84 84),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5984 u92 92),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3325,Z6897,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),Z4500,(R Z7819 u104 104),(R u15 Z621 15)⟩,⟨Z1886,(R (R (R Z5225 u20 20) u36 36) u84 84),Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6172,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3570,(R Z7046 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,Z7198,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4780 u20 20) u84 84),Z917,Z917⟩,⟨Z2189,(R Z5393 u86 86),Z2189,Z2189⟩,⟨(R u42 Z2981 42),Z6607,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4108 u76 76),(R (R Z7380 u104 104) u116 116),(R u65 Z239 65)⟩,⟨Z1261,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1261,Z1261⟩,⟨(R u42 Z2349 42),(R Z5783 u36 36),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3175,Z6751,Z3175,Z3175⟩⟩,⟨⟨Z459,(R Z4292 u86 86),(R Z7655 u92 92),Z459⟩,⟨(R u94 Z1482 94),(R Z5152 u36 36),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2540 113),Z6039,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z6920 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z680,(R Z4590 u38 38),(R Z7837 u116 116),Z680⟩,⟨Z1922,(R (R Z5246 u20 20) u84 84),Z1922,Z1922⟩,⟨Z2787,Z6220,Z2787,Z2787⟩,⟨Z3635,(R Z7075 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R (R Z7231 u92 92) u104 104),(R u65 Z64 65)⟩,⟨Z1027,Z4821,Z1027,Z1027⟩,⟨Z2236,(R Z5543 u36 36),Z2236,Z2236⟩,⟨(R u63 Z3023 63),(R (R Z6643 u104 104) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4160,(R Z7429 u92 92),(R Z294 u86 86)⟩,⟨Z1297,(R (R Z5015 u36 36) u76 76),Z1297,Z1297⟩,⟨Z2388,(R Z5812 u38 38),Z2388,Z2388⟩,⟨(R u94 Z3222 94),Z6812,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4360,(R Z7676 u92 92),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5186,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z6091 u116 116),Z2594,Z2594⟩,⟨Z3463,(R Z6973 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u94 Z716 94),Z4642,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1989,(R (R (R Z5275 u20 20) u36 36) u84 84),Z1989,Z1989⟩,⟨(R u63 Z2826 63),Z6288,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3689,(R Z7110 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R (R Z7275 u104 104) u116 116),(R u65 Z127 65)⟩,⟨Z1086,(R Z4868 u38 38),Z1086,Z1086⟩,⟨Z2273,Z5577,Z2273,Z2273⟩,⟨Z3073,(R Z6679 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4202 u20 20) u84 84),Z7481,(R u79 Z343 79)⟩,⟨(R u94 Z1333 94),(R Z5045 u76 76),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5860,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6868 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4420,Z7786,(R u79 Z557 79)⟩,⟨Z1800,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1800,Z1800⟩,⟨(R (R Z2671 u20 20) u36 36),Z6139,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3524,(R Z7020 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z748 79),Z4716,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5301 u20 20) u84 84),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2876,Z6436,Z2876,Z2876⟩,⟨Z3756,(R (R Z7155 u104 104) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R Z7176 u92 92),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4763,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 (R u34 Z2144 34) 42),(R (R (R Z5373 u36 36) u38 38) u86 86),(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,⟨(R u113 Z2953 113),Z6579,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4064 u76 76),Z7305,(R u1 Z200 1)⟩,⟨(R Z1181 u95 95),(R (R (R Z4922 u20 20) u76 76) u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2330,(R Z5763 u36 36),Z2330,Z2330⟩,⟨(R u63 Z3128 63),Z6727,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4248 u20 20) u84 84),(R Z7620 u116 116),(R u1 Z415 1)⟩,⟨Z1404,(R Z5092 u36 36),Z1404,Z1404⟩,⟨(R u113 Z2528 113),Z6008,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,Z6902,Z3351,Z3351⟩⟩,⟨⟨Z643,(R (R Z4554 u36 36) u38 38),(R (R Z7824 u104 104) u116 116),Z643⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z5230 u20 20) u84 84),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2750,(R Z6188 u92 92),Z2750,Z2750⟩,⟨Z3578,(R Z7050 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R Z7215 u92 92),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R Z4785 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2212,(R Z5408 u86 86),Z2212,Z2212⟩,⟨Z2995,Z6616,Z2995,Z2995⟩⟩,⟨⟨Z258,(R (R Z4124 u20 20) u84 84),Z7388,Z258⟩,⟨Z1273,(R (R Z4946 u76 76) u86 86),Z1273,Z1273⟩,⟨(R u42 Z2355 42),(R Z5787 u36 36),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R Z3199 u30 30),Z6758,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z470,(R Z4300 u86 86),(R (R Z7660 u92 92) u104 104),Z470⟩,⟨(R Z1499 u95 95),(R Z5156 u36 36),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6056 u92 92),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3433,Z6931,Z3433,Z3433⟩⟩,⟨⟨(R Z694 u30 30),(R Z4606 u38 38),Z7842,(R Z694 u30 30)⟩,⟨Z1960,(R (R Z5252 u20 20) u84 84),Z1960,Z1960⟩,⟨Z2796,Z6232,Z2796,Z2796⟩,⟨Z3644,Z7080,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3978,(R (R Z7235 u92 92) u116 116),(R Z87 u98 98)⟩,⟨Z1046,Z4836,Z1046,Z1046⟩,⟨Z2241,(R Z5549 u36 36),Z2241,Z2241⟩,⟨(R u63 Z3037 63),(R Z6652 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4174,(R Z7433 u92 92),(R Z299 u86 86)⟩,⟨Z1304,(R (R Z5019 u36 36) u76 76),Z1304,Z1304⟩,⟨(R Z2395 u106 106),Z5823,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3233 63),(R Z6820 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,(R Z4382 u36 36),(R Z7680 u92 92),Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5190,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),Z6099,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3488,(R Z6978 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z727 15),Z4678,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2016,(R (R (R Z5280 u20 20) u38 38) u84 84),Z2016,Z2016⟩,⟨(R u127 Z2841 127),Z6316,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3704,(R Z7114 u92 92),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z139,Z4020,Z7279,Z139⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4875 u38 38),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5611 u36 36),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3086,(R Z6691 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z353,(R (R (R Z4213 u20 20) u36 36) u84 84),Z7488,Z353⟩,⟨Z1343,(R Z5054 u76 76),Z1343,Z1343⟩,⟨Z2476,Z5868,Z2476,Z2476⟩,⟨(R u63 Z3266 63),Z6876,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z580,Z4440,(R Z7795 u116 116),Z580⟩,⟨Z1813,(R (R Z5208 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z6147,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3533,(R Z7028 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z755 79),Z4728,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2083,(R (R Z5305 u20 20) u84 84),Z2083,Z2083⟩,⟨(R Z2883 u24 24),Z6448,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3761,Z7159,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,Z7186,(R u65 Z23 65)⟩,⟨(R Z888 u20 20),(R (R Z4770 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u42 Z2149 42),(R (R Z5379 u36 36) u86 86),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2961,Z6587,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4084 u36 36) u76 76),(R (R Z7336 u92 92) u104 104),(R u65 Z221 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2340,(R Z5767 u36 36),Z2340,Z2340⟩,⟨(R u127 Z3151 127),Z6733,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4260 u86 86),Z7626,(R u65 Z440 65)⟩,⟨(R Z1468 u30 30),Z5109,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2532 113),Z6016,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R Z6910 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),(R Z4568 u36 36),(R Z7828 u104 104),(R u79 Z648 79)⟩,⟨Z1901,(R (R Z5234 u20 20) u84 84),Z1901,Z1901⟩,⟨Z2766,Z6204,Z2766,Z2766⟩,⟨Z3591,(R Z7056 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,Z7221,(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z4796 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2219,(R Z5414 u86 86),Z2219,Z2219⟩,⟨(R Z3012 u106 106),Z6625,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z272 u38 38),Z4134,(R Z7396 u116 116),(R Z272 u38 38)⟩,⟨Z1285,(R Z4974 u76 76),Z1285,Z1285⟩,⟨Z2364,(R Z5795 u38 38),Z2364,Z2364⟩,⟨(R Z3203 u30 30),Z6763,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u42 Z475 42),Z4320,(R (R Z7668 u92 92) u104 104),(R u42 Z475 42)⟩,⟨(R u94 Z1532 94),(R Z5163 u38 38),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2548 49),(R Z6075 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,Z6940,Z3451,Z3451⟩⟩,⟨⟨Z702,(R Z4620 u38 38),Z7848,Z702⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5256 u20 20) u84 84),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2803 u86 86),Z6260,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3661,(R Z7100 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3984 u20 20) u84 84),Z7261,(R u1 Z91 1)⟩,⟨Z1065,Z4847,Z1065,Z1065⟩,⟨(R u42 Z2246 42),(R Z5555 u38 38),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3051 127),Z6660,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4188,(R Z7468 u104 104),(R u15 Z309 15)⟩,⟨(R u94 Z1319 94),(R (R Z5025 u38 38) u76 76),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2400 u106 106),Z5834,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3238 63),(R Z6824 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4392,(R (R Z7685 u92 92) u116 116),(R u15 Z519 15)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R (R Z5194 u20 20) u84 84) u86 86),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2634 113),Z6108,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R Z7002 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z732 15),Z4692,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2025 u104 104),(R (R (R Z5284 u20 20) u38 38) u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),Z6331,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3718,(R Z7138 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4032,Z7283,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1151 u24 24),Z4899,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5650,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3094,Z6700,Z3094,Z3094⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4220 u20 20) u38 38) u84 84),(R Z7573 u92 92),(R Z374 u24 24)⟩,⟨Z1366,(R (R Z5060 u20 20) u84 84),Z1366,Z1366⟩,⟨(R (R Z2501 u104 104) u128 128),Z5872,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨(R u63 Z3272 63),Z6883,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z587,Z4456,(R Z7802 u104 104),Z587⟩,⟨Z1853,(R (R Z5216 u20 20) u84 84),Z1853,Z1853⟩,⟨(R u49 Z2717 49),Z6155,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3542,(R Z7034 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2109 u33 33),(R (R Z5309 u20 20) u84 84),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R Z6467 u92 92) u104 104),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,⟨Z3765,Z7163,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,Z7193,(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z4775 u20 20) u38 38) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u42 (R u34 Z2154 34) 42),(R (R Z5384 u38 38) u86 86),(R u42 (R u34 Z2154 34) 42),(R u42 (R u34 Z2154 34) 42)⟩,⟨Z2972,Z6596,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z232 65),(R Z4098 u76 76),(R Z7341 u92 92),(R u65 Z232 65)⟩,⟨Z1239,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1239,Z1239⟩,⟨Z2344,(R Z5777 u36 36),Z2344,Z2344⟩,⟨(R u127 Z3162 127),Z6744,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4278 u38 38) u86 86),Z7632,(R u65 Z449 65)⟩,⟨(R u94 Z1478 94),(R Z5128 u36 36),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2536 113),Z6031,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,(R Z6914 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z659 79),(R Z4576 u36 36),(R Z7832 u104 104),(R u79 Z659 79)⟩,⟨Z1913,(R (R Z5241 u20 20) u84 84),Z1913,Z1913⟩,⟨(R Z2776 u38 38),Z6212,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3613,Z7066,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3882,Z7225,(R u34 (R u1 Z44 1) 34)⟩,⟨Z969,(R Z4816 u36 36),Z969,Z969⟩,⟨Z2229,Z5517,Z2229,Z2229⟩,⟨(R Z3016 u106 106),(R Z6635 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z284,Z4144,Z7422,Z284⟩,⟨Z1290,(R (R Z4981 u36 36) u76 76),Z1290,Z1290⟩,⟨Z2378,(R Z5806 u38 38),Z2378,Z2378⟩,⟨(R u94 Z3212 94),(R Z6786 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z491,Z4340,(R (R Z7672 u92 92) u104 104),Z491⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5169,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2572 113),Z6083,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,Z6945,Z3456,Z3456⟩⟩,⟨⟨Z706,Z4634,Z706,Z706⟩,⟨Z1977,(R (R (R Z5271 u20 20) u36 36) u84 84),Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6272,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7104 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3996,Z7271,(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),(R Z4862 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2254 42),Z5563,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3062 127),Z6668,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4194 u20 20) u84 84),(R Z7472 u104 104),(R u79 Z334 79)⟩,⟨Z1323,(R Z5032 u76 76),Z1323,Z1323⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5855,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6828 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4404,Z7775,(R u79 Z550 79)⟩,⟨Z1796,(R (R (R (R Z5199 u20 20) u38 38) u84 84) u86 86),Z1796,Z1796⟩,⟨Z2652,(R Z6121 u92 92),Z2652,Z2652⟩,⟨Z3505,(R Z7016 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z737 15),Z4706,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2038,(R (R Z5290 u20 20) u84 84),Z2038,Z2038⟩,⟨Z2860,Z6348,Z2860,Z2860⟩,⟨Z3733,Z7151,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z180,Z4046,(R Z7287 u116 116),Z180⟩,⟨(R u88 Z1158 88),Z4903,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2316,Z5706,Z2316,Z2316⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6711,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4232 u20 20) u84 84),(R Z7577 u92 92),(R Z379 u24 24)⟩,⟨Z1387,(R (R Z5065 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u49 Z2510 49),Z5964,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R Z6889 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z591,(R Z4480 u38 38),Z7811,Z591⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5220 u20 20) u84 84),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2731 113),Z6163,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3560,Z7038,Z3560,Z3560⟩⟩,⟨⟨Z811,(R (R Z4742 u38 38) u76 76),Z811,Z811⟩,⟨(R Z2131 u106 106),(R (R Z5317 u36 36) u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),(R Z6480 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3793,(R Z7167 u116 116),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38886 ok38886)
