import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s32460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 891820483728162884) (lf 57349)) (node (lf 1466531) (lf 7600869289869380583448) (lf 1466531) (lf 1466531)) (node (lf 5436432453) (lf 963883578008715342) (lf 5436432453) (lf 5436432453)) (node (lf 1990771) (lf 7453331357280361742344) (lf 1990771) (lf 1990771))) (node (node (lf 900803497552822404) (lf 102265520603176) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1966224) (lf 8264979100320919928860) (lf 1966224) (lf 1966224)) (node (lf 2007251) (lf 990868890211549196) (lf 2007251) (lf 2007251)) (node (lf 68727329235005) (lf 7453331359479384997900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161207443) (lf 123158389325888) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 113263120072744) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353181) (lf 1004410481660166204) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 891803992932794406) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020239958042) (lf 1008885487810969616) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 532543) (lf 8265123229802647207990) (lf 532543) (lf 532543)) (node (lf 7986798663) (lf 1044950569250971730) (lf 7986798663) (lf 7986798663)) (node (lf 3342663) (lf 97862441107506) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 107212047908880) (lf 1098986069003436100) (lf 1335435)) (node (lf 1035927981061849222) (lf 1008889885857677336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315628101) (lf 9298167937122211463254) (lf 7315628101) (lf 7315628101)) (node (lf 68727597867061) (lf 74772696924168) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946296333) (lf 95668450885678) (lf 1946296333) (lf 1946296333)) (node (lf 8929061901273685835922) (lf 8043708243428550230044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 105014501179430) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606779068) (lf 9002902897670079692812) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12147990661) (lf 963883583041880142) (lf 12147990661) (lf 12147990661)) (node (lf 12416614552) (lf 1080983764853276712) (lf 12416614552) (lf 12416614552)) (node (lf 106390194929471084095471648) (lf 107758515585092) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490077) (lf 7231952432688632627242) (lf 3490077) (lf 3490077))) (node (node (lf 14832345229) (lf 79172890787856) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 9298239979323086733370) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 1099000919389798492) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424599) (lf 8117450199120411656248) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1613957) (lf 89620398735384) (lf 1098989367538319434) (lf 1613957)) (node (lf 129205167055019) (lf 8043744270026546003992) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998050958) (lf 1004403881100640264) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 7231871351402665394188) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 1008913530995081268) (lf 9731956875) (lf 9731956875)) (node (lf 134702859493557) (lf 9298239962830412316700) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510733439179) (lf 1004413778987139114) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 8560280119092047478796) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 119859854639194) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 109963242897460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 122608834773062) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 8560172049193664806954) (lf 3359023) (lf 3359023))) (node (node (lf 1564833) (lf 963849493148254224) (lf 1564833) (lf 1564833)) (node (lf 113812943986823) (lf 1135024762163740736) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 630578721870413832) (lf 16846250155) (lf 16846250155)) (node (lf 3514795) (lf 1098979471933440056) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666164741) (lf 819744752848519196) (lf 1099005860212736104) (lf 22541666164741)) (node (lf 892941) (lf 109961632088092) (lf 892941) (lf 892941)) (node (lf 12470512453668972421186) (lf 860278797688422412) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615723) (lf 9002776796880513089548) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731956877) (lf 963872585778118714) (lf 9731956877) (lf 9731956877)) (node (lf 135801968320663) (lf 1080963973643681832) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869853) (lf 97863783407666) (lf 6241869853) (lf 6241869853)) (node (lf 8658067521) (lf 828753596270444582) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 8264825971336519286800) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 8265123228703135580212) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 122609103372362) (lf 7047258181) (lf 7047258181)) (node (lf 3375425) (lf 945849387484594218) (lf 3375425) (lf 3375425))) (node (node (lf 6509830173) (lf 837753097467265048) (lf 6509830173) (lf 6509830173)) (node (lf 1044945627757707400) (lf 1080981571735781462) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194287) (lf 765686708812726280) (lf 16175194287) (lf 16175194287)) (node (lf 3506545) (lf 909830484191166524) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 3506557) (lf 8117477227315245695044) (lf 155659)) (node (lf 1315106070263562244) (lf 810731503863889944) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 6241738821) (lf 981897976518230094) (lf 6241738821) (lf 6241738821)) (node (lf 7718199347) (lf 8560136001704948105224) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033271307) (lf 13423370280) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357227335731) (lf 109961632284700) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 2007237) (lf 76973062479884) (lf 2007237) (lf 2007237)) (node (lf 114852675792889672121417788) (lf 8560136003903971360780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537345171) (lf 138549404860480) (lf 10537345171) (lf 10537345171)) (node (lf 31339638497305) (lf 131954818023464) (lf 31339638497305) (lf 31339638497305)) (node (lf 778331) (lf 1004418178241675324) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 1044926379995037734) (lf 3293449) (lf 3293449))) (node (node (lf 10537361549) (lf 810727102059282448) (lf 10537361549) (lf 10537361549)) (node (lf 1564859) (lf 1008908577555349562) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 120952655151192) (lf 15638257863) (lf 15638257863)) (node (lf 3490125) (lf 1098976173398556722) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 1008913528579162128) (lf 990900776921169990) (lf 1089541)) (node (lf 7046766631) (lf 927851484602286104) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285802479628) (lf 1135026961187274842) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13724936103172250566708) (lf 1098953083654373384) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 86321394720907) (lf 963865988708352046) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852171315) (lf 9298086840443081441308) (lf 7852171315) (lf 7852171315)) (node (lf 53332287348761) (lf 990896932522786854) (lf 53332287348761) (lf 53332287348761)) (node (lf 1056879) (lf 8560199054298754662412) (lf 1056879) (lf 1056879))) (node (node (lf 810733705035399300) (lf 113260637388878) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 94905178124558541550600218) (lf 123153356161064) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 1044942872669577284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178789) (lf 8117396148228301717546) (lf 3178789) (lf 3178789))) (node (node (lf 270363) (lf 1008916277358231568) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 131954818023488) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 134148204101727) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277145) (lf 891813887195267128) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4765048839) (lf 927831143637172248) (lf 127550328864848) (lf 4765048839)) (node (lf 1053944579064422562) (lf 8265123213309972791320) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583965263) (lf 1004411577682149384) (lf 7583965263) (lf 7583965263)) (node (lf 16577781943) (lf 747674509863337996) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 837769597188259894) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 819754091852234792) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 122606955888682) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056415) (lf 6789167522324991524902) (lf 2056415) (lf 2056415))) (node (node (lf 48932092846089) (lf 123158389522528) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575931) (lf 927851486481334324) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 122608834936902) (lf 1892547) (lf 1892547)) (node (lf 3309875) (lf 891806190077001770) (lf 3309875) (lf 3309875))) (node (node (lf 1564827) (lf 1080943083460100112) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 1135030259721961536) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389533805) (lf 7231871349203642138632) (lf 8389533805) (lf 8389533805)) (node (lf 3260771) (lf 101162318233656) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9740061028098481635332) (lf 927831143905607708) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594852366) (lf 1080949679992406044) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698602707) (lf 1004406080392364044) (lf 14698602707) (lf 14698602707)) (node (lf 16980599027) (lf 7231952416195958210572) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715085) (lf 1080966176089964602) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1008908577555300392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 1004410481391730744) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 828753598149492774) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 6641530507245635469328) (lf 10537361555) (lf 10537361555)) (node (lf 8389107765) (lf 9298167918430513791028) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 14965997648) (lf 7852564549) (lf 7852564549)) (node (lf 3506497) (lf 1044928579286925354) (lf 3506497) (lf 3506497))) (node (node (lf 4362346513) (lf 963853888912687128) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 1080983770759037018) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 765686710691774472) (lf 16040911023) (lf 16040911023)) (node (lf 3277173) (lf 990895278289190972) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 990899676335702084) (lf 1204357)) (node (lf 10846928735012546469894) (lf 7600878297068635340824) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 6241738765) (lf 9298167932724164952142) (lf 6241738765) (lf 6241738765)) (node (lf 16443662515) (lf 8560172030501967134728) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 123156241842216) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 85769960554524) (lf 100617462112403) (lf 100617462112403)) (node (lf 47834326425623) (lf 1004403883113906214) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067049149) (lf 882782498684698636) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286291) (lf 117661167280214) (lf 1286291) (lf 1286291)) (node (lf 66524816023593) (lf 1008919572671741992) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 1099000917242314812) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 91266713583654) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230797) (lf 9297969740255699828752) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 1008916280176803898) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 7248535640) (lf 16577781959) (lf 16577781959)) (node (lf 3539279) (lf 846777890384609336) (lf 3539279) (lf 3539279)))) (node (node (node (lf 106501) (lf 107212584583192) (lf 990902974870585418) (lf 106501)) (node (lf 3825541129) (lf 1080973871933161496) (lf 3825541129) (lf 3825541129)) (node (lf 44535523106831) (lf 1135039055815180400) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549861) (lf 74774039166984) (lf 16980549861) (lf 16980549861))) (node (node (lf 79174300680324) (lf 1135002774548742190) (lf 79174300680324) (lf 79174300680324)) (node (lf 11363716799950966136882) (lf 9298122869240100470812) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549291054346977304) (lf 105014501408806) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1007711) (lf 76971720179724) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 1008923975214694486) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 138546787581992) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 122608700719172) (lf 942181) (lf 942181)) (node (lf 3326245) (lf 7305757423382114566186) (lf 3326245) (lf 3326245))) (node (node (lf 778267) (lf 7896134284241535614992) (lf 778267) (lf 778267)) (node (lf 1026930679425286276) (lf 981897974504865856) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131957033582792) (lf 6789032397843495747592) (lf 131957033582792) (lf 131957033582792)) (node (lf 3490139) (lf 909828285704781880) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355786375) (lf 981891931351760920) (lf 120953527566416) (lf 13355786375)) (node (lf 499755) (lf 1008889887468552216) (lf 499755) (lf 499755)) (node (lf 62127843434513) (lf 1004418174752014344) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306077785) (lf 6936741460621285212172) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892968591) (lf 981884785264377910) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 963869282075574312) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 1004410480989077554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 765703201487142950) (lf 2023615) (lf 2023615))) (node (node (lf 10268893321) (lf 138549404860536) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504349) (lf 109963243356212) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 1004418179181199434) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 8560199070791429079082) (lf 3408183) (lf 3408183))) (node (node (lf 1826967) (lf 7600761203478323494936) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 963883583377424462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 8117315064743311228936) (lf 1957999) (lf 1957999)) (node (lf 3260777) (lf 9003056044246666379320) (lf 3260777) (lf 3260777)))) (node (node (node (lf 110511187370119) (lf 1008895937198424092) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452267) (lf 810733699129049116) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1004411577950584844) (lf 14698569875) (lf 14698569875)) (node (lf 16846315739) (lf 7748461250260765179916) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570224147) (lf 13423370304) (lf 5570224147) (lf 5570224147)) (node (lf 31339772813353) (lf 13422297128) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218715) (lf 122607895183416) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050849) (lf 8117414160427787976742) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627475) (lf 7895909104260166680592) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021045) (lf 927841584031465526) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241477) (lf 127558314950736) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 828760195219259442) (lf 3195205) (lf 3195205))) (node (node (lf 10805813393) (lf 83570937102360) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 123158725066848) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 7305739390291907379208) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375481) (lf 990895278289256508) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 89619861667856) (lf 990899676335767620) (lf 1204359)) (node (lf 127005875364007) (lf 109961363849240) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436383245) (lf 981902374564741206) (lf 5436383245) (lf 5436383245)) (node (lf 16846315699) (lf 909801896888844296) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 13087211560) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 1080973872201596956) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 1004410480183771174) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664395965) (lf 9002893890470824935436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1286297) (lf 131954818441328) (lf 1286297) (lf 1286297)) (node (lf 101717040857240) (lf 1080981565829988392) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555800657) (lf 107758515519556) (lf 53332555800657) (lf 53332555800657)) (node (lf 3424537) (lf 9003056034351061729318) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638221) (lf 9297996761853464100880) (lf 103914654638221) (lf 103914654638221)) (node (lf 565315) (lf 8265069188806141919290) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1044957723861254236) (lf 1908841) (lf 1908841)) (node (lf 3227987) (lf 846777892263657528) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122437) (lf 878300893584719896) (lf 111057922883658) (lf 1122437)) (node (lf 1400875) (lf 8043708241229526974488) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 1004379691844468744) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135041812513980596) (lf 9003056017858387312648) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 109964250480692) (lf 1171471) (lf 1171471)) (node (lf 12685058227) (lf 8855446047466539712540) (lf 12685058227) (lf 12685058227)) (node (lf 51133398278219) (lf 1004403883382341674) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 1098955282677628940) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429659287) (lf 117660831383638) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109979) (lf 819754092523339828) (lf 138001260109979) (lf 138001260109979)) (node (lf 13060808272824844976194) (lf 108858027147334) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3326247) (lf 846770195682263082) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572614215221262) (lf 927820696129224720) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 1135020364117164096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 7453115184498247565320) (lf 7181262891) (lf 7181262891)) (node (lf 3408225) (lf 101160975990840) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355901063) (lf 107212585238552) (lf 120953527566424) (lf 13355901063)) (node (lf 7315365931) (lf 810733698323644444) (lf 7315365931) (lf 7315365931)) (node (lf 62128917192721) (lf 105012488142856) (lf 62128917192721) (lf 62128917192721)) (node (lf 113643749955258445950943288) (lf 765688907835981836) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82209907356971112272592904) (lf 1135007172595253302) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669463) (lf 1135006070465789992) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321755) (lf 122607492530226) (lf 6510321755) (lf 6510321755)) (node (lf 2105473) (lf 765703203366191142) (lf 2105473) (lf 2105473))) (node (node (lf 12416458905) (lf 6715299469142098378768) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860061) (lf 927840487338524724) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 1044946171204460618) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 990885382684540970) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 702645112806801432) (lf 1318945) (lf 1318945)) (node (lf 128106595147913) (lf 113263120416846) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449731119) (lf 6936741458422261956616) (lf 7449731119) (lf 7449731119)) (node (lf 3375473) (lf 8560172059089269456956) (lf 3375473) (lf 3375473)))) (node (node (node (lf 110511187435657) (lf 1134996726765027356) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174669969) (lf 9297969746852769595420) (lf 16174669969) (lf 16174669969)) (node (lf 16443482323) (lf 1004418175020449804) (lf 16443482323) (lf 16443482323)) (node (lf 16846119099) (lf 828739304498331660) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269907) (lf 117660831105088) (lf 1269907) (lf 1269907)) (node (lf 35737953558553) (lf 123151745286184) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766813) (lf 105015709368376) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 882796792335859750) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 79169132494864) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198964) (lf 8043708257722201391158) (lf 138551150198964) (lf 138551150198964)) (node (lf 7986815079) (lf 134148203995216) (lf 7986815079) (lf 7986815079)) (node (lf 3162439) (lf 882803388868755506) (lf 3162439) (lf 3162439))) (node (node (lf 15100813457) (lf 783709906099617816) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 138551887888504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132188991568) (lf 8117396129536604045320) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3506553) (lf 8560280145480326545468) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 891820485607211076) (lf 155653)) (node (lf 434217) (lf 7896017195049270280216) (lf 434217) (lf 434217)) (node (lf 6241787979) (lf 9298122896727891165262) (lf 6241787979) (lf 6241787979)) (node (lf 7986913395) (lf 846751502105542664) (lf 7986913395) (lf 7986913395))) (node (node (lf 900803498022609030) (lf 10939269160) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466419) (lf 8855274910680699322396) (lf 1466419) (lf 1466419)) (node (lf 16443482309) (lf 1004423672578670604) (lf 16443482309) (lf 16443482309)) (node (lf 114852675792889672658419804) (lf 846753701128798220) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013756563) (lf 131952334995520) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 117661166649384) (lf 35737953542185) (lf 35737953542185)) (node (lf 1135030266232520860) (lf 1004411581171810364) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178761) (lf 909818389563260966) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 1080943082922639376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 1008906380142968886) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 1044957723190165586) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 990889780731052082) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 927831143100301328) (lf 909835981749305414) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1080947480969347096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241689613) (lf 1080981566367072342) (lf 6241689613) (lf 6241689613)) (node (lf 13724936103172250681444) (lf 990866690986868744) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946296333) (lf 107214061174830) (lf 1946296333) (lf 1946296333)) (node (lf 1482805) (lf 8265069172313467502620) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 122606687223846) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1139548161054572732) (lf 909804095912099852) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1286277) (lf 1008919577168183374) (lf 1286277) (lf 1286277)) (node (lf 1531963) (lf 119854821228584) (lf 1531963) (lf 1531963)) (node (lf 106390194929471083827036192) (lf 122608700555332) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3522845) (lf 7453313361573549899818) (lf 3522845) (lf 3522845))) (node (node (lf 14832607389) (lf 1134986279256588304) (lf 14832607389) (lf 14832607389)) (node (lf 1630403) (lf 113263120072768) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 127550597431391) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490135) (lf 8560172056890246201400) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 107212584779800) (lf 115454627168336) (lf 1105927)) (node (lf 129204361715851) (lf 8265105198911463276568) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998018190) (lf 1004406080123928584) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880279) (lf 7305658327697637818380) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 98966986227764) (lf 9731956871) (lf 9731956871)) (node (lf 16443187381) (lf 1134992876326813724) (lf 16443187381) (lf 16443187381)) (node (lf 138003542139083) (lf 105014769614890) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105535) (lf 990868891083964428) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 1135026965952036954) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 1008905279020466228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 1004423676470984774) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 882798992701292586) (lf 3457327) (lf 3457327))) (node (node (lf 1826977) (lf 9298122862643030704144) (lf 1826977) (lf 1826977)) (node (lf 127008023060679) (lf 119854821228608) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 6272640657369000624136) (lf 15772246187) (lf 15772246187)) (node (lf 3539297) (lf 945857084065988664) (lf 3539297) (lf 3539297)))) (node (node (node (lf 22541666230281) (lf 837759151358033948) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315365901) (lf 963856087935942684) (lf 7315365901) (lf 7315365901)) (node (lf 12470404365078690807826) (lf 1004393985764278284) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615707) (lf 7305712370893166362636) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956873) (lf 981886984287633466) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 100063611633704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 1099000916571226162) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 828753596807315494) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 8855121781696298680336) (lf 3959660571) (lf 3959660571)) (node (lf 8389140541) (lf 981883682867068980) (lf 8389140541) (lf 8389140541)) (node (lf 860261) (lf 115455096930384) (lf 860261) (lf 860261)) (node (lf 3408193) (lf 1044928579018358826) (lf 3408193) (lf 3408193))) (node (node (lf 2214797329) (lf 83567179005976) (lf 2214797329) (lf 2214797329)) (node (lf 1044945627757707400) (lf 117661166927958) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943823) (lf 765686709349597192) (lf 16040943823) (lf 16040943823)) (node (lf 3539313) (lf 909830486070214716) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 9518817189505810874372) (lf 3539325) (lf 8560199085085080240196) (lf 9518817189505810874372)) (node (lf 1368103) (lf 9297969744653746339864) (lf 1368103) (lf 1368103)) (node (lf 7315480645) (lf 9298140911126400680014) (lf 7315480645) (lf 7315480645)) (node (lf 16577896691) (lf 846751503984590856) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 113260637044776) (lf 9597722763) (lf 9597722763)) (node (lf 11289920813158069854226) (lf 927827290380304412) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 134155184259268) (lf 122604942622732) (lf 134155184259268) (lf 134155184259268)) (node (lf 114852675792886373586534460) (lf 846753703007846412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12147957907) (lf 138551552344128) (lf 12147957907) (lf 12147957907)) (node (lf 66524279119913) (lf 13422755880) (lf 66524279119913) (lf 66524279119913)) (node (lf 778327) (lf 122608163684412) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 91266713518118) (lf 3326217) (lf 3326217))) (node (node (lf 12684861595) (lf 900818891184701456) (lf 12684861595) (lf 12684861595)) (node (lf 1564855) (lf 1080966172667019322) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 122610311200856) (lf 15638257831) (lf 15638257831)) (node (lf 3359055) (lf 1098976173398622258) (lf 3359055) (lf 3359055)))) (node (node (node (lf 872488965) (lf 1080953530431176720) (lf 1044943972449714246) (lf 872488965)) (node (lf 31338833174537) (lf 963880281621315608) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 1080987063925211232) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 945830694444744712) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321394720901) (lf 981880387217866798) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094107701) (lf 8043744272225569259548) (lf 4094107701) (lf 4094107701)) (node (lf 66526426882073) (lf 1004423674323501094) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056863) (lf 909804097791148044) (lf 1056863) (lf 1056863))) (node (node (lf 1237015) (lf 113262784872526) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 1135030259721961512) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 1044957722250641476) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195173) (lf 8560118005998136262698) (lf 3195173) (lf 3195173))) (node (node (lf 270351) (lf 1080973871396290576) (lf 270351) (lf 270351)) (node (lf 1459221259480481796) (lf 13422755904) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131957033582820) (lf 134155384815724) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342681) (lf 8560181064089500958776) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9597689991) (lf 927848735823216664) (lf 7248478288) (lf 9597689991)) (node (lf 1053937981793255562) (lf 981868289704280088) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465169) (lf 909801897895477256) (lf 5436465169) (lf 5436465169)) (node (lf 16577650871) (lf 8560036924712169029644) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 100066497396790) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 98960341893160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 1099000916034355242) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056383) (lf 6936741474914936373286) (lf 2056383) (lf 2056383))) (node (node (lf 10330428900450345598984) (lf 1135030262339436640) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 963880283500363828) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 1099000917913403462) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 8560181056392919564330) (lf 3391797) (lf 3391797))) (node (node (lf 1826971) (lf 702645107438092312) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 131949449314368) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389533805) (lf 7453232278088559411208) (lf 8389533805) (lf 8389533805)) (node (lf 3309923) (lf 1098979471933505592) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740061028098951421956) (lf 963877533110681628) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11142328850567594819598) (lf 85769960357916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 882810539720867852) (lf 16309215443) (lf 16309215443)) (node (lf 16980599019) (lf 7305739392490930634764) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805715081) (lf 102265521111098) (lf 10805715081) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 1080966172666970152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 1004411580903374904) (lf 8389369885) (lf 8389369885)) (node (lf 8657969217) (lf 9002839861568947552294) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 6862891436130552741904) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 1080962874669400116) (lf 68723570810909) (lf 68723570810909)) (node (lf 958565) (lf 120952655151184) (lf 958565) (lf 958565)) (node (lf 3522881) (lf 1098971775352274986) (lf 3522881) (lf 3522881))) (node (node (lf 6509830161) (lf 981868287690604568) (lf 6509830161) (lf 6509830161)) (node (lf 6107553867) (lf 119860190183514) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 801715507710803976) (lf 16040714415) (lf 16040714415)) (node (lf 3309941) (lf 1044938474622943292) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1044942872669454404) (lf 1335429)) (node (lf 10847144907794660253702) (lf 819738703118647320) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7315480589) (lf 1080977168320561230) (lf 7315480589) (lf 7315480589)) (node (lf 16577880275) (lf 882780301003620360) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 123158389325864) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 1134992876326354972) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215151126) (lf 1004406082137194534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719069) (lf 8117450174931155845132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1482899) (lf 117661167542358) (lf 1482899) (lf 1482899)) (node (lf 66524816023577) (lf 1080977167783411752) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 1004411581708681284) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 8560280133385698639910) (lf 3490065) (lf 3490065))) (node (node (lf 10805813389) (lf 819734301314039824) (lf 10805813389) (lf 10805813389)) (node (lf 96718788228421268288241696) (lf 1080973874214862906) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 14966161496) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 846777890921480248) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 783715955561054232) (lf 1044946171204337738) (lf 4630618117)) (node (lf 7046897705) (lf 109961364307992) (lf 7046897705) (lf 7046897705)) (node (lf 43435743043599) (lf 122607492390962) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664461493) (lf 8560280116893024223240) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85771571798154) (lf 819754099167117364) (lf 85771571798154) (lf 85771571798154)) (node (lf 103916265447603) (lf 8265123215508996046876) (lf 103916265447603) (lf 103916265447603)) (node (lf 1549304248486510616) (lf 91266713640998) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 974959) (lf 990868890010124300) (lf 974959) (lf 974959))) (node (node (lf 10268893331) (lf 1008923977362178134) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393259) (lf 810743598491795502) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 1098986069003329604) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 846770193803214890) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 8043708236831480463376) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 1008919572671742016) (lf 1630279) (lf 1630279)) (node (lf 131957033566408) (lf 6936606350433440595976) (lf 131957033566408) (lf 131957033566408)) (node (lf 3244381) (lf 8560199078488010473528) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11208351879) (lf 1008895936929988632) (lf 127550597431376) (lf 11208351879)) (node (lf 352269) (lf 9298167903037351002136) (lf 352269) (lf 352269)) (node (lf 7584096337) (lf 74773166751752) (lf 7584096337) (lf 7584096337)) (node (lf 66528306077753) (lf 7231889365801174908940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 1008906383028650038) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 1008905279020367912) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 1004411580500721714) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 765703202024013862) (lf 1958111) (lf 1958111))) (node (node (lf 12416393367) (lf 138551552344184) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 1135017069340753972) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 122609103208522) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 909820590465564714) (lf 3424567) (lf 3424567))) (node (node (lf 1564815) (lf 7895909108658213191704) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 981897981886939214) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 8560036922513145774088) (lf 7584211047) (lf 7584211047)) (node (lf 3309929) (lf 1098979471933669432) (lf 3309929) (lf 3309929)))) (node (node (node (lf 84122371432581) (lf 1008913529384468508) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745419407) (lf 7896017197248293535772) (lf 11745419407) (lf 11745419407)) (node (lf 133605361377491) (lf 76972189941772) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315707) (lf 828739303156154380) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 113260637044800) (lf 5570256915) (lf 5570256915)) (node (lf 31339772813337) (lf 113254932676648) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 1004418177973239864) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248952545) (lf 8560136018197622521894) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111123) (lf 8264843985735028801552) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021021) (lf 100063611715638) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547845) (lf 12818677840) (lf 16443547845) (lf 16443547845)) (node (lf 3260741) (lf 9002839868166017318962) (lf 3260741) (lf 3260741))) (node (node (lf 15100813469) (lf 1134990677302902808) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 1135030264822464608) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577312605488510992464) (lf 7453313342881852227592) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3408249) (lf 1044938474623008828) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335431) (lf 783715955024183312) (lf 107759388000324) (lf 1335431)) (node (lf 819750800901554310) (lf 927825091357048856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315628113) (lf 9298140915524447191126) (lf 7315628113) (lf 7315628113)) (node (lf 16309182643) (lf 909801897425715208) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 138549404860456) (lf 13624500363) (lf 13624500363)) (node (lf 6863008549520194945170) (lf 109961632743452) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 1004411579695415334) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606975708) (lf 891789697402585100) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12147957893) (lf 13423108216) (lf 12147957893) (lf 12147957893)) (node (lf 12416630964) (lf 117655797940264) (lf 12416630964) (lf 12416630964)) (node (lf 70925010280529) (lf 122608700489796) (lf 70925010280529) (lf 70925010280529)) (node (lf 3490073) (lf 1098969576329019430) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682637) (lf 109960826978320) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 8265105217603160948794) (lf 581699) (lf 581699)) (node (lf 62129454243881) (lf 120953527591004) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277139) (lf 9002857885863061717048) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221568645) (lf 819744752580083736) (lf 8560280153176907939914) (lf 13221568645)) (node (lf 3959808043) (lf 8265069170114444247064) (lf 3959808043) (lf 3959808043)) (node (lf 131405532717199) (lf 1004393985495842824) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 1098953083654602760) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 927840490224205876) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460787) (lf 1008892086491807772) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626072694859) (lf 882810541734133802) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105595) (lf 945832894810177548) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 1135024766928781398) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 819754096281436212) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 122608834707526) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 7453367404769078444074) (lf 3375405) (lf 3375405))) (node (node (lf 1319067) (lf 8043744265628499492880) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 981902372551442496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 630578719991365640) (lf 16040943819) (lf 16040943819)) (node (lf 3440993) (lf 990893079265935416) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13356032135) (lf 1134996726496591896) (lf 127550597431384) (lf 13356032135)) (node (lf 7315218445) (lf 819740897712603164) (lf 7315218445) (lf 7315218445)) (node (lf 12396716473473078771728) (lf 74774039224328) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 113643749955258445950812216) (lf 765688908372852748) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10035389081661512728588) (lf 102265520652346) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 100617327796375) (lf 100059853537320) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 1004418177570586674) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 6936804525309719674918) (lf 8658067577) (lf 8658067577))) (node (node (lf 12416393353) (lf 684626312492679184) (lf 12416393353) (lf 12416393353)) (node (lf 4362575925) (lf 8265105214304626065460) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 1044957722653294666) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 1044928579018293290) (lf 3473723) (lf 3473723))) (node (node (lf 2214830105) (lf 9297861658262689251352) (lf 2214830105) (lf 2214830105)) (node (lf 128106595131529) (lf 1135020369217814606) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194347) (lf 7231889363602151653384) (lf 16175194347) (lf 16175194347)) (node (lf 3408241) (lf 882808888305942588) (lf 3408241) (lf 3408241)))) (node (node (node (lf 684626317392527492) (lf 1135014318951071772) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1425552) (lf 819740902141902876) (lf 1425552) (lf 1425552)) (node (lf 1810643) (lf 105012756414476) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 9002839847275296391180) (lf 2072701) (lf 2072701))) (node (node (lf 1466515) (lf 119857706909760) (lf 1466515) (lf 1466515)) (node (lf 66524816023607) (lf 131948912050216) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980386013) (lf 101162318291000) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 8560172046994641551398) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 109960826781712) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135011022429913244) (lf 8265069186607118663734) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274567) (lf 115455096979538) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 882803390747803698) (lf 3211591) (lf 3211591))) (node (node (lf 1008894837687255184) (lf 6715425574329711493144) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053955576127045770) (lf 8043744299713359953998) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194345) (lf 8560117987306438590472) (lf 16175194345) (lf 16175194345)) (node (lf 3539321) (lf 990895279363031100) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 909834882237677636) (lf 548869)) (node (lf 335877) (lf 8264952076524132401176) (lf 335877) (lf 335877)) (node (lf 7315529803) (lf 8265123242996786741326) (lf 7315529803) (lf 7315529803)) (node (lf 7852679251) (lf 846751502642413576) (lf 7852679251) (lf 7852679251))) (node (node (lf 900803498022609028) (lf 13086752808) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 32439284441139) (lf 837755300651417628) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810629) (lf 1044912086343999500) (lf 1810629) (lf 1810629)) (node (lf 114852675792889672658419772) (lf 846753701665669132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161240211) (lf 131954482479168) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 119860189937704) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 103360469008444) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 909818391442309158) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038606860) (lf 79172890591248) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516151) (lf 109963645550650) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 115455969452114) (lf 16040927463) (lf 16040927463)) (node (lf 3391821) (lf 1044932977064804402) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 963877532305375248) (lf 909835983628353606) (lf 1597587)) (node (lf 3825541159) (lf 83570937298968) (lf 3825541159) (lf 3825541159)) (node (lf 7315431437) (lf 1008926171352268890) (lf 7315431437) (lf 7315431437)) (node (lf 13724918087124272316468) (lf 1044909887320621064) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 139277) (lf 109962841055278) (lf 139277) (lf 139277)) (node (lf 3825639475) (lf 8855364982673246896156) (lf 3825639475) (lf 3825639475)) (node (lf 9076798001593970114710) (lf 1004418176765280294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204125884) (lf 909804096448970764) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1482909) (lf 1008919579315667022) (lf 1482909) (lf 1482909)) (node (lf 67623924949035) (lf 1135026961187029032) (lf 67623924949035) (lf 67623924949035)) (node (lf 140752589668572) (lf 990899676537126980) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490079) (lf 828755795293700138) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730829) (lf 927851484065415184) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 119860189937728) (lf 1663171) (lf 1663171)) (node (lf 132506789404873) (lf 127558314983528) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178841) (lf 882806689282687032) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2617319431) (lf 109962102767640) (lf 115455969345616) (lf 2617319431)) (node (lf 129205167022219) (lf 8855401009271242670104) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092016033906830) (lf 882780300131205128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 7453232280287582666764) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 98964100112436) (lf 11745239183) (lf 11745239183)) (node (lf 16443220149) (lf 109962840096808) (lf 16443220149) (lf 16443220149)) (node (lf 121510733373595) (lf 105014769680426) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056439) (lf 1044912086612508684) (lf 2056439) (lf 2056439))) (node (node (lf 7896026202252887867526) (lf 1080987066810892384) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 98964100087860) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1044943972181205062) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 9002893906963499352106) (lf 3506479) (lf 3506479))) (node (node (lf 1269911) (lf 8855446040869469945872) (lf 1269911) (lf 1269911)) (node (lf 118210990497927) (lf 1080987063388209216) (lf 118210990497927) (lf 118210990497927)) (node (lf 1126030764498567338) (lf 6789149491433807593480) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162467) (lf 990893079266000952) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9739988966106397196292) (lf 89620667170844) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351139265865924620) (lf 981870486713860124) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12470512451469747699730) (lf 1004400582834143244) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615675) (lf 801717704855011340) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520417976457) (lf 1008908582051905594) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925158) (lf 102258876825640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 1004406083345154104) (lf 8389402717) (lf 8389402717)) (node (lf 8658034785) (lf 8117396146029278461990) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 684626316250775568) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 8855446060660679245876) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 122609640030288) (lf 7852630117) (lf 7852630117)) (node (lf 3440961) (lf 93465736839210) (lf 3440961) (lf 3440961))) (node (node (lf 4362346521) (lf 109961363652632) (lf 4362346521) (lf 4362346521)) (node (lf 127556839325832) (lf 1135024767264325718) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943791) (lf 8117333079141820743688) (lf 16040943791) (lf 16040943791)) (node (lf 3178869) (lf 945859281344397372) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 909834884116725828) (lf 1106053)) (node (lf 30239724216359) (lf 819738699360550936) (lf 30239724216359) (lf 30239724216359)) (node (lf 5033730061) (lf 8855446074954330406990) (lf 5033730061) (lf 5033730061)) (node (lf 16846332147) (lf 7453367386077380771848) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 117658683621416) (lf 10403029131) (lf 10403029131)) (node (lf 11289920815357093109778) (lf 1008892084880932892) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1761367) (lf 1099000914021089292) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 7453367388276404027404) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1253523) (lf 113263120769102) (lf 1253523) (lf 1253523)) (node (lf 66524279119897) (lf 138551887888424) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 990895278490615868) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 1098969576328790054) (lf 3375377) (lf 3375377))) (node (node (lf 14832345243) (lf 8264952072126085890064) (lf 14832345243) (lf 14832345243)) (node (lf 1564847) (lf 102262634971194) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 127558314950744) (lf 16040911047) (lf 16040911047)) (node (lf 3408207) (lf 7231970454783723536440) (lf 3408207) (lf 3408207)))) (node (node (node (lf 73733) (lf 1134996725959720976) (lf 1098987168515063878) (lf 73733)) (node (lf 57728185999399) (lf 981894680130830360) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139655) (lf 9298240000213807661152) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664576181) (lf 945830695786921992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 702640716170477700) (lf 1008901984982138926) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852204085) (lf 8265105201110486532124) (lf 7852204085) (lf 7852204085)) (node (lf 66526963769369) (lf 1044926379995160614) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007735) (lf 9002920912068589207564) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 1135020366734786638) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 131949449314344) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589668512) (lf 107764958199876) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260709) (lf 828755797172748330) (lf 3260709) (lf 3260709))) (node (node (lf 778273) (lf 109960827437072) (lf 778273) (lf 778273)) (node (lf 15369576645) (lf 138551887888448) (lf 15369576645) (lf 15369576645)) (node (lf 1080992019110461640) (lf 6124949611188743929864) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391835) (lf 891813888537444408) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 963859940656201752) (lf 134148203937872) (lf 10134560903)) (node (lf 1053944578863022218) (lf 9298140881439586730008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192783) (lf 74773166686216) (lf 62128917192783) (lf 62128917192783)) (node (lf 1112522164304265398) (lf 747674511205515276) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745222791) (lf 107214598045750) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 109963242799144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1004403883919212594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 7231889380094826070054) (lf 2023663) (lf 2023663))) (node (node (lf 10330573028833030774806) (lf 1135030264486920288) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 68723839311931) (lf 1008916279774150708) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 111057050402890) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 891806191956049962) (lf 3424565) (lf 3424565))) (node (node (lf 1237135) (lf 702645109048705048) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 1135039055815114816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 925805) (lf 747672310303211528) (lf 925805) (lf 925805)) (node (lf 3178857) (lf 990893080339775544) (lf 3178857) (lf 3178857)))) (node (node (node (lf 84122371432583) (lf 981874339434151964) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452199) (lf 1134992876326158364) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 882782499154460684) (lf 14430134419) (lf 14430134419)) (node (lf 16980599003) (lf 7453313345080875483148) (lf 16980599003) (lf 16980599003))) (node (node (lf 720655664502898824) (lf 107214866939962) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 102262634922024) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 1004413779926663224) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657838145) (lf 846767994779959334) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550643867) (lf 702640711002193936) (lf 12550643867) (lf 12550643867)) (node (lf 8389107741) (lf 1135006070466347060) (lf 8389107741) (lf 8389107741)) (node (lf 827461) (lf 122610311200848) (lf 827461) (lf 827461)) (node (lf 3547567) (lf 6936804531906789441586) (lf 3547567) (lf 3547567))) (node (node (lf 6510092321) (lf 1008889885857480728) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 1135026966287581274) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 6936804508817045258248) (lf 1974385) (lf 1974385)) (node (lf 3342709) (lf 103361341423676) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 107759387934788) (lf 1597573)) (node (lf 10847144912192706764806) (lf 837753097870065688) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6241787973) (lf 8265123247394833252438) (lf 6241787973) (lf 6241787973)) (node (lf 16577880243) (lf 891787498916200456) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 131952334995496) (lf 13624270987) (lf 13624270987)) (node (lf 133603213615283) (lf 981894680399265820) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215052822) (lf 882810541465698342) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719037) (lf 8560172032700990390284) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537345157) (lf 123158725419104) (lf 10537345157) (lf 10537345157)) (node (lf 66524279021593) (lf 113257751363624) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 909834883244310596) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 990883184735125542) (lf 3522833) (lf 3522833))) (node (node (lf 12684894365) (lf 819734305072136208) (lf 12684894365) (lf 12684894365)) (node (lf 11806492703664705601568) (lf 109963646009402) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 134155384815704) (lf 15503777959) (lf 15503777959)) (node (lf 3162451) (lf 8117414170323392626744) (lf 3162451) (lf 3162451)))) (node (node (node (lf 565253) (lf 878297595049787416) (lf 111057922818122) (lf 565253)) (node (lf 7046766601) (lf 1135017067461705752) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929465358) (lf 107764958093380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549813) (lf 990866692060708872) (lf 16980549813) (lf 16980549813))) (node (node (lf 85771370446980) (lf 98966985769012) (lf 85771370446980) (lf 85771370446980)) (node (lf 12416622771) (lf 981870488727535644) (lf 12416622771) (lf 12416622771)) (node (lf 1549304248956297240) (lf 122606687453222) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 974943) (lf 1044912086343876620) (lf 974943) (lf 974943))) (node (node (lf 10268893319) (lf 1080981569252753494) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 1008916279371497518) (lf 138001394393243) (lf 138001394393243)) (node (lf 942183) (lf 1099000917779185732) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 846770194340085802) (lf 3211559) (lf 3211559))) (node (node (lf 778263) (lf 8265069165716397735952) (lf 778263) (lf 778263)) (node (lf 12027736550504854511682) (lf 1080977167783411776) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 7231754255613330292744) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 909828287046959160) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 1099005860212703312) (lf 13355835527)) (node (lf 892971) (lf 1080947481506611224) (lf 892971) (lf 892971)) (node (lf 6510223377) (lf 122604674023432) (lf 6510223377) (lf 6510223377)) (node (lf 66528305946681) (lf 7305676342096147333132) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 44531361882121) (lf 1008913531129298998) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107859607) (lf 1080962874132037672) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1004413779524010034) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 8117333095634495160358) (lf 1958079) (lf 1958079))) (node (node (lf 101715094462601) (lf 684626310882066448) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124061) (lf 7896134304032744914996) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 990902975072010314) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 945849385739747370) (lf 3506487) (lf 3506487))) (node (node (lf 1826959) (lf 8043483061248158040088) (lf 1826959) (lf 1826959)) (node (lf 128106595147973) (lf 1008919579651211342) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211023) (lf 747672312182259720) (lf 7584211023) (lf 7584211023)) (node (lf 3342697) (lf 7453367414664683094076) (lf 3342697) (lf 3342697)))) (node (node (node (lf 110510650499205) (lf 89620667629596) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040452263) (lf 8264952078723155656732) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 122604942393356) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250203) (lf 8117396131735627300876) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 113262784528448) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136309) (lf 117653516058664) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 105015709204536) (lf 16980353243) (lf 16980353243)) (node (lf 141304157569248) (lf 846767996659007526) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 12550627467) (lf 702640714760290320) (lf 12550627467) (lf 12550627467)) (node (lf 139100905971869) (lf 1008916279908368438) (lf 139100905971869) (lf 139100905971869)) (node (lf 134155989721284) (lf 7248535632) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293509) (lf 846774591849726002) (lf 3293509) (lf 3293509))) (node (node (lf 10805780625) (lf 6641611576436974796824) (lf 10805780625) (lf 10805780625)) (node (lf 129207314768011) (lf 131954818089072) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323242064) (lf 828737103596027912) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3424633) (lf 103361341489212) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597575) (lf 837759150552727568) (lf 990899677409542212) (lf 1597575)) (node (lf 1035927981531652258) (lf 963853888912883736) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241787917) (lf 8855446079352376918102) (lf 6241787917) (lf 6241787917)) (node (lf 9224480056519836713138) (lf 8560199052099731406856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 810743601377476654) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 1135017067730141212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951430) (lf 909832139229970470) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606975676) (lf 8560181039900245147660) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1253509) (lf 13423370360) (lf 1253509) (lf 1253509)) (node (lf 101717040857240) (lf 1135024762163740712) (lf 101717040857240) (lf 101717040857240)) (node (lf 106390194929471084095537232) (lf 945863680263340100) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3391773) (lf 7231925411090868355114) (lf 3391773) (lf 3391773))) (node (node (lf 121508719763613) (lf 927820693310537744) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 981886981401952314) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 122610311331932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293523) (lf 882806687403638840) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1155205) (lf 878301993096364056) (lf 990902975944425546) (lf 1155205)) (node (lf 3154468875) (lf 8855364980474223640600) (lf 3154468875) (lf 3154468875)) (node (lf 1071978770998051014) (lf 1004400582565707784) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 6272640659568023879692) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 963877534721294388) (lf 5301739535) (lf 5301739535)) (node (lf 16443154611) (lf 9298167905236374257692) (lf 16443154611) (lf 16443154611)) (node (lf 104576584825608357357961242) (lf 1004410480452206634) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 1044912086343942156) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 1008926174237950042) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 837768491032854580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 1004418178912763974) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 882798990822244394) (lf 3391789) (lf 3391789))) (node (node (lf 1319063) (lf 8265105194513416765456) (lf 1319063) (lf 1319063)) (node (lf 118211393167559) (lf 1008923970718318656) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 630578720528236552) (lf 16040943787) (lf 16040943787)) (node (lf 3473761) (lf 1044936275599687736) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7305658333200028598407) (lf 1135014318682636312) (lf 134148204101720) (lf 7305658333200028598407)) (node (lf 499725) (lf 837755296490520604) (lf 499725) (lf 499725)) (node (lf 1728595) (lf 122604674187272) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 8560054939110678544396) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512728584) (lf 107214866481210) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135801968418983) (lf 109963377033256) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 122607492595762) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 7231952430489609371686) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715631349897) (lf 7600743184681767469072) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738221977629) (lf 963869284357554228) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 111063493083210) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 93465736773674) (lf 3506491) (lf 3506491))) (node (node (lf 2214830097) (lf 810731499300388888) (lf 2214830097) (lf 2214830097)) (node (lf 127556839325892) (lf 981902379933450326) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194343) (lf 7305676339897124077576) (lf 16175194343) (lf 16175194343)) (node (lf 3457393) (lf 891816085681651772) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7379382255801213173892) (lf 95668450738216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1966254) (lf 837755296893321244) (lf 1966254) (lf 1966254)) (node (lf 16443400389) (lf 76972190007308) (lf 16443400389) (lf 16443400389)) (node (lf 68727329366109) (lf 7231970430594467725324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1728659) (lf 119859854393408) (lf 1728659) (lf 1728659)) (node (lf 31339772715033) (lf 8053588008) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101304989) (lf 122607895412792) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 882796793678037030) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 927820693310341136) (lf 1286173) (lf 1286173)) (node (lf 138551150198940) (lf 927841586850152502) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 990907373118521426) (lf 7047274535) (lf 7047274535)) (node (lf 3260743) (lf 891810590002561074) (lf 3260743) (lf 3260743))) (node (node (lf 1368227) (lf 810731500105793560) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 8265105228598277226574) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952553) (lf 828737105475076104) (lf 17248952553) (lf 17248952553)) (node (lf 3187075) (lf 1044938474891575356) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155655) (lf 3441021) (lf 909834882774548548) (lf 155655)) (node (lf 827433) (lf 8855247886883911794712) (lf 827433) (lf 827433)) (node (lf 5436432397) (lf 8855419053356566134862) (lf 5436432397) (lf 5436432397)) (node (lf 7852679219) (lf 8117414143935113560072) (lf 7852679219) (lf 7852679219))) (node (node (lf 1138699) (lf 13423108136) (lf 1138699) (lf 1138699)) (node (lf 30240126951443) (lf 9297996768450533867548) (lf 30240126951443) (lf 30240126951443)) (node (lf 2007261) (lf 1044957718492545036) (lf 2007261) (lf 2007261)) (node (lf 114852675792889672658288700) (lf 8117414146134136815628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161436819) (lf 13087211584) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 123158724870184) (lf 66524816023605) (lf 66524816023605)) (node (lf 794719) (lf 122608163618876) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 91265371340838) (lf 3227913) (lf 3227913))) (node (node (lf 10478164998020239958028) (lf 1134986279256391696) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516143) (lf 927843783054721082) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 1099000918718709842) (lf 16577798375) (lf 16577798375)) (node (lf 3457357) (lf 97863783284786) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 1008895936393117712) (lf 108858899562566) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 1134990677303099416) (lf 2751782921) (lf 2751782921)) (node (lf 7315628045) (lf 9298167939321234718810) (lf 7315628045) (lf 7315628045)) (node (lf 13724936101522781798452) (lf 74774039101448) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 237581) (lf 927837191689322542) (lf 237581) (lf 237581)) (node (lf 4094074931) (lf 927827293198991388) (lf 4094074931) (lf 4094074931)) (node (lf 66526963769431) (lf 122606687289382) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056891) (lf 8117477196528920117260) (lf 1056891) (lf 1056891))) (node (node (lf 1482885) (lf 1080977171206242382) (lf 1482885) (lf 1482885)) (node (lf 94905178124558541550665754) (lf 1080987063388209192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958095008) (lf 1004423676336767044) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522847) (lf 828755795830571050) (lf 3522847) (lf 3522847))) (node (node (lf 8117414157133615939724) (lf 981894679593959440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 123158724870208) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 1099005867393450088) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211609) (lf 891813886658396216) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764803079) (lf 109964250251288) (lf 120952453791824) (lf 4764803079)) (node (lf 837765199679471754) (lf 963853891194765336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223439) (lf 1004410478170505224) (lf 6510223439) (lf 6510223439)) (node (lf 16577781975) (lf 747674509326467084) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 107214464286772) (lf 13892722831) (lf 13892722831)) (node (lf 1098981675520925874) (lf 95665565057064) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 138003407855819) (lf 122606955724842) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 1098955282677858316) (lf 2056431) (lf 2056431))) (node (node (lf 1253401) (lf 123156242038880) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 1135006070465888308) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 108858899685446) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 7453376411968333201450) (lf 3162419) (lf 3162419))) (node (node (lf 1269903) (lf 1008885489422041104) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 123153356161088) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 6936723444023752441864) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195235) (lf 1044936275599753272) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9740061023700435124228) (lf 107212853215260) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 1008892084880736284) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 1004403881369075724) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255135803) (lf 6936804511016068513804) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731940489) (lf 1008913531397734458) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 109963645501480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 882806688410271800) (lf 6510321693) (lf 6510321693)) (node (lf 8658034753) (lf 8560118003799113007142) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 702640709391581200) (lf 6107389979) (lf 6107389979)) (node (lf 4094074909) (lf 1008905280631341108) (lf 4094074909) (lf 4094074909)) (node (lf 893029) (lf 6376063056) (lf 893029) (lf 893029)) (node (lf 3473729) (lf 990885383758381098) (lf 3473729) (lf 3473729))) (node (node (lf 6509830169) (lf 927825091356852248) (lf 6509830169) (lf 6509830169)) (node (lf 127556839309448) (lf 1008926176720978010) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040911055) (lf 8560054936911655288840) (lf 16040911055) (lf 16040911055)) (node (lf 3195253) (lf 103359999246396) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 107758045757508) (lf 1138821)) (node (lf 30239724199943) (lf 900819991233216536) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315628107) (lf 1008919574282502222) (lf 7315628107) (lf 7315628107)) (node (lf 16443662547) (lf 882780299124572168) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476770955) (lf 119857706909736) (lf 11476770955) (lf 11476770955)) (node (lf 102816619602099) (lf 1080949679992602652) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 1004400584578973734) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067245757) (lf 882782498147827724) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12147990675) (lf 113263121031246) (lf 12147990675) (lf 12147990675)) (node (lf 35737953443865) (lf 963883575726948392) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843423) (lf 103361341546556) (lf 1843423) (lf 1843423)) (node (lf 3408145) (lf 1044926379995103270) (lf 3408145) (lf 3408145))) (node (node (lf 103914386186381) (lf 810727105817378832) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806208975238779568160) (lf 1135009369000771642) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 12818677848) (lf 16040911015) (lf 16040911015)) (node (lf 3490127) (lf 7453331383668640809016) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630585349) (lf 89620398538776) (lf 111056580640842) (lf 4630585349)) (node (lf 57727112241161) (lf 1008916277895102488) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806791) (lf 1135030259722158176) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662517) (lf 1044909887320686600) (lf 16443662517) (lf 16443662517))) (node (node (lf 702640716170477700) (lf 107214061633582) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852236853) (lf 963856090218020892) (lf 7852236853) (lf 7852236853)) (node (lf 1549304248956297302) (lf 1044957720237375526) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1007727) (lf 945832893065330700) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 981902379597906006) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393267) (lf 1135039055815114792) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 107759388057668) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 7231970447087142141994) (lf 3309861) (lf 3309861))) (node (node (lf 221199) (lf 1135017066924834832) (lf 221199) (lf 221199)) (node (lf 13490495621) (lf 963883575726948416) (lf 13490495621) (lf 13490495621)) (node (lf 128108541542600) (lf 6272523563778688778248) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473755) (lf 909828285167910968) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208302727) (lf 963877532842246168) (lf 1044956066809086032) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 8855446045267516456984) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412305) (lf 122604673957896) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926621122649) (lf 6789167508031340363788) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 13892706439) (lf 963870386754863158) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 927840484519739432) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1004406082942500914) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 7305676356389798494246) (lf 2023647) (lf 2023647))) (node (node (lf 84628054252200188107210760) (lf 1135039058432458864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 1080973873812209716) (lf 4094124085) (lf 4094124085)) (node (lf 1925315) (lf 122609103142986) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 8117477213021594533930) (lf 3359031) (lf 3359031))) (node (node (lf 1564823) (lf 900805697581842456) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 138546787582016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1024109) (lf 747672310840082440) (lf 1024109) (lf 1024109)) (node (lf 3211625) (lf 1044936275868319800) (lf 3211625) (lf 3211625)))) (node (node (node (lf 110510650499207) (lf 981891931620196380) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452175) (lf 6862999529118679597084) (lf 11745452175) (lf 11745452175)) (node (lf 16309248211) (lf 1004410478438940684) (lf 16309248211) (lf 16309248211)) (node (lf 16980598971) (lf 828739302619283468) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 1135009371618508858) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 1135009369000722472) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305051) (lf 101161445752888) (lf 15101305051) (lf 15101305051)) (node (lf 17249050865) (lf 846767995316830246) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 900805697044971536) (lf 14698127515) (lf 14698127515)) (node (lf 103916399665309) (lf 109963377115190) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443580645) (lf 127550328922192) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 828760193877082162) (lf 3178821) (lf 3178821))) (node (node (lf 10805813401) (lf 1080947480969150488) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 1080987069293920352) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695761) (lf 7231952413996934955016) (lf 62129722695761) (lf 62129722695761)) (node (lf 3252619) (lf 1098981670956695612) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 734172510832263184) (lf 1098986069003206724) (lf 1138823)) (node (lf 100617059360903) (lf 837753101628162072) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315529797) (lf 8855419057754612645974) (lf 7315529797) (lf 7315529797)) (node (lf 16846315731) (lf 891787500258377736) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 10939727912) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 1008916278163537948) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038389123694614) (lf 882796792805621798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224522429) (lf 882782500026875916) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12147990681) (lf 123158725681248) (lf 12147990681) (lf 12147990681)) (node (lf 101717107974297) (lf 1008923970718318632) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 1004413780731969604) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 1044926380263669798) (lf 3375385) (lf 3375385))) (node (node (lf 14832378013) (lf 837748699823554576) (lf 14832378013) (lf 14832378013)) (node (lf 11806492703664705568800) (lf 1135017069743407162) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 1044956066809110620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195219) (lf 8560136028093227171896) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9463472261) (lf 810737553325326360) (lf 945866979670638666) (lf 9463472261)) (node (lf 57728185999369) (lf 7896134288639582126104) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 12818677855) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443547829) (lf 1044909887589253128) (lf 16443547829) (lf 16443547829))) (node (node (lf 85771571798148) (lf 107214463828020) (lf 85771571798148) (lf 85771571798148)) (node (lf 134702591025331) (lf 9298140883638609985564) (lf 134702591025331) (lf 134702591025331)) (node (lf 1794139) (lf 1099000915765919782) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 76973062357004) (lf 909407) (lf 909407))) (node (node (lf 12282175639) (lf 117658683899990) (lf 12282175639) (lf 12282175639)) (node (lf 102816351084699) (lf 8265123225404600696878) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 1004413780866187334) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 8560136020396645777450) (lf 3309863) (lf 3309863))) (node (node (lf 778255) (lf 8855364976076177129488) (lf 778255) (lf 778255)) (node (lf 12027664488512300269574) (lf 113257751363648) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742795) (lf 7305541231908302716936) (lf 7315742795) (lf 7315742795)) (node (lf 3375457) (lf 945857082321141816) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208417415) (lf 89620399194136) (lf 134148204101712) (lf 11208417415)) (node (lf 4093992973) (lf 1134990677303558168) (lf 4093992973) (lf 4093992973)) (node (lf 7583965201) (lf 1004423672310235144) (lf 7583965201) (lf 7583965201)) (node (lf 66527500640313) (lf 7453250294686092181516) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035172900632860393480) (lf 107214598504502) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 98964099989544) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 97862910869554) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 8560054953404329705510) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805780617) (lf 6641512492847125954576) (lf 10805780617) (lf 10805780617)) (node (lf 8389107771) (lf 8265069185507607035956) (lf 8389107771) (lf 8389107771)) (node (lf 1597603) (lf 1004423676739420234) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 93464394596394) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627507527822) (lf 8264843990133075312664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 110514274869385) (lf 1080977173689270350) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584210991) (lf 6789167505832317108232) (lf 7584210991) (lf 7584210991)) (node (lf 3285391) (lf 882808886426894396) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370117) (lf 107212853674012) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959233624260750) (lf 810733702887145500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832787653) (lf 945832893937762316) (lf 14832787653) (lf 14832787653)) (node (lf 16846250171) (lf 8560117989505461846028) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237139) (lf 117658683621440) (lf 1237139) (lf 1237139)) (node (lf 35737953558569) (lf 119852807749672) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853149) (lf 122607895248952) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 882796791798988838) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 9297861653864642740240) (lf 14698111115) (lf 14698111115)) (node (lf 103916332548252) (lf 109963377573942) (lf 103916332548252) (lf 103916332548252)) (node (lf 1892455) (lf 14966161488) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 9002857882564526833714) (lf 3342661) (lf 3342661))) (node (node (lf 15100813465) (lf 783709902341521432) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173398212802) (lf 1135039060915486832) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323209296) (lf 828737104132898824) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3449251) (lf 1098981670956761148) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 89619861864464) (lf 1044942872938086468) (lf 1204363)) (node (lf 1035923583015338118) (lf 981868287690801176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315529741) (lf 1008923972329013334) (lf 7315529741) (lf 7315529741)) (node (lf 2007157) (lf 909801898767892488) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 837765199141748782) (lf 1155085) (lf 1155085)) (node (lf 8929061900174174208146) (lf 7896134290838605381660) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 999917328870719638) (lf 1004413778718703654) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345000124) (lf 891789699281633292) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1482905) (lf 138551888207996) (lf 1482905) (lf 1482905)) (node (lf 12416630936) (lf 1008926169741606952) (lf 12416630936) (lf 12416630936)) (node (lf 106390194929471084095537184) (lf 1004418178778546244) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3473693) (lf 6936804527508742930474) (lf 3473693) (lf 3473693))) (node (node (lf 12684861581) (lf 1008885487811166224) (lf 12684861581) (lf 12684861581)) (node (lf 680003) (lf 9298167921729048674362) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 1098999263142862940) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359063) (lf 882806687940509752) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 878304192119652376) (lf 1044946171472969802) (lf 13221601413)) (node (lf 102816082649227) (lf 927825094175735832) (lf 102816082649227) (lf 102816082649227)) (node (lf 999912930287337614) (lf 860288693024784392) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147447) (lf 6789149493632830849036) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 1008905283517022260) (lf 5301985295) (lf 5301985295)) (node (lf 12685090997) (lf 1080949680529866780) (lf 12685090997) (lf 12685090997)) (node (lf 104576584825608357357895706) (lf 1004411579963850794) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 76973062422540) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 1008926176385433690) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 837768494790950964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 108858027212870) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 8117450191423830261802) (lf 3457325) (lf 3457325))) (node (node (lf 1319055) (lf 8855401004873196158992) (lf 1319055) (lf 1319055)) (node (lf 127007486189767) (lf 117655797940288) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 8559919828922833928200) (lf 16846250187) (lf 16846250187)) (node (lf 3490145) (lf 101162318168120) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 89620666974236) (lf 1044956067077619804) (lf 1122313)) (node (lf 892989) (lf 85766202261532) (lf 892989) (lf 892989)) (node (lf 50033618214931) (lf 1099000913752653832) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615731) (lf 765688909715030028) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035389081661512712200) (lf 927843788759089210) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135801968418967) (lf 1008906378532012072) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369947) (lf 1004423675128807474) (lf 8389369947) (lf 8389369947)) (node (lf 8658067553) (lf 7305739406784581795878) (lf 8658067553) (lf 8658067553))) (node (node (lf 828750302635278472) (lf 7895891089861657165840) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311925) (lf 9298122882434240004148) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 111057922941002) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 1098971775352045610) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 819738698689347608) (lf 4362346525) (lf 4362346525)) (node (lf 110514207752328) (lf 1008923977697722454) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194319) (lf 7453250292487068925960) (lf 16175194319) (lf 16175194319)) (node (lf 3482023) (lf 891816087560699964) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900799099506311300) (lf 100066497314856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107552912) (lf 7600896313666168111132) (lf 16107552912) (lf 16107552912)) (node (lf 1728709) (lf 122604942458892) (lf 1728709) (lf 1728709)) (node (lf 68727329366077) (lf 7305757406889440149516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013723795) (lf 123156241842240) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 138546787123240) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218653) (lf 1099000916973879352) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326211) (lf 891803991053746214) (lf 3326211) (lf 3326211))) (node (node (lf 10478020867438799962124) (lf 963849490866176016) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138551150149788) (lf 8855401025763917086774) (lf 138551150149788) (lf 138551150149788)) (node (lf 7449927751) (lf 1004423677276291154) (lf 7449927751) (lf 7449927751)) (node (lf 3293511) (lf 909824988512075826) (lf 3293511) (lf 3293511))) (node (node (lf 1400995) (lf 900818891721572376) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 8855401038958056620110) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541480) (lf 7231970428395444469768) (lf 140753663541480) (lf 140753663541480)) (node (lf 3219847) (lf 9003056046445689634876) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p32460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143c29345258a1e1492295c50f0a5544b61d1917a96e707fc89645578aae2dca852c5132149433e10090cea1570e2c855509b83fa426a8c6c039228e04a28c5c56f0c7146260a687bb0e331fdc38c4b3b825604dc09c8b3b16ba1904166518789522d728c2c56f0b56460e2a386388f471f043d147538fee1d4a8c0c62522ff0e643ba87eaa2fb09bc049824aa2f7016c2ca83d28cd30804337866905410eae06680c9004d0e661cc83aaa2f3152400e821ea2ef141c376851e8a5313ec2944a0fa2ee283c4f282f915b9283e1878a0ea2ef28645b782fd15e145d609c9156a2e7077c1a58163030145c60bb80c103ad45be0f087c303021c8e3b68722a29f07b48a7516d8cde0cf2291c5070a4545ae2c585aea2d317742ed8558a2cf0e2c09b82e2a2cb05a40134a0d8f761fd63fb87f493bf28348b289e305f6277a8b2c31306022b6a506c31505fe0c445064831a2ca20c41898884a2cb0c541888842a2c7162c2d55161809e457e01c807aa2bb09b4124515b8ab216ac05b90d4a2b309d42fd827c95c71af4362869a94272b8c509513da27a2a441a48a84a2af144c32383c30945455651980631359454e5128349142d44fe37790d5227e15628a8c899120e0c3c42c514f8a0e1bb428f90e120e945361d285c30ab1452e01e808496e7152400e8220867f0e2419f4ae396e60c3c17c8ae296e72bf417e8b729427284c4f882f71449452600a801d00f5451e00c807aa28b0a84013823f02ea0d028a1c6bf0d4145060278220a27f164c2c786d6a27b0d541b08b8ca27719bc19f50d58dde4352507ca0f05ee286289cc7d30e131ed4384513783ea057a89ac2e9026e04fc040513383fa162c10e434187120d02898c3890cde0d02897c16d034d44b62e1809b049944ae2b085a2a25317a42f285588967123c259452d8de614b2892c4ab09522fc24fdc9fb224a3a4c2058ec2a24b27ec89284091d2d449e2b083aaa24b103c4fdceab1d4e108474642f385e627ec8928b3906262cea892c2f906022d124fdc2f3141227ec17d89fca24704e425051218822103480e47758f6a1dd288fc1bb038a057a88ec5fd0bf61b5a83cc59520f1110628780c70881446e36e86630b92137c34485f5100620143ed43958dbe0e040f68363072944663708392a22f0e8c28a851307a51d1e3fe8746a22b07d4889c0c701d9444611882271db9443e083847485970e14165510d8e0a1dc286fc38121bd442e1d1805501a20f4a884c2cf20f1441e8078421208d441680784251d61440e04883f8a20305bc0b583f8a1ff144c0a0802702d2075a87ec7610e83203c3a050fb8382074c07650f98f721c76402871ca1ef04e40af47838f061e2a05bc66b0cd21562059c0b3001e02da10fc1fd043d43d604883faa0f307f483c5005a1e640548759004a1e743cc206840b1d6d43ce81a84251d4538662df83fb07ee008433885589c1f383c713840b1c3143c62b785aaa1df19b427c86a0a1db059425f50eb8826102c747508d8a2a034484650e981220ff2873c67108de1342872d0e5202a108c75b50e58842109c74750119d6641442129010a1c7141c0f690df0a4243863b487bf8f821efa86fc1ed072d43760fa80ed0122436e01e908f004d43663338167064d435e1c4867721ab176c36b50d38a1e13f429450d180820ec2867c61b020e0a72866c5630411432e2c180490775432604b854b0a9215141278171004d431e03390c58e561c163ff87048f3f1e7c85cd0b91f61430e2168fb8a183117424550bf8cde1b5a85dc1a5016942b6377869a8f3f42fc8568f9f1f9242ec739803f04be02d40cf8f928e2f1e7c4078716a17f024485ece731f9242ee20f8fb8a1733f242028fb8a15f00dc85750b784be3f2285ac0ad0312064c0eb50b39f3e42b68568fc881cb066407280aca163095479350af81ce02c2856c4171f7142ae325814305cd42a60ab815103ad429e30c8679053d429632581430941428e01f83b0a1431c6c3e087f8a13f19b42684085811e02b2041c085001a020a84ec50f0a5942561d29094a137162c16a80570441426684b81590251425e84781d702a604a284ac5c301360fea844c0032111424e047826d04954246094801f211e03a4056508f81f203dc0eb47cf89361932399c7cf0e6542362f584408d4b14542f584448d471a8c35d86a4a1170164013506f84020af483750898c0e0a2a39cc51508811c0638087388eff1ed43bf50878d7217dc4068783901e1f623bcc7fd0f051be637c8778a10b1de43e7c7fd0f991e1e3ef87868f3704e40eb46fd8dfa1e6a002c005000215ec1dc46fb8df61f3a3bdc6fb0ef51cd63ff8734a1071ff439950818f7a1c463ef8710828304f40a08026a0ff04fc09d8026826704d40998026a0fb19b40b784d0a0f7173c0528428a0f3016c11050778eae203c400507587020e52839c2b501f60a72838c0a101ad0bbe838830705de0c0c5715071a0e22dcc1788afca0e30bd41858ada85e741c4179830d05ea2832179d07116e60bcc5125071860e0bbc1828a12a0df03ec308829ca0db06f40e281a69eef07bc09b815e9ee705ac0b783fc9edb3dcc7b682ad054a3dda7b9c2ab1ee53db67b68f73855e0a9c7b94f6d9eda0aa47cd506b97de11544d5506988a611245ea50678d861b04832c05300ae075a831c1ed0725) (ReplayFast.packedGroup 6 0xf0480851e1826e0ba28efc58b23b547761df8558a3b7013c10f51d98dbe13942e791d7a28a14828cec6f32339468e2f085fea33f162c10f51958dc241d2871c0df0de646548cd8b45232a037c3798ad714ee077c1a2919d131e028c29481f71412467c8d180630ed21c4c39090e2a32b037c3799194a1c7438c06b51d582de134a8e9c59507a147060f985268deb071c076453982ca138c33184be81bf037c36086d916d62b5c1a2853916ce114c37a91c1168a29dc0f691b116a241d426c87690ece2d8c2e687bf0fba41f429185f308d22d742548a09050201e48e8c2351c4d231626b85268a732b5c5b580df0db21bc429c866183e613f4293465f8ebe202229ccb4516da17241a288c514ee13ac38787630ece1fa43ee868b0d121abc330865f0a7217c28e7ca09239b01e488a51cb8baa2d628e4c3b307bd471e24b8b5ca38b0ef421f45f9877a110c36684a28be717e435485f296770784290470f83be470a06fcb6b15ae0d1406f8b670dd2114c3878b6d238229dc5a2838103da46dc2e691b10eca1da43b384d90ea61efc3ee8b630a4617d42fc851120fa05bc23485d50bae08cc1148b5d16b22ccc254838d01a228240f78b3b03ad47061a281e109ce46ca387c4530dd20d142e484e50e1e14840f68b448e1f1ee43de87e90fba470206fcb6b15ae1c3c06f919b14ed037e1a2919d131e0774051845701be1c443b38b4523871bac83a40dfa26a037c0318a088e1f45ec5b58b6d0b921b7456b834514ee13ac89a8a0903b646fc4c780a308ae018c06f870f0e261fa43f091c18d121abc2fa51bf83f242728dec7130ed146ee289846920f9466e27f919aa3731cfc3b351b78dda41d28dad0f9030546ce5a291b18dda46ac83a51af80f207d4223845316b22dac06385df22261ce404891ad807a02d28d5d0e10a4117de3ee85f6a353024405a51a7868a461c5a286ed061e204a8c3c44708a62d645b580c70bbe110c5a283bd230e453a8d2c76b0fc5468e26b8524a34307e4295519f861e0e3a8cec1f90a5146468c88522a33707cc29551998e361da28cbd11900fd46568bd837ea32714848c8c7bf0fc145062c59140a31f1c4438f51718dfa1dca8aec663097945460e6815ea28b1a2489fc7e90f7144d60fb909ca24f0464504512182de2d8a88cc04b009a075a876c12321d7044401347cb83721f2a38ac0db0bea1c543f150e58bbe110a871c1af0305437600b807a8b3715a48c045398abe18942cd87d70a71435619090b582320dfa849c5df0bfd42461de84a2a0e302f406e5063820e186c14f5011874a437270cc1fd227d284e100914493bf00f48484831807a42d240ac38b2269204e1c090e290234394808480f83ba41c2294c50f0a5120362889170900b104c8904803805e449a335c66b21a91ffe41891508ffb07f48ae47f793be284a3f7c38122311f7e28490ec8f83101487540e5806e03923dac3a51c311ec60ff9092872f0e041cb4269870e09a21f6c39d07d914862838520876b0e6c1da43bb87360eea166c385059909ae1c3826a8edb0e04831439387020e4a1c8c38107210e3e1c0838e88cb0e7c23243b787360eda1dcc39b077111861cf846088c70e7c23144bf8a1212fa21ac50d08691bfe3b686fe8ed71db43b547158eda1c520dcc7c103711c863e087208f131f043c4478f8f821e3a3afc7c10f611c4e3e087128e371f0438d400b8ebe002a398c75f0e611c2e3af870a8f3b1ed43ce47dd8fbe1f723a1c7df0e851cfe3ef873e8e9b1fdc3a647a18fee1e823f4c80510051eb640287ac8f0b20143c24759900a1d623a5c8050e951cf6402873c8f8f203c3e3478b901e1e2a3abc80f0ead1d3e407874e8faf1f5c3f447a98fae1ea23d9c7ef0f651e4e3f787928f4f1ffc3d347278ffa1c9a37bc7fd0ded1e563fe87948d73204435c47cb902a1ae23e4c8130d711f1e40686b88a731f2429c47c58f8e14e2393c7c50a711c963e5853883731c940dc46ff8e4e06e2005c6ff00151bde37b800a864f0e0c193432987060ca225ec5090979124e2858492892f142c24b44958a161252233c39f08cd147e283851e8a3b141c28e517d83fe45f28bbc1ed22ed45b61c4916ca13f144484f452d8a1e14b28a1c6c7228545060fe9140a247144c891514d83fe453289dc389227544262ca9108a1bf1bb486f5101874a4402881c3a52205443e30d910ea1d30e94874517b83e6434a853c201214d43661c190d8a1eb0e9487a50cb8736432a868c3a121a1428e1d090a2a1cf1444873507d89f241f213bc38d04ed111628a8444848f07fc123424b83fe092a124c1ff04910ec61d083b0899b144426643ff874a0ffa1fcc3a507f10fde1d283f6a0e70804839443f8a2a10fa21ec5150879110e28a844285cb0e2c17242e987160ba2175c38b05d50d0e1c48342867b0e2419e433b87120cea110c1fd044108760fe821c844707f4111424d83fe093214dc20105350a76100829c88eb0e9c23a421b83fa086a1e8c3a307a1129628984a48947144c25144a18a261282171c38b05c50b9e1c582e685430804150429f84020a7a127c1ff049d0f4e1d183d2879f0e8c1e743cb87460f2a1e6c3a307990fee1d283fa87fb0e941fe449d8a26127224fc513093d135628884d489a3144426844cf8a22133a269c51109a53dce1d28f728a4f)) (q (ReplayFast.packedGroup 6 0x3bc259fd0d323622d1453b83612456027c5a286ed24522dac86984d714ee077c06f923d244605840b19131167d48ae26b8b4514ee2d441b09186a453434c05d84532361448638c8765072d434e26b8a77168a077c06f8b6d06ca1b848ca87690e42434c5b59121013e48f4908816102ca2cfc5b186790682488c2778b66a447023c68380bb088e2d6413c80e10bbe092c910c5c30e71473e2c883d0a24329dc5a283652241472e0fc852ca30f341c05d844716b2461c8e7512181be173c71150d394ee2d140ef8b6d0dc20d9426b80bb08a617245b392030cc6434a683d1212396263c9108b6b0dde341c2928b66a44302ec22c8b670de214928e5d121131e02ec22a91b189f62d9a890c98f168a29dc06f8b6d06ca448405184eb01663a1a897c6f30a4944866838b6714ee2d140ef91950ed21c841b284d70146060c0b290d389de2d8a711c0a71d15341e22a80ba941341e41f240bb817646c406f8b451412039c869919b16ce341c5b586ef15ae448491486ed1c4608c44095121a36206845044d07a362434c8cd8b670176282407080ab01522d140f880df118e230c8908d0706922cfc1c4816d227603ec013912f09b22d8c288907d246a075a897c6ed1ada204c0eb813520fe1fda683c0bb236228242e68b4521a6466c5b381ed01ce037c68391f9236e2d4426c876716c61f7483e85f308fe16641f35121817646c450485cd168a434c8cd8b670dda07b4070809f09ae13e42908b630f721ef43c287dd085217d41f483eb0ba21ce45ac50d3968a037c5b68363166528265a291b11412466c5b380bb03e2037c869912f167e0d2489091f8a1a7472c504c0bb236207c45b68a0916ce48848698b6aa4432db45a2836301be4912504cb45236207b450451cb8a0246c68d88a770176472c074922124262d9a910c1e1246e2d128e5ca77014e037c8e58e82a3fb07e490951cb86c22d128d8ca7716da037c1b68b338b9e3fb23c4cb67036707e429340bb931e491c3c4919b16ce07ac5a280bb02de05b45b18b3f09b20d248d840bb968a02ec3c480df03662dac3778b3324423fb2599c7890dde2d144c7924723362d9c0f5922b04be46c20d9c789168a2ccc06f81b306922cfc3378341011e00f405851c78f421eea0d9c98f248e1e248cd8b6703d6488c599809f168a1bb42e691cb01be341c8db91b123fa1d943b384d9036602f43d087dd16c62d642fa907d0bd6110c359845d08d20ecc8e35223a48e1e248cd8b67168a1bb405d8b33013e263c0f5922304fd49361e08442a4970954799522989b248a28f3c25f1eb902ee05d8b4496671e2406f8b4501762ccc7418349167e19bc14091a78dde1a82599c0a5131d02ee923878923362d9c376898f03d6037c26b84f9236214841a487bd014a2cfc38880bb02da19bc1a080db1666090411f80bd07fa42345ac4789a48e263c06f8b6d168a07a41b191e716ce07cc3c4852b0de649145b5478996da2d144c781e906c61b84925809f21c602f45ac91a7166642341f490750ed21e2426b907aa4972db45a28363131e037c0528e82a49338941148dcca48f263c06f8a7701422d141b080b31d0549162e58feca4871eb43dc524183e6434e37990d2a47f1d7c25f523da0ea060c91dc7210ed148e605e80daa3ef47dc1cc46158c2a193291bc4e706c246c287fc0ab21fd48d683f90cea46705a40b58026a243037c26b84d9224148c60eb82db04ed1e0e3c18434a45f1eb43c646a98fb217d205dc1eb01be02ec06d870d0e221d043de85210d521b7c1348b6d047208ec59f922d82da44c2915c0df09ca13645b69229a1de2d8a913c6bd0d8a1a82912c6e106c647f28e5c0b901a2472c38a52238dde037c59991a724430d2459f866f0d4128263768a08a43f190c36b521d87d6486e2ec8434a433185436b52178bb209a2504c363072a28248d852158df61caa504ca0916bb1da43df85229413037c26b906d242a136c0dd81ef16c628242548b5d08d2134436284a0a42b037c26b84db224344840d352138de214a2908c1630696060a8cac3652329483e05d80daa41b1b3413b520b89d21b7c29051b386ca46ca904c1630cca0ca2903c6f30a551e6e289879aa40b1b84901d07524031a248ffc7e90ec547f60f480a521c547ee08a8109004d466e378919aa3f307b48d85191a32217d20d7c1af21c547de3988776a3eb1d0438651f38cce0fac25f51f1872647be8cc814ea3db41fc17451b383be13a48d951eb8cf213528f1c46909a946ce22c91b0a35f04dc17351a78176438a893c03d015d438e83a91bd01b53b568d285f48e471c8c4054e5b84c239626f2c1670cce0ca239ece5b04c23d9206fc0df23c6438c5b38345234e0dcc5a286ed03da46dc3b487bf0e7a46c429184d916c6144483e846916ba12a4893473d83da46dc3b1873d16a22cfc56b8455088e263c5ac82790bbe031c221873916660efc1e08b730476087c6f2841b083a09926f2c455131e2d448c38a0900f214046f282271da9469e8718b67068a29dc0f084e7234e46ca8c7d18f01b5469e8718b6714ee139c56b845516a2263c8d391af141147a6315869aa3c7438c5b3834516da2d140f691e323cf13948d851e582ce12fa8f1cb6d21c62d9c06f834511861154272844716a2263c5ac91870a2a177c0638a0906f2110c39c80790712) (ReplayFast.packedGroup 6 0x11246b85339a66e114c6b853378a1e144c28a8c1d17fe111c6b853358dd60e42999c6d30d8217fa2fbc5f70ecd44962878513095a4492998c7d70fa14cbe2558b5aa58b049489e523d874e443a638cc71225a318a0d7c4eb08ae028c0ee86dd06ca06bc91e50898cf205e41a047eb8ad21f943f587470eea42241cc52038dc2198c9015273895a139432d8a0d0a3d474e02d91d2a2770dc489d49d593aa49cc4eb50bf8dde42fa37ac1bb0de9271e96289c6a65b0124109532b8b164c3a994c26d043d4c9e1298de8a64b16241e753238a9a09323cec32b16e51d263ce8748a6431b342ff531f88ca001c1dd531d8ca212ba98dc66d09994c661b8824ca62f188c2e4859ea62b19442cf53138496151410f53118b860ff2987c2cf044148d62be9234a61b0b3c14e530b8d8a1af4984c6330d394c1e04c809b068149d63259274a60b0f2c1e9805107cd4c0e10482150e6b1cd439553018ad6181c104828b0e8e1ca297fc1df24794bf607a860908cd1fee3b587faa5f71fec3b58396a5f31b9c1cb52f782fa02d297ac011003e02c2979c0170161327601b8c9ca5e30044977c01f015d4bb61cc917108c94bae2858464a5d301143bf4c3f98c208941138c3ea547194c3124c618daa1b0c63092a2a5cf17bc2d052e580ce4b8e89c85a0997732ec12a8d2ca5c315ec2d052df833e02d296ec2ad04111dfe0178399221a019a392c77f0e494b6e37c876f073132861c4838b071a09246508246a5b304bc93790a1a142053296bc04700d14b562a68638a5a700d48fbd1f704114b461c4838d259f170c04d824ea42b00b415490cc995348542d04c6199523182966c3bb08ca4b2e37e877ca593292c26c8a50a58f12a461252c5895612b44de49c79382259425489c6a4a7143405f81b892b3256417d895a9963494c5ea844b135132a61c5838d226532862a28017044531866308ca91942106c6584c9d80fa325600b80ae98c3121464a8ca1083210046308c9d258700f40d091a8a58315ec1da52bf898243a295ec05107a14ade0be92b6a5470e3495152bb87b64ae601d83b0a56f19ec1be52b5824a0df2959c389071a4ab2958ca7114de0d3453c52af8ca202ea956c08f048d4aae2bd912aa55300d494152a78c1203d423252a58c4a1cb63eb872ca54717fc13e52a1809e086a942c4ab25094a7e1af87eea53b0e0c33287c6a4331d3c3b050e383d2438a4d2d219134a2f5422889a8934b116422689a4a43326ac5eb844f17dd186630c9218a53719943445299814607740c152978de6468294ac62b0c6244a2949c1c509a9486e05f921aa18b00b4118856b055a422e03490c5041104060eb810121154a460bc867909a1461e36f9186a51f03040618026a51b05ac0b4928b80e601b401351bda37a0e5a944c1630cca0c9a943c64905d540c626c83eb088e40c291cc1eb089e48e2904c36d04764822942c12f0c7a124a941c56d07314a0683f802705220b9a86dc08f03fe436a93fc63f060219625eccbf5089a2f6293ec1e102ca13748dad1b50a3d0b36180812d0c7e0b32616c5cd0b9e30b293dd27b1f9e1954830527b8ca2195c7e95279945e44968928bdea4ef172c345527582861292939c4db13b545963319164945749c45f184ad145549c625384a9146549be31e865a820b27ec4029009084a40f2080c1050202075a936d0391d7e103480d4ab789ca139c26c8ab6a4d711a424e52698226009a933c2b9235d49960f2835f0dc20c141c95263a4c6271c22389b8a4c711542258c0ea4c31b8433184df2405497e1c4816d03ad493606785df249949760b68340a443092c2f19220a4b7496c61589c9089e304a92dd25b08b21144607525b938e11344dc50d38bd6034422141318262434a92cc349047637927b6c2a323de3db292bc32923731d643b1473ba3720992134c5d7069208ec132873b0e7e1d043b382690356470a92ad0fd04d148b61b9922ca36f07b48db51e58cce4792929c44708aa2692354c16d227516ce3e386a88b6316c429d85b2a4a3420406d524f821a04740135247806e02b2922c469094148de38c814aa46b011410a522b8b820932914c6630d11263e4c78180a44713942758abaa40f00e403e51ef81f60a6a8ebc143094546c609c84a2a30f147c89f8686a2cb1b7c8eb513188d21b1426850eb874e0e9426750d38c820b2a3c8c01902511bfe37f87909a0f05cc0eb4b678e4206025acc6bb0d7e2d462698b45838e1ce259fc7230305263e390875c918f198c3ef865f0d11230e0e384d28f1311a485240df8df61dc205dc789167e2d1406f88c71186263c05d8b59018e177c2218b5107822d9c05480ab21d52d9e06381f1222641b40d38039039205ac5b540bb8f1202ec59f8b4516c6111c5b34b6d80de009a4c7c0bb0f122cfc5a28b6316ce11544c74b6b8a2a110c0eb83c122c92d8e0f99206968b2dac59f8789168a263c0f88b6308a602ea5b1c52716cd2d1659f8789017611648e08b66967f1e245a28b3f16c52d163c48b4516c714045b64b45968a1e2426b86e10b9e341c5b381ed2406198c27b8b629de347bc1cb4d0789fa1e2259fc36316892b5e01c9119004d29de88c807a8f13341c59f8789167e341c5a28a770176037c2738453088e2dac5a88b59018e177c22183c1077e0d848c3827901ce087c56b8e07044e))) (q (q (ReplayFast.packedGroup 6 0xe62638ccb5193e12e46388ca3195531c665a8c71193d328e241880308ee328c8a34cb58b324d640198c629947123c6524c718806328a401ccb70ca2329a3f6c26d06811ec62168ca28b6f112458844b989724dd411a85630a2614442db9377074e443c240847f2302117c6c182a925a516de2cc803318e212e49ba802d0ac6119c1cf880308be18142db8c9b0f621c9c394872d242a0abc3f691810a8e4dc23d8c5b526ba1ec469b45b78a261454896880308be18141cf8599006631c42b18467196a16dc39387cd1b1516de2da85b726ba327a401c39f100612246c1480389724dd411a856308ce144c28a88030ee21bec6c5912d1a924b9c69d4d8b89724dd411a856308ce32d49738ca29b07144c28a8d8a8973360c69d84b91b4e31c225ccd83097215149ae8d37080a35226c1c5150a2644b465193491932105c65a4d43833e449a3d8c5b90f6232fa62bc2551a911fb615482ad23024db4167907289731fb48c084b926da360c62b82ad08be12242438d131a8610846a44c578fda460425c936d1b06366465f8c571a26122422f865301760ae41288d029b4f16640194c579b06315c63884251a91315e6c185110a2a440c62b4d998fda46046c18c9b009e07f42cc803318e200e407d808f004e0e84689934318af34dc2008d3a8fdb360c64d804f03a21b3c14187ed05ce08823f6cd8319361664019936118e1119e2cc85770afa15ec2338c5726ea360c64d87ed2302369c154936d08be352c24483dc8fdb15dc2be857b18ae4dd425c936d1b321fb225ccd830971315e2be857b18ae460423382a90fdb1fb422f4da7854a119a62bd35100be119c151857b0afa15dc0e8850f0a26070c28885150b32315c9b6815f0292366432b8a3308be184488b912d07c6120c9648da6a22f07443678c9b05d2445c00c829c98af15ec2be85770b3200cc6388c572546117c83782cf1936097c96f52a38b3215f42bd84670aee0abc9b851818a2614549bc4d99855a119e2bd857d08ce3502614c03b19bd1cb611a82088dff1cb410444b99936013c98744678afa15ec95193770b321b043f6845f0ca24abc23386c90a2200cc63882bf024a46046cc848526b2369c34f86ff09722ad42758c28a3031944297853523014a8e2bd857d0fda117c328852f0a6a11fc9bd47ed891236642bd857d0b3200cc638937318ad119e2be857b26fa4ddc9b68599046600cc638852f0a6a4b4c6cc93590dfe122422f92a30fca1fb43ca87310412000c23384b9090a369a9bec57d0af64db46a086570a5e14d4240847f08be4dee6cc9181806a46029bcccd3225a323a9bbc5130a2a32948968d3ca54714bc29a92a2a6eb144c28a8c49225a30ea9b9c5110a2a102c88186fea55f15ec2be92af1a814dc60198c7105460ab49b692df19364dbe167831aa5bf00f42898515225a445c649801725bd4db6289851519d644b46485215846a4852638c5130a2a31c29b5d0830e0545fe313803522fd4da6047824aa6cf067c966536581ce01ea9b1c03d0d9207440e586cf01f63694837802705d2023c0ad8341033e04a2997c70b0f01422e022908a9407280c9978a049407129c2568a02a6c3056c9afc0e722c14d76288851501220ffa9adc26d04f54d66288851522054d5e04780b4a6ab0c148ccc14d23320e4a9a9c4d91851171e2e3859ea6a315f42bd8d40999318143124033999200ca62bc5130a2a15f42bd8c5699934d0c130825319914d3e07d8128851b03d4146534d885a356a9a5c0df073136362be8045045e084a019c03304c212146c6531f82b601ea966c2bf06fd43060f686ed072e43848bb4411983212a452540338066104486052c7a58e194c3288cf6a58f365432b8cfea4e3143c289851117d62fc45f1927109ba046454d50c1883a353a37fc5130a2a15f42bd8c9f225a34da21ac6ff086914ce29b8533263d36862b082350b45366628985150afa15ec6c5cc99225a344a6a0c5130a2a329c8968d409aff08d496b4d4b8072056c66fc04f0101315e65a912d1a91117e2898515196e44b46a5439d81f60a7a019cd99190e144c2888d571b4202242af8033073a349c22f8d7f074e443c66f8d8b0c0e1944154918088bf355c6cc8089190e368401990c1073b321c6d0855f08fe35fc6c586511b4e0e7428785130a2214548a3848f1a8644b49a48cab18ae011411785a30f9a1f4c37b870908be4b1c03451478a26144428a8c1907d63002019cda70002000c019802b1a4e315c23f93491afe362c6a18605091e4b326d3c5130a2a15f42bd8cab225a350a6d2c61101f60af414f4d998912363421288051a2d36366b0840d1a6135c600891469ab701242c183b89a5712b46004c87990e356c6d28d71081634aa6c1c051222d35c623f8d830912369c6d28c871ab635c436486c10a1e14446c684851b321a6c25c867d1852129c61353498a26145402883d707994d16069827a990f144428a93452206321a9a3c4870d394d166d28427084a36642428d2aa687144428a93418136170c1ff533f8c220a7a99ecbd917e14cee2298a3ca47b47fc3424a4d8a26144491e4a4986560dda4eac9d5267629242748a4ca67713742718a52a67307440e1807902bd485e05f9216a66f18d434d533389621e9c3b84d71a66635c292ac0bf0bb249526b8d3370a1e144c28a933917fa) (ReplayFast.packedGroup 6 0xb9c172813f043d506e36386cd05325056a0a82eaa83311ac25054178bb61b1c19f834104020a54125802322d150560e28342a82700f4094537b8c6a4deaa08c1fd04020b92a07c5bd26d1503636386bf06ea1a72a05c7ad0d7150262c285aa931f4a241ac8163131d501e1de93f49a6f179c69b5405802a008c05a540388de451a8ccc1e506ba4662a00c2bf0d394ffe08f80baa7fb0e9c1d1849c8c3708041d3861b0ab14fee0a084a2a7f30a0c30e53f788d6448a9fac46b09394fce23590a4a7e307dc296451d8dbe14728d5c1ed06ba46aa28ec4e50a394fbe09c9244a45f024c1254723a3e648bc90e41818cc60594343872303014fb62238a28a7d7111c5d1538786264e1a939c0a70309461e36d84e5095a079c8c386ad24e513e627c91d4a143428432d53e986560922345c5cf09d60614391868aa7cf050c17553e589ce028c75953e382b60f9a8b7d16f0a414f863728b2ca7bf12a458d53dd9d6a194c75c53db80a210fa9ccc1bb09a1362e9cc8bee8e2f07c46c5414f8e2e053a9ecc4e906ca4dfa34fc5010d3d4f5e147913aa7ab071417553d3825a49ba9e8c35b26f946ae27391aaa79f1bb48d5d1ab0ed94f36609844718554f2e31e8494a7931ba429153c789e2134a9e2c7ef23fe48a289cc04722724b829e1c33703ad4f062568baa8c6f0eb431b8574a77f040c0eb53bd806a00c474b53bb82860ba29dcc03504114ede00c807ca76b00b40188dc0a1030dcc35040d9a1020362996c58326594ece0de84a2a763040c9cd53af83be0d943f753ad8f5a1d8a59fc165167e48a20c2c1850352061a984c6c70d7e4c22905c479214944fe274920b227e499a9d5d39f00b617ac89253a9985629542548c229307260c4be93a7889a26029d2c31514454e3602b822095c327bc57d82f915c147c60f291f0978b02349c64bb5978a111c5da53a389522f829d0c17906854e7e02d821ea717015c9c5539d8afa36344e2c7330b410b3637381e5059926de4db844713894dee36386bf26f54e6e196829ea73312b45fa414d8e320532401c4ad10054e5e36d86210cb54e56007801701014e4e027804d05d54e4637281e7095a148a64ac00d19294e3e2239386a71b063c05652ef807a4bba9c5c2d504414df60f6937ca43302340c780b4859b0b3490c8392a7130cc4126538783ca4e1a8c4d1890a454e1e256937ca70b03ec14e5383834a02ca9c0d08f02514dfe8bb90e10ed94df63768b5d0ed944e689c8066a6f713ec34d505d8ca64172977c19f25de04a29bcc3d900a24c929bbca0d0a454dce04780b0a6d74dac03353718b9e2cba9b6c051079d4d8e57f836d14bd4d863408e34a6bb005c1254ca38dc2328a96cc4ab25b14c062b092d2a5cf1574973527785524c028b2c4db22c9499e36e9276a4a70c5c9334da78206369a396c5630e5942fe1c490be870f0e1c929521d817e48728f9c16723e54d461b0870ea46b08bc91a528986b24a228cac1df2329482e0f0920aa69707dc87b476d8dda1db283ec0c721c932be288907c8a6714cc6575349840207fc994c37925db0dfc96fc16d06854aee01f91a8a55f15a41cc52ab819610fa8ebc64b23ad4a9e2c285870dad4a8e2c59328a4fb15c495d52718ae2428a908c4f7242149be31f82caa47f13cc5b1521188d2451e0b784d0a2571b34363861d22d144962c683cea22f01540eb510f83e2030c0eb42138afa084a6d3c1cb0392366630c829e9b17145406381d6909f07940a6484d909a213c2ac4c65894e319249bc9370952251a6bfc1ed03ca29426a4c285056134de2f1855890271bb44094d278b961b742fa4d07813213141fe4cf1811e0932676c6bf0d8e1a6a65ac1f5101a4a2c655c5111a0d328e26f86632452498440481a9247d323e0f0818098f3077c9084c6785f60be45284c658dca49ba62ec7c30ed6437a5f1cd9d083e35b22cfc4890a2214542cc8c8f0066167c63f8d9308162f668818d528b3f2f8c2cc84810066323c2b084b90b3e319463c860901ea123c3e9c03525d9167e5f18599090212e464783b307ba167c25c853317b2352c2b0803507321dbc3bb87950e1635fc6288c3d091e4a9a2cfc561097214cc633912517b2352c2cf87d30eea00d41cc459f8ac2119c955859f18ba17bc11a8c4e98cf051c25c8533076616649af83e297c716640198c8f0a6641bc1678be3195615842338c67006a08cc32b8ca29957323c299906f059e4d646558cfd081633b2655c599191e00cc5f186570ac2119c01a823319474d2c8954be398fe364c9ac840b1aa52f665ec8d93082e35a25ecc6d30d82143c28985150b3217fc651865717c62fc45ec848f1ac9328e36986c10b3217fc2898cf319fa33c424785ef17c1323e69184b90a660ecc2cc803318de120468f848f090e349c6518c8f07c5328e287851317be146468d4c8fa6be348c289815b19d2195c1198b1a98e3184431c4c63833e452a62ec23518b92446136832b23b6151412448038dca49f23d8c2c1064114ce65384b90b3231c42998c990a2614540198c6308fe4d646528c9f091e1ec45e8453398e212e423385990ac200d40198c630a66329423d84811956200c93845338736144c247891112260e643b786f90f2a14cc1dd87270086011c3028609187632dc64782bd26c531c625c83b30b3231c41ee40018002)) (q (ReplayFast.packedGroup 6 0x7b48a791b70ed213d423594511509243655f8ed71b9518b62ef86c70d7e1a74984862d28ea38649248917267a243422389149c331b5436386d30d9a45e470c5475910e222499e542ba33a0e3a9f6cb0b15e22984a528ae6a67b1b1c35f869d261241a6316916896ff1b1c9f6469f8696528a2fbce21044e3c1a1c7c27d04ea17ac9bd809f0d8e1afc2e886cd0b6218d434f869d0d3650aca1b834509ae13d4892838f24a646c45bf90690bee45de5858b07094e2c0a834c5b122ee41a4924438f89ae1a7c2e886cd071e4d4ca3a45f7a49217dca28933c9b9b53341188dcca99b3b841138df4a2ef2c242e69176a9970c7c15993e696ff2dfc5d454c98bc643a4a335249a98a49226e6c2251b9917de5d38bf117de2a5c2ce85f697af111c5eb54c796162c1c25689e4a98709d413e517795e22c24580844929261f843f187bf0ed645dc9a88b072336298276bc235044e3b5a6e5d249298608a46e584011b91531611a82271e11530e70884011c3936be12a8dae94230bec50854c1a97252fe12a8e3ca97b094c7b45327a64e3702a5dc045218d1cf612a873ca9730114a5bc567218f00b48638208a96b3d0c1288fdaa96704cc0af54b184a23fd29dfc201277d52be02380451e0152b62b3820880d700b403554ab84aa3b5a5c4cb89151952a612a8dd6a81709547904eff808e011477f4b7f87022fd45bf8bd717d2502c5c954558c6615d25cfcb9f28a9529e2298ba68bef41a437585f70e1d2e261aa8b88a94b1b9ca51c16325fd50ae36386bf06e250aa5b8c30116e152867df94619cf2101c7da50a1860242828c8c6e923215156a3094549d130984744549f9d16094c79c549d9d6e3fb412b8f5ca9371afc8df549986c20d2454154978026008405a5353a6a62eaaa3acbab174e28645d486e503ce464622985cd23214fb635f942aa6ef41a45f7438f973e0e3c3b487bf0e4251d4376914f23f24ddc25693eca8eb2a5c63c8b90a6a751d450c438f973e0e3c3739074939f07940ef89ce919b23349a94c8f82ca13746475495885a243aa3cc6eb072d2336a3c83131199524e37585f48d3f0dd436386bf0d3d5246172814496bb2d7486f548f8dd24642a3ac4ad174d43860f685238dda148c87091b695030d841a48a80a8d31bac2f84b838dd617c48d291c2957f2cd411d8b9094f706f40e680ec871f2e7c1c782ed14f644ec89e91b7238630aa53dca7b17060d848db438f871e0e5c3758abea4b32e445f3925916692afe1b08abe98cf0e8c1d083de973f51840f281df13ad2e765ce834d06ca2a025cecb9f06962af253dca7b05f22762553c1e503be2762542c75f0e422e745538a8523e62ad25cecb9d03052e0e6338b82a79b05cca3453778a42114c9e65353a8ea21624fdc1f70d7e42724d1c6e5094e4ddc63245bd86a6268a127c6d50da616f412793530126075a402c4f50d3504164fd8105100a109c211900ca72f1fec9cb519987d63a8a4c4c9a306d626224cbc049042925ae255919886a725ac4b68359132d0d461a88353152552369fd8a2a92d70d341b2896aa917112c60654899f7a19447e054879f7241343299048a71f0c4c9c7548583da148a9dfd3bf004d46ae37691aa81b30364290548389e21a6aa1dd43b29062684186895aa9070c141838964a87702ec4c4831312ad4ece91d946c932b0a3ca1d833e93274ecc84e407d806e01f24acc99512b20c4c1808992932b26844b282f9132926464c8835f06ca25a24c8c97706ba2642a40c1bb0a5551fe1e4805ca8fb1c840c254078d9a501c69b49c7828e271aa3dc3c100b947a636386bf23d111ae366849d27fa11aa48bc917088e243a9f6d3ed145d51e646682fb107951de142898ea8eb241c17c88d6a7371b5436986cd05d6075c9df939aa8e705b4a38c2b5067d4efe36a86d301fe4efaa2fc6eb07254d4e04b945ea4474d4c911546f895a2452a36c6e707254ea65468b8906b22f22911d223185d4d4e91193529f130a9c7c44f759eea0aa47f74a45a75251b45228a4ea8db12b42558c1c948b129c522546b8b1a0f4aa34c47109a9519e063843ea8cb11245515463818601725bfc63d0c7e2dfaa30c1ed03c2079c4e6545f8b7a093aa2ed1d71455516e2c683caa8b3030c09f805ca4f32f345478359171528ae5159278a7f74ff49fd5457868e0d741af8a86a8ab28840ed8a8ca33304bc8cc5453923a245c2538912830f0d74a11923b030d5146253844717a12ed65da845308922eca5cec16502c62e72a27c63119d951362dd83faa8171b9ca05544b811a022c0eb497d88aa111c4be5449807e02b2a23c055079d51162de824aa887025c0eb544197ea129c5f0543f8216009aa1ec189016944ee147913b287707141735439874e0e842455437801a005c05a54358b9e41629f5d3eb174d50ce480844711e9186e0a1861b05d5505e2ed824904960dc404b9416a863071c1a1537f862612b4273937e89ff13fc94b542f802e0f3a235c46b22d150b62de82488f471e8c3b4503588920fac81a540389ee500a0a6c12d029923364218301119950ae31a869ca85317942f486cd074e186c89481fd05d5509e149941ca84b16142d6542383be0d741c9540b8a1a47cc333940aa14304b431f90a0a8430c1405d469f8c6a1a7aa0fc6d50d8e1b4c36691691c3207fc1009414a83b) (q (ReplayFast.packedGroup 6 0xecc7b990e903ae32bc095845d0c26040424b864d05b204dca6d8dcd10ae11ac20b8ef8aa0b1bbc33586d70cda43a2a7dc6cb0342067c3504f6f9ede0aa47e54497910622041a48883111a22448db87a3092d126624c805907a1538e1b7925ca9bb164436b5491822a04241c683ab03ae05ac8fd545583fa09da906d20d05d5015602a83cca85307a483a40dba37a036aa13d42716820d8c5a9542786b60da45d6541980fe012c0288442a82f0f4402a8738a807014403f5401860a0be498153f78b7e0fda9fac4a3138d4f4e36386bb0bfd4f1e2d285a7016d486e31a86a28f1f04dc1904745a42e486c3c78744a77749548db459f8b3e321a76ac6eb1daa0e4252ec34d14b94ea652f8aff06b22b92560c34d15812e765ce93a8a73f190ca0c537b8cda4f1a984c30127a54c1632193f48a5307dc29452af805e4aba396c02d0e5948c6338940289f319b427c515b8c864fda85cc64b27752dfe2ca939e8d530dcc35441018746040221ac50d086916161c69230871f047ca008585071e1b349ca94f316fe00ec040804f00a220549fd87f726f61e7a5bfc38f0b0a4e545bf8e6d289a4012736c5eb0bbe09f25b7d4e30da71b4c17f831116dd1b4e5bb82f7175516161c7858507b60e84a00806f00f21b3436987f7282241a417282931cda18dc8b44e6d84fa18dca8246d396fe16141c794010d7e46fc03c83db0d8e1afc36985df0bc218dc31a869b09ea53fca0b94a11cb61ffe20f84051cd91b4e1eb83db0d8e1afc366827d29ba17ac31a869b08ee13d424e94ff2172541c52245858d9a50041c7807929f61fdca0887ff00de1b5436993050b0a456c1c7940100f253ec3fb806f0ffe4c141ec91d716fe01d436694112502030436a86d32612401404c80eb22b252440eb4ef9844a3be2982c6cd28aa4c149dd90ab214a050c99e82932851456ea04915b0bc2509a982c6cd28220f74a2a858d260a17aca138d36a9f750045bf950aa00b40143e0d4fb082e1f02770cfbd04523b82a85d50b2a1b543420b841f1cd1543673784251f39542e7df8fa5083239e2a84c6e50a3d541e72d94d70bde53f2a82c6cd0fee1ffca0882e5052644a2a48c6d50da61b3415c908f29213bae1148eeaaa07108c20a8e6eaa03004400c8080926f09547a54857a9ce24dc42b54e7a9ce214c2558930a9cf12b4253884ca93f53e4a4f4e5b9cb6539c1298eb6a6f74dec5154e8d88a6112449147c18f82107c7464e5384c2095472954f984be53e2a7fc5bb07ed53f613082551cb952f6a5e8ec4a9f753ec2038419201953ee74b84011d5553e613082551ca153de2f78e88a9eb2c242298b068c37186c85254f38026006c040512580a24492a78cb29162e12ac4f654ef9d6240bc206900ea9db0ef48eb54eb8956303a777cff304523bbaa67ceed04523faaa66c04f26794eae36386cd094a4cde0e284d0a277533c2dbc4530b6d2dfe073838f871e2dfc53d9401226e472c36685fb0bc2177415180d3266e44ec17487f71ba6531c7718fc9121a37da89dc6cd2756163c8eb913b145650b439ec73d29994cde99b8b7f0bf612141f354018d8e1afc1619400a9d30c4452854e79cb63d72789c1f9222537466e88235044e3c4aa72c1e72325163e2c7821ca3271ba48c985f4a9c72bc458582fb15b953865788b0b062627929efd3df13e2129c4f453df895a4f7a719ce3328f1537e12a8f2aa9b3453c59453378d8e1afc99b4e5b84aa396aa5fd4bf1b5d530e5788813160d530612e8e5ea947158c02390c696ff53645bf838f01a61b34a6194dd29460a8ca608dcd29be09846d854df921a107c71f54c1854653046d754d9a9b25376138827ca9b7536c11882251ba9536e6fe82271dd153665bf838f2986535c366838f2945535e73c82531e5952fe13094bea9ab38bc1148dcea9830984a604daf84c236baa5fc227297d534e78582271c4d53461298ed8a99f2c4c2238b26a99b3d941298ebe9713107c2028ea496ff0e3ca6186cd17122dfaa5dd4bb1e2e089c71b54bb846a08a46ea4b8994f60acc13e82eb018a51d418f4a8195022e22a5cc36114d1529657c836114cd528e53d827d05d203143fb947583ea03b28e1d1c31c674694a494dd19ba208a47194e4b844e392aa28c31f1ba550ae022936a9c3336b41148dbe8c6720bc44684a911210e3e1c78633285618d470c542b8d8e1b3436a86d3223a0f9aa06c69d09061a82319c6350c66386635f86c7090a1a6a6fdc56320c118ce319940907ce0e3a6e9d40d1bf608cc1128dd29bf738646fd540d846208d41138ee6a80b383c20084171c3d4fb62b185670ada407a9f5c4011e094cf62c7821ea0d3163c13a821e9c3308a46e24633871e0eb429e863304fa17ac87a80e929864c24a06855b071e034c36683df286e51ac15f93bb21ee1fdc70c8df31bea10046f74e198546371c7708ee9082e3b726e5cee904aa3b226e3c2272975189e3038626957f0ba43fb4a858c0a189a48bc9171c1208a46e34917844e08d4779490d844e52e2316cb0908922c02235cdf7044e3b8a1c7c6d50d8e1b4c366838f223a09e4a15862d06ea525ca02846b0c6641a2235c6bf0d8e1a6c242942b071e177c36386cd0daa1b4c88e82790bba18b41ba9437043e027c1a283710d7e1a6c26b93ed24924fac89294970bb643d4a078575121a) (ReplayFast.packedGroup 6 0x26cc39c8b7987de24542ac49b3838e10e426a4497893e12740e686cd0885088e2838509092e24f42868c050a16305449f82230f5626cc62d9407237a127a4d9c4970a12141c5f3461783e2444a24bcc77092e128e28585091836128c5dd86610c2e2de224bcc7704461ac42868509035a1aac24b84a1224606f4293909d09ae1bcc27e89b317622a8451c8c091816301c18983650b92305e90083929367125c11184a1037a4274379849d095e1eac28483bd078e2e042d48da31366428c95c8f12936712bc20b8d28892f088c35e909d037a127c0fb852509ae45ec8df86470d9a31dc3d5850913660ef424b8b809367143428481b1035a1aac5d88aa1136628e46048c0b06260d9494c8aaba4760e4a23ad4fb0ab1088e284850b044611d45558c7718352aae111850b0a1211d45dd84af1a661adc0d684a30de6305c3308aab06ca325c33e8b82992f142c23a85090446128c5dd8b798a1614243308aab06ca1bcc60b86b1035a172490244a38a1614245dd8525237e45ec26b89bb15560d94251871d0ec64652251c1b1253111d664b87ab044611d425183bd0a1a14245bc8c0b18ef1bc497d4bfb97061da433e8b6696f3143464b87ab044611d425183bd0a1219845508bb106ca2de40fc89b303621aac05184eb25fd2de628683bd0a1219845508bb10d6206b4293852d2426135c6038c0b0b9231da251c4a30a4e14b423b85ab07b9128e330850d0a1206c40d681bd037e07e40fb84a30d7a1b3429292fb0886135c6058bb1181228e455089b306ca0c4c9d9929888eb47ac84e86bf0a5a1434284921308ea455c1e19175039a050c2218b791762302c51c8c0705f20c7c2e48cfa88eb151c2a2850d0a12142c5fd8475077e007c1fe843ca3d71434284850b037a06fc8ab8bfb077e179c2214c978446325c25787ab0a1a142428591eb0d7e1bcc3788bdd17a62fa45f684430b920f1c2d48da2a3d7088c29291bf22f64bec26b8cb38a1206c43558ba517da2a544d3836501464bfa5c0cb8117d1325e0df909d0de62cde2868509166e2f4c0638b8188ae269a59bc50917d1088e284850717ce141c284893d0a1a30142858c15074e1eac62d91d721a62e0459b846d280e10f422181cd012a033ca8f802704460ebc58f820d192e105c6595171839a1292461c43d087e1b1c4614b45899a133c3638b44a0e705e48f54d9789aa071c21f4d918de236426accd59080234a26c8c4f129024dea6c4c6710cea15626aac5df0e713496a9a8d249a8f26f422b8c1c9a43031c2214d1d808e54c496583b699c3142c2838bde99131b3421b84a4990310646444c7d8b0e190c2ac47a584da2dfa257cd330f4a105c67084af090a106c64044af8a16141c6908d1d0ca231f42574ce18f4a105c20d847f08f63492642c0cf004d32066c48d7d2a7a31f6a96953098ef0d9490247a59b2234cc28585070ca212bc63b87a50f2a54c423f8d8498ef34bc699855f18ee00d48b84c77882a361423d8d9a98b71434284850b0a0e30541de8c048f574afc6998c8518ee1eac24284050836355412f8d0d033e4aea3e8c05107ae02023d5cc770a7e156c6c8803f0ca254f43d287ab0f521be439887d12582351c62d802d046a485496e85a319c233ec2be9073059e32ca62dcc5b01ce365a63bd2c3191231f43ca953118ee11dc20d8c8098fb142c28387a5263a31f2961c41f083a12146cd4d9787ae500a642d2bf0ae2368c6cb841f1909365e95f85711b464b0c20d81a11b2d4b0e95f803f0ae2368c05a8091080a356295fd2bf2a7634bc20f840518da4b0c68a52dd84664b72a9ec50b0a0e4c72a9dd2bf1a4a54e620d8d2eaa6f02440585535882e366aa99c1a1224d0a2630382a905114afe69984170ab600d48b884150832100495f5171873245c4a9852bf8a7a366c6448d5f257e3612a98c6050a12142c230552f8122009aa96c7950f4954ae04580910e714b06286850b258136a607e80269b3f1bcc8494d339b3e54ac2428d329b3f367c20d8da8aa57105c6d453c9844e4ba2145c6090515471e0369136892b4f248e38494aa531ba429053cf83da4f3a967d42d259e1ce2988c09b2621548602d9520aa4f07dc293552586ea1a8aa91c013004202c2832d065044554862ca83ceaa3f191c251522b866648aaa8ec5450a7a16ba30bc4eb09be2aaa309c6170c261b5a83bc58b04410ca683b8328aa37183430586d6aa3307741b680a10305545e3378342aa2b19dc2e18340aa2707a4a88c36320e9543e08881230755290e499893100c6493c5214cf783d20d2483a4cf599ee33d40eb5507825e0c4c37681ed2a0b0e5c3b28719109d4f2e357868481bb07a406e52fb89f61492848c3bd212246f60e6844281bb46f406e4ef9825e12ac9e54c658dca0c1c97d8c6496d70ef486946cb8626437a16cc5df0dde17fc063907d16d6014416c83a30bbe1ce428a86ef0b121b2c77c54fb80420ff277cc039010242a494685511ee51b2e3658ef90d36068c34e4ef98ade16ba5b5c2d9018e177c39c907d0a2a07c40768b6b0a2a177ca8286ef29f52dae368859116d63dcc87481d7093232ba5b5c6ef0a7a125e2d785fe85b3031c83e83a30bbe1ce428a86ef09fe07c41de83bf0bfe169c1ec83d504f22dfc07680a90156488491694fb2a0a0b642a685510c9a41fc5b542d98c76))))) (q (q (q (ReplayFast.packedGroup 6 0x13241f783a5101215642b987aa9013004c2a183b10f55129630784d1038a0724644951a83a7245401485090a16141c60a8933126220242528c210c5619b43188d3716a20fbc2ac898f0a0e142c48a8933126200a42528c210c6218ac2848c15101219b469b8b5107de156428281c703a610e426892a719c211f41ee44a5922a142c28388090a12305401484a5168a11f411144a5922a141c2858809094a26f460e85c912e224c44998509182a00a428283ef086e1eac61b85732a3615624dec5070a16307422b89bd018e17242848c150052110c36387ab1b3611f42759147155925c6283850b0bce115c5ef89bd077e3482252c9150a0e142c2848c15005225c455681250949263e4c78442894b177c25292310cf618e24b8c80906da25c44e0d2b709d634324c7c3bf17bd25c6283850b005224542848c15101224d694888c388fa1eaa404c9150a0e142c2848c1509ea13dc6108aad06da00a448a85070a16142460a84f509ee2ab4610848309ae187c35881b1035a1aac34388090e42230c0c149158a4a24542778c770945245648a80d30a4a135c84e917b037a06fc2fc84ef18ee32ca48ac5250052142423c84ef092e46fc1de89a69187107c20c8d2e8ff705e433c833e830f0c140c344c78b124af2252c56f0bfd0e5e1cb83c78ff6196214ac1d3039a141436b84a507460f1c21c83bd0a0e245414a8d88894b1294263843c8f57190c69246718a0a190c33886d709863492338cc35082e30da321c4152a7113262f383c708850e4e20b85ef1a510a5601485730447190c6af84011a5d00a61118029052a0e4c01482230d7a1322321c405082e3452264c4ef248a06f429344af8d7e1af4848446f8a8e152c1e38642872700a4111850b072611bc3798c2308ae2704239c1f909de149a237c029052a088a1c9c029044612bc69986b70a1a06c40d686ab0a1611bc5d784ef18ee549c29291c1180628dc3798a9f06262ffc1b28bfb072511be237802904461eac2778c77287214948e0852716b21bcc0dd81bf03f20fbc87384430a1611cc22b8be1126a4772239c50b138626fc4b885c909d6366a237c02904461afc14ac4ef0a4900a646182950052088c3d58d330a16141c237847307460ef41e083bf1262362424589b309ae13d427b8c21155a13241f88c1f0c422d6c09392688993142c2838931035a41cc39c8b9b0d9a34dc9fc898e88e711bc14a822308e60fc4955447384461eac014829511860f7c283850b092e24cc49884c90ce200e4239844321ca1b3460e861d08ae03ec5b689bc88e700e42858507126224cc23944c9807234dc21e844307e211ce06380cf249e01ea237c8c3052a00a411187ab0a0a142c28383a708e60f7c234893108e211bc69b843d08860fc426481bf03a62b5a239c3a711860a540148223095e1eac2858507077a0f041df893108de34dc2ac83ef0e72031c06584731ab20f6458b8a431896100462248c3852a00a411187ab0a16141c1d08c5311860ef41e0893108e211bc1d780271a6e0fc4065873891870e84285850708d224c4238846f075e11dc69b88c308860fc46424c53852a00a411184af0f5634cc286850b192e32b41ea8d4518a635ec68e8d3e9a8b34cc6a287972a6212146be841b1b0935162858507052a00a43d584af044634cc64b8cad07aa125c3d384b11a8a179c2c385a5088630740e680c708ae4fd26a2c50b0a0e24c41ea83a11b12365c1d7850b0a0e24c41d083ef07e215646a2924d0b553516285850712620e840138173090a439a656c3a10a16141c1f283bd07820efc4988d89090a01045a284d107e22fca64bc50d0a160f5c1ed90d31a8a3604a9887970ef60ed4865857723b632b2239c50b0a0e209c4de83bd08e6190a14ac02904461eac286850b0a0e2ff44918925052a325c23483af17760f0c6c484850999325e14a850d0a0e2494491850b17fa00a411187ab08d20ebc5dd83c50786362424284d101322fce0b98026852b2fcc28585070a1a2ff401482230f5634cc1f383df0b120f1414a4c1b88ae303214ac5070a1a248c4928d890a162ff40d6878908d2122c9088b7b09ae13d45518c11052a41cc26a93cd173205dc013898f07eb049c1428b56852b143428384f51822248c4928d890a162ff49088aa309ae1e245bd81ad212a131414a83fb0a9a0fd4008812716ae0a741a1947717310fd62868507124a248c013811316ae188460742958a0e143449189251b12142c5fe9211154611a40d6800f003e0fd42ac8c7d22b618740948283052a263c5cc4bf38a1a141c49289230a162ff40148223095e1eac5f9803917760f6469484171b452fce2868507124a248c2858bfd07ae00ec5ddc469260a49ac24f86c50c8e07140a0855907ea1352014c50d0a0e2f54111802908d23382321cd37087a110c1f781cd2a3e1562014c50b0a0e2f7c111849700521b34363843725261282014c497078e0e8c11187ab0c86073439c80290986362400983b1091500a61118643039a1ce41f8813d092e0f241d184af0f5634cc5dd8d812a621bf43b990d1095e34cc2838d29122a15a41cc8029004d2eee24b8643093614140e786d70446073439c83f1027a0f241e383a30f5634cc2838bbb004e16a43778bf117e618840938b4c9777141c48a4643892e0f1c1d182230f56141c25086c50c86) (ReplayFast.packedGroup 6 0x95463d92b319892cde2a3853f0b5d2a8e289921e953f18641504a55814e4bfa521c273043d28e624d83d2945b0244a4d844093871734a4949c1807236a24dec9bd149e112451d49bd888e4cea4d9c1c5067d263e370816509c64bfa4b8c64505d20bac1498320897f148492184be926b0d2c387816324ad24c610e821b0a8a4d7248ac2470126510a461c31121bd1fce3f98ec71d32105c75c4809856a0c82403c1e522411fe620e841b1d2d0a2e07a828a8fe71fcc20c842520ad1fce810841f202d1fc63f88419084a414a3f8d01f083e404a3d5c2511cbd0fd620b83f48e9f4ff425081d701fa4a3a38dd105083e105c74846ff86224e9235aca55061e2f2a358d0530d0f101c81f46838d062e2481784131d611a0e8258ebf080e40e2338c30f14ad190e2e685cf186118be2a2853d0b55183e2a485410b5517a62a585430b5514960ff945489ab429483c44c9a3ae2dfc85c429185220b8a252c5710b120f542d744979ca63d0c1298e9688df11bc63592b3197511be1308d2c88770e241c582b505350fd61d48811083210547614339826e0e2c36b833923c10f2e09b838b0c9642e436b833985d60c5c19c8da6872f0e5c6b693591aae10146ce43bf88b22c421cbcbe319050e4e2b586ff15090a56229952884471b842e593cb1da9074e1c685e90dad05de0f091b482e70aec855414b8b120f2a014c14b005205dc0e984a50a4e06ec23e817283a700a40bb8483052905de0bb81d30446440c1c942958a1a074c284814b176200a430f86b1035a1aaca9391c10a4a28e455086f30de230246038397181506c627991c082ef052c27787aa82e7134435d85248297074c014850d0a16141c5fe860f08762a8c0a58295078a0f0c0b985990a1a14242838c05124a248c6c4850b17fa187c0d881ad0d5611a48528b7b02ee28ec1fa862f0c564e7c5ab8c11181e07141b5927f21ce1fe426b8b6682ef11a44928923077e05dc92743f58a0e143449189250a162ff42848c0508d242945bd85990c3e1ac43558c0f24fe1fc43f9874f0fd24c24141846f02f206d41fa8b9888df24944918d8909aa13448a684d709ea0d0c6088b9906b21a1a1dfc48709a10e4e1df8c811a5d05ce30781d30a1a14242838c05124a248c2858bfd02960a541e18d89078a00a4234839307ce05cc51d912300f21af436689b50bfe306a1c9c483075e13440dac17717e505ce28585070a1a074c5fe82950a1230140a583c5124a248c1f381b502ee05cc01c8026836b142c283850d03a62ff414a8509180a06d492286cd0d7a4e7c23490a516f611bc30789251246052c1e18d8908762a8c01484d109aa13d48a68c110c7217fc24b82c1181a42241c984c8836b141c28681d30a162ff414a8509180a11a48528b7b08de183c492892302960f0c6c483c50052187c35881ad036a1aac0e2813d09a2135426b848309ea0f9c608805f09460efc3419237100d13265cc83591a1d128e01b952e892f339c20b8cfa8297143428381d317aa141c0e9850d0c1e2494491850b17fa1424602814b075e2eea0a5c50703a6143430789251246142c5fe8509180a0f7c0a580771775052e0e9850d0a0e0f741ef805f0a162ff48eb8b7b0b3200a430f81ad036a1aac51d846f181e49fc3fc871b029511be17e8b10877f107c1df443b83a614342848507180a13dc01484890f550efe20b8c6c852b074c286850717a9074e30781d30d7a0efc9fe843b08de12bc25182950d7e1aec283846916f2125a1dfc50b0a0e128c3078931126610ec14a81d3077e2d641f7855912e2307437781d3077e10ec35d80290992230c8a344c980520efc21d893509910efe307850b0946141c498893308760a540e986bf0d7600a42418479092e0fbc2ac8bdf0946074c35f850b0a0e0efc22183dd018e16946a3460f805215cc24387aa8993141c2518b9d0a162ab44e08c20872f0c4c1b28397247a51b2251c43b03a61aec01484ef0a4e06ec46184d08877074c284843b0992183c37884a30d7a19c42578a2d06262e92307c5070a12074c5f385090a0e142c2578c148993074c284850b0a0e132460a84af17cd132626481d30de2128a264c1d30de6142426484af17d113260e986f1087600a430f86b10a1206b435584af174a2fb426485730ade0e5c6978da30b3a4c041af86430c1d0e5e014861f0d6a06b435585ef072d1326014829503a61bc421d8639054614242578bed0de62cdc5c085c9099207e42d485271b46120c2ce93011a5d19c6a93847b224510ee21d85090a16306221dc1d30a1212bc5f5429583a60a5437886710876128a307c68723fe51b221dc1d3052a19c4014860f0d7e1af425090a5224606f40e685270e721534014862f09060c7417990e92a1a33ea14ac6710052183c0e986bf0d7a14242858507182a10ec14a46718052183c0e986bb094a4a4426891470376071429380290c5618bc2858507273e30845568b5b09d60dac1bd8d0c894b121c0144497887a26cc39c4295a2e2110a0e9c029090e074c48a85090a0e0a5421d81d30052230c24b443b877a2f9a14ac1d3052a11a45a2429583a6245425281c7087644c414a44a587de074c01484c9094a1b14363860d08860ef440480130a860ec43384809874a00a42ac85730ce112960e984a5077a110c23493aa894b141401481d3094a)) (q (ReplayFast.packedGroup 6 0x2472423c8470edb1db430748f9a33621ba46ec8dd0aa615042a78549109a12b449c48f590aa12ac4a448dd894e12a442c484b924a24ac42548b987460e9c7d3848f1f6d1db69f8876c91130d944c747db911206843ed4825904a113c49048a38b3a421a3b6c3a10746472c3b6488987420e94802486780f2319a3b6d14907bd14a63b693af284625244a986d90a51208637083908f7b46e494447b783961b5a3d6c56d27711e3695293b88b5b05b419d4557a4da155c80384131d21155e20584251d49124614782e505c61b144d9446b98ce11ac2ab84910b5a150463385490b5d16b62d68889044e3c3a2d6c2351111124663388890b5a5352235cc67111211ac24885ad046638ba2d6c3a51c360e8c70a8c670a8215242d6887b292a3882248c3a31c2a319c1d39275122638ac248878d1bee0c5c0f98847123a07943738ef088d7319c1d183a724ea244c3c687ad08d60c5c0f98847123a079409786e72a0911ae63387ad11120e8c1d28fb11f5211ac8bc8cb32186243a3d6c23111111e3663388b9040622223c5c2ad17a91c8e154859a8e1b160c4cb46a789b21c8a279c501206107ce27981f307460e94a3341f383e6242c35388fd09ea1eba353c70d286623d448081f31216007445184d907d64874391878d0f1623743d687b70d4e219c91682390e891a9e3ef86a717111c360f9890b23fa13ce00e827f09e623e448088210f7a07ac00e88a3074a0e9c052920f19121c3411d878b11ba487465d48f991f207cc27d890a91f320840f9890b0f5e23f443d88f911ea24042258ce68f7b1164227890509e721ec47a41f38b9e13cc48281f30f7a21eca1947bd83e6240427989051286219c3de8c9711fa23e61d2887b206223d23dec1f3120213942798905003a228c3de88f9013e21ec47a921d07d61e343c2842891f307cc48083a1074a53bc47c8906908707ac92885208f7b250c43384f711f913ce0f9890116b6135c27987bd003a228c2eb8cfb29ca210a67dc9430232219a5adc1f31202250c4338c9711fa136c27990510f7b0e8c1d2844d0f7913ce00e88a30bae20840f58459232507ce4a1886709fa250c43384f311fa137c0f983a3074a14ac5b186bf120a10f42e4902911ea4144216903c91f3129c25688f919c2210a4a1c17d0fb521ee1d183a519591ef6a3388f48f0f1e1c3de887a803b00743edc023074200541d280b52009007600e82791286242c4828cb311ea0e941d387db20e623f42e583a520691f6e48589050dba175446e83570892349c88d87db11fa1fa464b84d7116d250e00e83a509f223f465988f504f224142e69034925712b4495493f846a392a45bc5cb253521be2a9854107420e9c67d848a8f7b253426e89428f5f0e941d3931a86b31754a474181927e239c1ac81808f0f1e1c27184e9127d1e1e43984db10dd007665988f5003a23741d383a520e623f41f58821089602943c38ea2803b1ef44808821196623d4225801d19ce242a3c3c023002a02c200ec7870f7a24044108cb311ea112c00e8023002a2d8c43380af014613ac75947878f7a240441084fb12161e1c0ee84fd10cd1e1e26b8cb311ea112c05e878710ce028c8c788848f0f135c65988f5089613cc47e83eb23e61ebc3c3907a910b028c5ad47bd910a23f468687bd0dbe13d448547bd904232cc47a844b1a1a135c0f588b70f7a148245bc0a51041221665988f507d62084011854f002a0e940588885014a3aac101825f04aa173c45b8e811cae4c644854d0d996623d4410844b004600541d2903111fa325c43380af27c91ef63de8711247133ee092863899cf20840118015074a466c6c88867015e23f4051919889e713cc64b4ce187460e9c478c139093d007600e8c6711e133163788528803b007400a807f0c1f0e841d1860f07b932ce2f58cb2997741cc47e4cb387460e940688444995b177c21e4c9782de43aa644d23923ea485a352c0d10d49321622985c92325320e0f7925e99030c541888a2698f73f041558fee98db2d3425689fe98d74f645304c53851e0c820bbc16309ce0d54053817698970d3494d4c4581320ffa61bc5df224930d61868aca8c37192c30d4ba185b64f0a560c2c30641135684684d4950749e45608a8306ca2e82560c34b158130c629e92d496272c4c2278b2698470fe48024c1f88163eba1f9c0cb07e5307682e905a983707bca484c11871a032404c81d6981b299c53584ad1395302e9ef94f09813067ca0947f18fe23b143f88c091d69301620b8c0498131fc420b8e94980f0f4c2a283fe980b10148054bb388962eca601c3a307864fcc2ac4bfb88962c425f9c4ad13dd2f8e06380c107f50fce1f9873897ab15b4969414f895604bc0a78ef89777177ca354b9b818e355225ec16509792e6689683de9713078426e85209703173422984e723252ce617f8b3896f704dc9c64b798c964f9a5b6c3bd1a411f160a492d689ab1354896477d884a107c5bc8f788c47026c2e1824a8987130c9fb45c7891e15ec1cd86510c0a2db400383bb0efa1be43bd87d70f9a1f142e3862296f3107c21384851f052db6302857b0aca123c32884650f2e1e5437d87e5262d2d9e1a5870e96b7058c1ac8182967f138c59f4b598bbe0f2422144bd83c21374a94924309792d5e12380cb259d0d46958945706a229f25a2cd8f04c2) (ReplayFast.packedGroup 6 0x2e623a80b90e26035c292880f089e2062292c7af04f2222c226889481af1c4c05c847501ae206413c80c50a4a220c44a85d10d8e07b440d88810692208e2e691c2903715044158873111e0d1442f84dd23f1035e06b80b91105035e40d847501721c4c40780bd0dda07fc1a480d721c5206e05c847510360d144158880903711d405c8713101e02f437690e3013e211a407c7af11151c4e05c881b1121035e04f8e5a817302e423a883504f2215205cc475106a09e440d80b9104e09e43d78447104502e60fe81ff08ea20d42f08277038e206c100845511fe02e444e894b2a2e23944a386e719ed02e623a883503fa17840ff82770172115440d880f11fe07a43b48713109a214c03180d7013e219a426c475106a07f413c85e103fe09dc0e384551036203c47f82010042004c08c886f015a21c4050949f128e0c4442688a5a59a0afc450d51706ed203e41a847504f2006c009805f00f6046423a81fd03fe206c47f81e90bc209dc05c886f10e2203c388876720ea1b9c4a3489d8dc2544a44cc6ef0bfd21560ff95231cb520d623a889910aa07f42a58281018a149442380e7292e492444e81a521e233b441a489f881e109c7514899903611d43d78899124e111c4a24899903611d43d78e8c90ab07f40ff828110aa49240738e5a90ab154423a87af00420fec14080c50a4a1b1c35f882b0a9643c434e8899113a173442a489d83fa534a42ac8551666253a44cc0e7112749f4802484191fe210425488f681bb02f406e487d8baa38ca43dcee904523f3a43bd469234a4cd2439c20103fe4b7a437c345105621ac432835511b521ae1a4836110c5219e0ff802490bb08040fe81ff038a071c906485992120d5c46d485592060d24474482b840207fc19d833d038e1b1c292481b88ea07f40ff881b1055214649f8e18909b07f4419ce3f044e36c2415c8330f5e20aa425c22529ad20aea9181ff18ee20ac72d844908ae208a415c82b124e240c4a780bd0896489241ac5cd0b9e253a419c0c52936149240dc5e104ee06fc29647af81a217ac292447584fa1ebc23a88468f5f11d441a87af1142525ca9181a5252e22b48fc8835292e0694a919297115a00842a884e509b222c445582d907f613e223ac015106a1ebc45085550a8615442a5881b292e548c0d28b63115a07b422388a717360b6423a88b10a82173c2728829113d206e40d88ad239609ea40dc1ff08aa111c40d88a5114e41f48e683bd106622a4254873c908f07fc72d483f83fe1cf241ec1ed238520e6a4b949e906b09ec0fe87af1072095477a81ff293e039c41a8e0a907307fc3d7949f04f61ebc0ff81fd1d96039c6ec8835844e21f23d7c8a106920d8c1ad889f11621ebc44e48298cca4812412c4530fd7139c8fc47db8dba172c34247c98dba22da2a0c1790a811ebe10081ff06e245b23c3c1f9118917962f282768edb00540fa811523f64a3c05480ec8eab1404a924751852e0d0a3a5c0150dea02ac919471d930a25fc25389808c1f15b46e345578c0e1fac3124553867e0cec2e093688a9f09b413e45498afa158c11485a28a8308040ff8679068514a62748688891712bc849446b88ae11244ae4409a1623f221c3c6ed070d0e9ea548dfc874b097c74043a382ca13841b08a54865306a419443a183ca51e21c3cc5d29090e162268358868f1bc48d041f383ce46220c0c36724e500966d7932680473c9c1298e72803b0c2418a80ba802b005401183a1074a11ac8578556802b00941d0801507460e941d387db081249d49fe849f19c21af436281bd0a561334245801d025218d416282c30f0e06044668f9506c607ca0c0c1810812338442e84ad12a500763ed812510de102467083a3074e49d43ed8553004a0e8414e848b0d52187c179818107460e9c204849f037a1f6c9fe86bd0a56338436683a5039a111442586c5099a04ac31d9275070a216446b8941017623b40f38167050a0b2c3aa8751070e1d2c4578d49068e00721c2c18107460e9c204849f037a1f6c9fe86bd0a56338436683a5039a1114425850d0d8a1334095863b24ea12b4372883d10a220e441f83850cce0a1493787510ea61d2c3e48d490bb20d1c00e883483030e8c1d38409093e06f43ed93fd0d7a14ac0958ce124ea00941d0801510aa252446a83010916187c8378181129a18d409488c10d52239c142926f0ea21d2c1a78d4883031f6c1d383a1081233841d1849f037a4ff435e852b10aa2524245927520de187c1d286c5099a07142a985410cf61b6c43787870c7221cc16281db067e0602204c409023e14a420485490a9e23022a4c5490a5210242a7945311260c2c30784090a52514c3b683a10746219c41483df10f6056c492844b1171152629484090a9e2522294c76d0a9210243ed85530a820e841d384a710ee122c08f80bb0c721ebc4a08367191e1c743b181f30a520c0c44c476d8a9221ac204854f126607841d387db0742047c45e848b0aa6150449c863928a61b943d7892f02ca13743b6836722dd1db61d083a307be183c03c887b1049153e1d387db0742047c24585530a8207dc90986388a930464204c7db11ba1db449988f90fb623743b681f30a9e15242a08553109a00941d08015074a0e9c435848b025224e431a82c3058a0c4c49d83651f1a3e3c2048f948edb23d442384ab0eda))) (q (q (ReplayFast.packedGroup 6 0x99405684f303e2213488981a51ba2106ca5d484d83fa374c100831f16f2006c2a583d307c913e627c84f28d170db434548478836227a402c66d10091cfe373873e90734d24056475182e21d4241ac591147120b60678b58905704d48e342918122512209dc13b0521178e047922a87e7178c1f9443b81f610ea014c0291a31209e0148c4c904300a46b7481f805235aa40ec02919dd206e0148c72903300a46ba481780523532405c0291ac51f260148d788f5f00a469c475d8052359a1d5c01504ce02e41d540d983d603620a6c2f502991a2e053868a8e870ea4a024741a992348239fc31312d5061e0f281868e270dbca3946a786da44fa291c235294513fe067947a859b0be416644f983e202b40cf854300260ec42a880ed17c61f02132c11904c9136e15f831a84cb099428b84f305b207f426d84f90e26173ca6d83210a4a0c7a27cc0ad068a453c27c8415083641f41ea901a89b7145c0f880ad088e23cc2ef911316da069442084db286a242227cc44709ca24b2132d24104ca07c416c80ad0172252c47f84ff0ec21d04291892309f2485a291c5430a9641f43e4911284cb0b64056809f034a4a5c4a585cf04ca1cfc3b388ff09ff02b41a286e10f5d099605683450172099427cc203047622fc1b788e489e702b40cf884689b7139448442d98172136c11d889505b213fc10086a9015a0d1405c81fd11b6239446f81ed0bb202fc135820d11922de447084f30a46129c47544f384021aa416c84ff0d4d136e05c826704f602b427f82d906ea080c0568345017222fc45a93bb117502b605c826709e613e411d80ad101609ea056c0ad09b6466c4488743017213e411d81ff09e63ccc2238819111e02b426d82d911151d0e05c84f9047607fc27984551e651c5622991f889f3225410081ff09b645b427c88e909e6173442a44f9840207fc26d916d09e602b4010855109fe0b6447283fb0d4e236c27c88e309b247e2279c0ad040207fc26d916d112a13cc8cd871506921d0c16c86a68e2b225405684db09e6466c38a88ff05b2111c47946a791ca111c46f44f389e617340ff82511eb913ce10081ff09b645b427980b903fe23a411d91e689e702b426d919b112a08040ff916d0042154416c83fb09f21a9c47288df09e6238a353c0b9069223fc47986a711f51d6e06387388e8723a422988e48e2b240c22988fe8b5b115c05285cd0e2902b605688650e8608040ff84db22da21aa056c5ad09b602b48ce888e815b02b410081ff09b645b401080130eb62072056c75d01a607fc0108013015a527a3adc0ad0eb51d761aa820103fe136c8b6875c901f00a466b426ba36e43f413547df89ba1f7a2d6c5ad0e8608040ff84db22da02e411d875d90c60d8446d45ad840207fc26d916d0eba236c43585ad03fe080426d916d101622023aec75d06aa07fca4b80a71ca1202e0ff88ac8ebb1d7443880b910e608040ff84db22da02e42a181fd0a96219443591b71d961d843a0885f242e08a441588691e6e376483e87c987b216ba3aec1ff0042004c05694f9101e07fca60475b83fe0d54a4f45ad80260084056820103fe136c8b6886b293d136e26d85ad0e8707fc41c44db8172136c11d85ad03fe1d6a26dc74309b620b426f84e511c606c44724743905a173c3a185ad03fe527c0d08ffa8eb73ce42e7882c8e87136c2d6882d017200840ff80130e862194431823b065253e405680e7103620ac42f43298cca1b84625832924091d0e26d85ad105a02e441088db0476058c904875d0eb61d5c3908743100254643e4881f1206205c405482183fe2084a4b94f8904302e441691950ec21d5c90487690e42136c2d68821104e0612410c4db0b5a215240bc5ad03fe004c5cd91a9293d202e90b88f289b716b4416820103fe150419d884d02da20d426d88d110c2077c344c4e3131e098490144db902e08040ff833d0d760cec0b68541105a1a2426b91a109b613a442c4689840207fc19d816d1042027c05c8835105a1b840b0833d0cba16b40fe92ff0d12217c106885a8d131b84344880b0ed60e4417d8874904320d441686e1040207fc19d81bb067a1aec32e816d0a8216b4a7c886d240a1a240ef880b10be1dac17b882090db1b8426b852b0f5e1d8c3f4886c902f20d441686e1040207fc19d81bb067a1aec32e816d0a8216b40108013015a205ca7c87630fd21a2426b852b10db21e426dc86d09b621c243cc6890a522166271893c906b07fc42688cb0b5a07f441a80b9041a220a2d6c82d040207fc1b1836d10b216b4432482d840207fc484882d06920d8447785ad10f120b6454882d017207fc44d88ab041a236442688ef047622b64158dd901ce527a455c1fd03fe20d2454c0b9114f099c9a248178dc250a48ca8816913b00a468248958172099c13d47af840207f483a8391236e079417688910f5e214a447c0b910e7099c13e486f8a5a140a433c1df2409216e12a8eca90af096476b4855817207f40ff949f1dea3ce4073823b1c16089c440484d840207f40ff833d06761b149ea48359d96095477a482b83fa07fc1138eca904f218c050881c903702e40ff835704763762407c1ff293d1ebe17b916711a51c4e42d84ad12a114962aa82010a8615440fe854b16f211d418b885688eb08040fe8b790aaa150c2a8854b22ce215a06bc6352a49) (ReplayFast.packedGroup 6 0x1dbc37c89251926013c99547ed855e23e41cb87ed090a34023f6c2af18864abc3b790830ad60a9c66783090fda0b241678c931252011410888a70efd1fb6157803318864abc3bb870b0fda051c18482a306311fb61538ccf06120a8c36481cb12821fb46494941805a0114113806880670a9c66780fb06120a8c47c8397190e00cc2338c690342504c242815b1a1634046218651255e037c6d047ed859e44cc3f691ee927b1f146c382af1a111f1647c847b072d0c26184893f19fe1f141578ce48f8b0c2467e83090f8a095465c47c586120a9c66682a303a21b3c19591ef073a0ba42a687fc8e2325844af84a712c90a9e1418711054d1e4600687908e3f23e424283968e230aa447c8397090e0a8c1418711191a23e41cb84871b5612142128d348e2323e41cb81a30d92072c01e837726ae0d0a153c93f054d0c2649f8943068a251449e803905460bb43e2830906060c2c4a0934f00be143c288851515222edc5e18bc703c2323c38f8bab0e224ce44d0844f20e1250e15682ab1a21250608c8a24927b1f14156823118bd1f1649f894511f20e5c4a182ad055632dc22f8d11127a121469a856d006a0e643bb870b0f8a317c4a089111995251615282ad19c5250e17686cf03a2082c174893f054a0a8c15682ab19c634448f7832b1996250612a8daa927f23e42438396927b0ab46ca493b945633d2473c2b911cd24e609291269267144c28a892f8b120f4a48ec91d06120c0c50c491d93ca0c1457842a7923a34441538ce2925b317c1548c3c9257119c98a49299926089c621492798aa30ec6288925891e432a491c50f0a26248617b8c0a923b0aa41578cce9227056c04146278ad60aa4313490f934a35a2485c24106ed23660f288d88bb302fc2ec826a9213336c2478cd2914718f437188a2920f08a48bb4905806e4bcc03f4903802e01fa480c4890d3507ce09781f291ff011402384b891fb2cac3108b2891f718143038d1f149a334247cc8f911f6106c2078d4e91f735842018d7691f3144428a910311f2322c20e8d7691f3106c2138c74852b136414a44f189e2468243bc3110b3a21da0b9c2c102e514a636e836d0b9614a247bcec704a63daa47ac03714ed23ce27293ce8c37186c5bf91d691df23ac476c8ed147e129c51b48ed895234aa475cbfd29d628ea474c0cb019e212a473c0fb181123962b6917e85430a8414e82b32111238e2b78c7091c3139426f8b6091bf19741a1478f8f1e0baa46ec45511b713948fc48398d761bbc41c48d9825e4d52442c1bf213907760ee84eb1109235e02c911691ab1ba459d48d38dba1884183868523fe4cd2468c4e50529208e2ea8822919f1f0c3b586ca919b033c01348cb86c247e2464c4532355231605480ab0265230637085cf06c64f1245fcb7f211a548245ec451274d1c9687a91030cea4aec27b847f228d0ee639283b89177152c2a185ae9173083444143cb83960f2a45bc33506f522d6046943c91671b742e49228916307845c0476d89de14ac0de9244821304243b648af89ca32122c6c58d29b922b61839397253d005600a8c1a915700544e044a3802a128a454c0151b11227e00a8c7c836b00540da488f802a543a440c01521fd21e600a923290eb00548f64873802a4f1a438c015296521b600a93be90d70054a1f4869802a34da432c0151969218e00a912a90c3005494a485b802a4a2a42cc0152519215600a928e90a70054940484d802a47ea425c015249d212600a90ec907f005486d483b802a44a241bc01515ad156600a91688aab005450940b7802a02da2a0c01520fd04ce00a8132828300540a04027802a009a23ac0150ab10bde1018265940602ea106c0ad04ca0afc44a820d01ce212a106c0b905ee083423a42f785ee08040fe916704ca02b405c85550476094c464885306de15044264555912a07f40ff85551d9208c441d80e708e9155644a81ff044e08946eb80e710920984727447583fa07fc42482d984aa098471e426584060bdc10081fd04ca459c45982d9116909960ff8201015a02e4133827b04fa09941bb837f2a2e0bdc2a180210a96004c23a85af00f202d437a4475802a02b405c826704f609f4132837706fe1bbc2aa85430bfe507c18d42f7912a20fc17b83210172099c100854b10aa03ac41b941d08ea1af484e4837817207f40ff88370406372c10688b290ab0bdc190884a907f20fc05c82670042004c13e82650169214e05688c906e22362426c8cb10c2222446842f78172099c13d80ad05ee039c15f884b83fa07fca6d82551076089c1188dca907707f40ff8dd7044a370a17bc0b904ce0bdc41d91cb04f90bde0fe81ff05ee212412a82611c9e089471e484983fe212c0fe81ff10833b641298e4c907707fc39e85251082212418f82d8906f20dc41d8309116520de17e82f1106d212641d88cf0952234a3e0c38f113113ce271920285ef07f4100885485b302e40fe81ff041a0bdc6e542658026006c1328119010213cc010855105b20f641ed907d07f6039c3e042d985b2004c00d82650232020427985550402150c2a881fd0a9607fc0738661109a0f5c39e907d1092214c4a588ff128e0c4c2e794e729ae21565bc831e9093111c49484ad109121360ff849703fa105c20c87f1045239323dbce3f045239da27cc1c90f6d099608c81fd09f2)) (q (ReplayFast.packedGroup 6 0x117e0199096886700cc84743978066277a184c0330dad075e01981d6854f077c1a58aab22e50a3601c931e839700dc9b241c3806606249c040d98066235c1e740698abe189499885a28067072c06c8419039601a401988f9072e070c2b6803508f60a9c643828d17aa4a0c2cf82330ee61f5c184815b19e633fc9638cc886130a9c643828d0a664d7c03442a78a2a01a49bc88f9072e11ec0e58035006e00cc5ea92830ede1d1c1538d3d0612326c0fe804f22820b241458cd301f6009c0478c57197d0c2628a806926f200dc47c8397044a33ac0ad80e708be4d92153c1cb006a4a0c3b787470df223e41cb935908f60a9c6a88309193e24946a9430991f20e5c23d93591aa201a401b803303fa013c8a082c90516335407d8027011e330412a8d60854f072c20080d88387322c0e5841701b335a40e180d9091e1f146b241c38386321c25c828d839600cc1148bd4838701a428a93791a7503660e581c301b2353c9ac8d77084a31d20e1c5130a2a2f4428985150a1e2ff403488f91802070c372807913622c3c0f585210f862ebc3b588c281b310cc06c41d5955e12b44e940d98396144c288840d07d62f7460c85130a22143c60a806900be23e437284ad01b2290403c89ba8387143c289851503862ff20e5c71f039507462af85c68397348c0ea8147039624fc69a88fb00660a3425a87a70fce0742146c93f1a6a01a432a815b19d107560e5850f0a2614544758d1b127e34d447d80690066075468980511266321c2af86510c4a1f9c37d892b0bde34c20eac42d1a2e4d0c9ac8cbd1a62096c63741d1861218920e5c0331a36072c22381d1094e4ffa0e8c0330a26145408f8b548397346c22381c38a26145447640f1a10a4d32034c1c300d21c7c62340698386315403488f9072e0ea449f8c5f0caa11ec0e18c5f18a2181407841c380d224fc118803311f20e5c0e1814917aa072c2428d34839701a4118803317aa23e41cb856b218a10d402384851b05070e0348231006623e41cb8bd5090a348a0d0c60511c901a603481a103861c7c69141c39ad2315401983a90ada0f7c1d98d411b8e03540e88c7e834331540d08c8703961cbc0e181d51a4649c463f82611b25075601987ad044e329c6c9825526b6331a0e1cd6918aa068464381d5038603b49388d2303a3144428a840117b1072e6b48c550342321c01681d503861dd40e580ed24e24a0c69141cb8a1e145465841a18066143c28a846711fe08d43968563218e1cac06986fb0b4217b44874069839601a40d040f1988e00d407841a1806623e41cb81a10c3e15ac38f8c47006a4a0c5ea876f0ee61d1c3eb847b18a2181454280f103a20afc15a8c43187a0d5c14641d18cf600cc287851305ee04640e884a714ea0db49668c4283a319ec019851314e60db41bf8c42834323e41cb848718bd01a625881cb03a201a415f82c3034101a601988f9072e143c28980bb1406051c2438485239201a20e8c8f9072e1214289850f03a200cc25880bb1406046428285130a1e00cc05d8a03023223e41cb847b028e1594019856b086a32646528605054e23922b2c5130a2a2e62282c50f0c3e23e41cb86c90d82144434e850283a3047c0e844bb87be16242d541d1839612c447c8397090a0ad428981d10d9e145418f8b9905d512ce29f85aa896300cc28785131456047c232cb4b169a129c05d445f802e54ca21ac02d044e422a0e5c1d10386057c47c8397188200cc2898515090a072c6748bd5044e2e6464841cb83aa074428785130386072c49d43098aca34c2153c67b06fd03ce1f38a2a81e300cc623859b18bd00ce45380330546248a019c8a70fa61f1401980f111f20e5c242814701e6311c68f8309054610d43c0870b12820a9a21ac30905462494153d36f193103ce2b6803507321dbc37c8309054603cc9b7892681e715b401a83990eee1c2c0a3892881e31f4c47c8397090a00cc1d98147114e1f1449f82a70a0a338c6198cdb125a33444848605005a011c957876f0eee1dcc37c87950e161ea41dd83b708ca118403284b3096215fc2c080bd01e203cc0f5844f0c9e10d425d87ca80671f4c47c8397090a051c453893f054e01a4019892d19a21fb48c040699a6a317c3f6845e8067047447c8397090a051c0348c471a26360c11389410e161f5449e81c311f20e5c2428c47023a00cc0ea8933002e346c38e90bb01d91c7647c83970a1e144ca998c6f01aa1c72034c56b061200d41cc87710df601a44a187ed0972321c499932b1935250e9ba8c49126624f664386510a9101a601a83990eee1c2c49e8069187210646274069808600d41018068927b005c01988f921760e5a453c7d3114e051c62a88f9072e1214691893d1a821fb601687ed250524f647c8397090a348c62a802d25061ddc385892984064b5a453c2a719ba03ec01988f9072e068c1519413090a31fc69184251b251f4e45387c5127e00cc18482a7054623e41cb81a30072056c094934f090a03bc6718cdb19a218142b587d2914f1f140198309054e0a8c47c83970a26144428a81a30072056c094934f0f22121400f8cdd19a224246038cd5080233623f6d10d128100ce49f80330343344412f8daa80670abc68582af00660a9c667893d06120a8c47c83970a2a1fb401c937902b64d3c68181a1090a31a468080312506) (q (ReplayFast.packedGroup 6 0x36ec1138e468c370e2c325861b198317041844847a39609e43118b9b18ea224c64b85a70b4a1bd4423493392663fd265dd04b1973098475848478992188c3418623181623bc65a862303fe17f42fd8cb92546005c123824b16fa170416e833f068a211c1b882f6908f211c2238cbb0b9e32f40a48cbfa9d2288265ecdc1080e387a65dcc81185d211e42382311c4d211e42385cf16c6320418791f914a132e66e694db080a107c1128e44992f188ca8e824b245e005c076932503f251743414c75992e224c65c86f521f6169c2d281ff0bfa17ec13c81f518ea03b45be917d0d8a153463790f706360afca384cb984f21fdc18f8cb78c4632d664d8cb38ffe5182449c2790c46224a653c25d1cf1329612f82611ccd327e7e98fa503423f0a64dce6f193309847df4c9784f2188ca8e922f192e29ec07681f903ea1fdc18f90050ae216bc61e8a2b2179325e13c951d0492092c0ba8389245e167c9ca4c9395e243845834c9195e20e1c5834c8f959a32365788b0716022b141ad93ba991702049ca850f0662091a12bcc8b04c6095c7964c8b9f32096c78f4c878e7a13245154c838716320a642c9dd13c60c1c4f84c83828620c48554b398f4e02ec1888b3898ff535c13082551c9d31f648b825f297531d612485450b820c2412486c90a9a04e43264c73a8364e6a1a8cb8f06a131be2c3864c98db085c0134a8786920d8c5434b8f86c20db41aa8b8e972f09241238545285d2e165cb8bad06ae2e12635c6ef0d392e5e1b18349172d1cce97087330e1931a62b1913898cf0d6c1b383691525317e0d28c1c98bb4b8c03540f181e24b8262bc11f06fd31560df81cd019a057c01c807e98a3025c9c44c1d86fe30741be4c4f83e20df2626c46d093d2f460f8818f015616144ef4751a33e009c5e88750989745ac9434c4995d219945954c47823621aa621c32b219e1f142e248b5807a22d232fc5cb0cbd31062e59164987b1624a8f4b7d87120c242588b7c9877171444f4c398226009a619d52b0169306e3628c1a961f2c3c3644c1d85660d0a440c0a91101306e2e28b589833362c5184c158cf24e823a7c037178a1d3a608c6250169051600b8144980f0d0c1be4c018402009a24dc49b0872075a5eec03307a12f66453821a97a31b1419782ea8d2f1a4434b492d8ea224b25e0cb59061123d6362832f05cd0a661bc829911e92ebe1be838f06ed2e8617482eb05660c825ccd17715e22c346358b0697170c5c8d74b8994da2bfc4f98b3126fe2caa5c0c2d706112d8e5b18bc896fb19cc23a4aa39546191c23a4b63944e12a45e04b61a4f6307234bc69706112d6e869934096b319243228474938f099c05c838d047e0cc409981d68e23271c38844d3915206d42694b55807e02c25a4c45316912d2e2df8308969311544db4145803e051259dc2a91cc92cce1988376961f0cc40eb4ad7871a04cc475449b80b2126a564d0c903ad2a3e547835517152aae5558ac91ffe19547f94ac98ca6195c7fb496f814e02944b74aafa7ba39ba555cf9b1f2e19447c94a9fa12a40122a9c08f0aa6091a53bcf251e46100c7944a73aa5644b22e3c09107f602d42a291010b8d295632581430c4a214a2e3c20b18c2075c2a085c693bf088443c854103ad066e0cd89df1511066e1b18361153906460cd819103ad28e60478a39224d293654c8361175129069b1836106c629b251cc08f0a0a064c02b8514942707bc3cd4a0392e20c7a4efc36d1759274e9c5821f0a4250da4e0c0450afa4b924ddc0fb004d26ce07480e103ad269602593da932f158c2b38ec4931f02dc34d497f8c4a009a122c297048a009a4b5cc6d017525860da84d092bf22a4266495381fe051217ccbb705f22df21dcc60507712546156867d0725253e0a0849e929b227c24e4095813202542cf494ba09a0aa47c049499eb211dc7aa49478a660a724a2d1e10b0e16ba4a1d2b506f125064a08e9f04a63d324a0c25504c2395249fc5fb28490ce647c85af0b0e0ce249ec2c10635132e26583fe9277097c499c25d1d7d24b60ba80269257391c1128e6e92532d3c5a4844d1699249e0ba892382e2009a24dc49b239d213601e815102ae189442680af0312143a48ac09907f9243e2c29436921312a48c848ff8692438247dc85501d923e61c5813703ad23d6976833c919f233c9c848eb83ea03140eb48e5894e12b4520465f82ca1b741b684e32452197c8ae484d912a189401e884d015d235e1d58276918709b431148a780ae014c0eb483f809a01bc0258504906f03ac0eb4831866e075a06fc0df25051fb60c481d68e3f00e438f47e781a243923e9c09703ad1f2e2e685cf17ed1f161fd83f90b7e13423d4c1d710f21c7a1e7c6cd0b221d6c1e747a785de2b2405d82fb159500ce01988d68e9f00cc47a458d8066163238fc03327011c760198c108daf00cc641401580660052367c03317411b2601989148d8300cc3a7466b80662a7a0e9c03303a50ce601983388c9f00cc6cc46258066512a309c0330c251866019951a8b8f00cc83245a38066465a2cfc03321511616019910e8b0300cc953457f806644722b2c033217d14ce0198618820300cc08045218066497a28ac033107d144e01988368a2300cc2c2450f80664462282c033106112e6019866a896b00cc80844b18066435a233c0332131) (ReplayFast.packedGroup 6 0x9e407492a3255a015c3a8c52101691d16054837c87ff0ffc252907d00ca0f6c07c80d304aa1d443a2841b080a1c942428f4e8e8b09546688f491dfe3d5c768802d044e019c38186f92106356c492932d1292103c3a2475181f20ffc01f80650b4e12941ed85a509951d2e01f80b4899717f42fd827903fe4acc0479369255a15345be84cb1366518c49144cb8282132a382c6c5079617140c7889f286e0f4a265c54118dd0ffe26583ff01f2095412f841b082e101479f8f2f0e8e3cea2adc0f90ab60192265c3ff01f2023c13c862304be106c20b840520121c147ea43cb81d20f2a1ffc0f901a60ffc07384cb19a11d1e0488705834a46b22adc0e707bd132e12a856719a63cf21ffc0f904f24ab431193691736039c2e0854d2566034c2b3825f1c1e00b4074857f07fe089c26580450efe3f5c19883ca89973bfc03387030df2420c1dd90010816408a1ddc58307761c3424682c918dd0ffe77b840b1e050f2e4d980331069019607c927100c90ce612a890d044e3232150c315061e2eaa11ec37f06fa0acc60a40659986332413c951d01f2335c3a58065041645ac8998b7f233e31842ad856f20fa0034021801700ae26cc11e82d70afe132c90c94b5054209442008f52854310047f1423d81a608f47d2902104620ab4863423d81a648643bf8231041f3cb41288f9880cb1d2c66b8cc9166e03e406980e101d201942c485af0ab615bc107823d08de3d0c77e902104a2371c1548fdb054633747bd423d8b1216bc2ad8cc901a608f49e48288847b03e407085fb0bfa03a42c483ca841f01942c485af0ab603e40698cd70e9603a402f94db16162bc41078efd1f4a0c1c6e3420f84f2017c07c94db158a16242d7855b2a3a034c11e8b9b041e0e2c85c83d117ba3dcca1b420f96de2b74774820f0efd08f62c485af0ab64c94021877e80cb03e40698cc919ae1d2c07485fd0bf603840168cc304f2547459b907d295e1c1403290031e863bf41cd8227158a019c580823d04761c0c21686f715ce420c80680ef0e1a02441ff82c905423052032d51d00ca0a24113860f15e20d6c20090f51fc50a2676c82511de90196016951d166e136c1648cd9028e23e418b833900ca063c9d883770ade1004381832321ea1d1c82082891efd1c16a57802d00be536c585806715e21c0c38290830e561d448018efd1f4a0bec38647518f5a100418390f51f691d2e66b8cc904f203e466d82510e96082c8ef919f18c2382c006805700a603a490c81d68e9703e46648cd719b6094413c8ccd1c26382c07085fb0bfa03a43a585890ea20f2e26d8cd911f2063c1e5943707a11d4607c8cc904f2336c1288e0b0e9616242d7856f1c7637f4a6d8b0b0caa38c23a5c56d006a03a407088bb1c2e338c26d945919b223e409b8317011a1d2c1bb803d0ea1338e6ea8583009237f4a6d8b6f16162bc41648307260533869ca85411741336e0738de899af332413c80f904aa097c66b820b2266467c630813f001a26cc66d92191e5d336e20b8cc299af095412f80f91992330c0738cd7166e034c66d85890b5e15bc07080e9082e11bc7668f2f1e8a243415182ad05523c8478e8cdda76200f40cf845e99b7095412f80f9199209e466180e719ae034c83e84171d9a24341138b0b15e22b1458086e7060e49541c84cd79986332420b8dda998703e466480e901c2039c13c8cc31eba405471382511fda335c0218045233e3c2a66bcd731176034c66b858b2266467c0068017027e2f465e88c1099b30afc1904cd78ada389ca69877e998703e466480e704f222ec0698cd104aa159c79e8cc316fe334e9e48ed09987095412f8f331e7a330c07c80e719a203a4070827920fa334c11882271e4a3b4484d858b233e18945e8943699ab1a5c1be4cd396022b14205874499a309546f04ccf84aa3772666c0e701f13326a8e80f904f24da2663c61b293d31d60288b8f80720202443c20d110d2a1e219802692e3098474d461b971e2a1c53e8357152516fe2df826304b239622dfce8304b63cca2c2ca2b187a16ba07cc61b01f2396c8e58585222a07d407680c10186212c1068891088e222a2c2c61b01f222ac39e91cb0dea43ec53d85fd0bf609e40698c750b4a169c66483210a4a333425291d70b7e467c16b858506122df443981d48b7f0c8429286f521f629ec4b88cc708ea16fc18482d30686049424282bf244e0752666c3210546009472d849707be2dfc20c84170c1e3932664c2790c3603e48e5873d115613246058c9798fe321e118802498eb1cf45158c8728ba192c1908b7f056a0baa455ca7b108e07d489b80ed06360304061810b02360afc056802681f322ac03c88bb00da09e48ef80e301d617f42fd8c75071623e407c815b1096047c8b381750c9d31d630d88ab00f22dbc0ad8c7e9157186c423827923be396c8e5873d11560f641ed91d7092e302c20c84171cbe393412882f7044a527c15f8c7e83ab0df4a4f8a81171e44f425381d491571cf445d939514565174852889380a222aa423c7f7063e31fa30dc8930c3607d407680c3012607fc425461b84f2188c5cd8c751126325c2d385a50bfa17ec8e588470c3633243418cc79816331ca698cbd044e332e72684071e0933262d385a503fe17f42fd92a305ae005c5be8246998f331c202841f1c8a089c6dc4cc784c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10442a492381a6244453d862312460b9c2b587ad125a3a7c12e8fde925b24b411882331c6d24b69da892d1d8a37044cb9138925b09742038fe2922324447d6492387ca2dba488cdfd1f9e1ed62b193b508b5156e0ea855b002609e435e86c30dde17b406987b51282009463f823104c2265c3ff49078aba44e2445c2b9180d1ffe12a802d227239723dac6f514f607fc31184f90f6a15ac17387f703ea03b45ec80410126030c6e9886b0f4d1ed6130888a8ad70cac62786c889f31ffc64d41d58ab609e401d84f90ad6075431185b900f20c843d5c2bf0f27527c12e87aa8a4b08a4a6841d58ad613e42ad801304f21b0c37984b50ad613e42ad803b0026038c07586bb0d861bbc3798e5b0b7201e4037884706421cf48eb85250f260b540eb8879125a07522dcc6ef0d762234a4f8b8524ba066a25ac03b01c603ac3a38321063e16e403791d7057e24cc3d68793096a476a3d6ceb704ba3fb23c9cc0b19961e4c20382291d891e4e114903e8b7300ec2dc945d12651d1e0ff806d02aa075c3648097124516e65878155191515ae27c855b0026038c075827920fa1bcc2dc856b1d3e409c392c407204916e601d8623297a31fc10d872500f21cf48eb857a8ad713e400980e301d6156c83e86bd0d761b0c37786f30ad616e43c98c7f293e086ca138995170916e603c874723ae16e23c9c0ad007624cc3c9806d150e025c47c8b6f29411e4e9ca948c8ad713e42ad803b002609e483e86bd0de615ac72d8c7f043650443c9807923ae1ed23c9c0e301d61af43c988f90f5915ae07180eb0d862c3c2b580790e8e050c2dcc5b90f6b1ed475f8ec50af639e23dac7b520723f2482d842d046622ee4f38b1506262bca3dacc0b080e32cc119903e8b73414c2dc8c9a8e8f1fdca50456b8d862c3c0e2803b0d7a15ac6458b6f17b246c47e48fcf120e3ba227cc27909f2188c3da44f9802609e483e86ef0de6156c3a380e309f253e2446c0e301d61b0c3c9850f03ae055404047b584c21ed4445c707074b10141d2486592763a123dac01304f21bcc83e86ef0ab6038c27c87468f271bbc35e88870f26211c3d6ccdf19c11e4e0368859124e0df23a3c0e301d61af4382803b0c4631fc10d872500f21cf48eb8c0b0b9e2d8c64086708e4b1af4a0886c3102a337c8ed813711f221942a28c448e0b1c1465a470784be3a0a382c21b00761c1440a91db0a764342382c21b00f2475c1308705080a1a0c2bd8ea88e0b3ad42dcccbb0af708cc605456b8d861af440a8c8b122246ba2adc01304f241f436185ed01bd096672782591ccd13e615f837906fe0c840aa86d68997485c87e839484372dbc03c87f681bf034c1ff80df043625041e5c6232009086e9f693bd0fe24014311845b264d037e1ff80eb01c60f2c06f8e9f0832400a06fc3cb277a4fb43f8857b200a188c24b84cb0436037c2d0421b846608a473c821b1c99132e3118419092d12d616a8ac88797396c1e5901488df09844b88dbb1d6a116e11a913887ff0ffc80286230857105c24b421ba3b6013c10d82d50a8a075c04c83fa87ff098472d8e8f0797188c87943b9807a21c207cc2511c1501965808447160d004e03283b907b212941ff80d301f21eb400940f9871631842378c590c1e0a8c177831b19f1004e13c80130c4603e404880650772472c1ec84a507fe17b406983cb08560f041de84b5202a384c77e901b1e8600b41138045181609440338fdb0e0e1e4c22d8519203a0694a4b884a896b01941dc83d907960ef48e583ff01a615b426584f9082a12d405688b9041a225c448888d068a129c8a744b580ca0ffc1dc83d90796132c13c80130c46031c1e0855b29b6089c14484b519b1156e06980f900ca0ffc1dc83cb077a15b426580130782024497491cb1e22212c60544f9a9a64ba478544cb81f201941dc83d904f2004c31183ff1c4e336c20a82511c6a1d1c70543cb81f2004c03283b90b4e16943da83cb0afd004e1dc84a507fe004c2378d5d080235ca009c3ff00ca0ee41ec84a50e8613e41138b9b01f203848e585a50996004c00d80ad1172225c4489497111648641e98345271e284c41744cb89960ffc03283b907b212943a184f9044e00b4069804500ce1c2c3bb8b9b0bfa17ec2d385a501f2156c80a900d1e86100c128901d1fb606943828b7d19a9156e1ff806507720f642528743005a4a0a27cc8bb1e15132e5cd83b90bfa17ec13c80650b4e169407c81ff255a2df41e5c8b507950ee607c80e904f20ee4105919f18c222d4453448fa9623d921ddcf5d04a23fb21dcc0f920fa156c39280650ab6472c07c85a50b4e039c01f84cb07fe034c1dc802d295e15ac2dc822700ce1c0c37c90830776409420184f8877717f42fd934d1ab6432c9968d5d20723d4c223848f04762ba4448903716fa184c1dd45b99e0a100c2428f148ad752bc016902729a63c2c82580670e061be4492847f20890ee67138dd51c2e387c66d80490736160c201842d0b7238d424184771c7638b42b583b891774fac77e47438e86384a27cc48520510ffe1ff84f90f5b09e45bf44f987fe082c63081fd00ca03e483e87ad04f244cc8cf800d002e006402b80530bf617f407489b309f2171e0fe85c689f3169c2d280f9183613e45be88a9031205ea41ac315061e2a423d6c3ff01f2023c2ad803f01c2) (ReplayFast.packedGroup 6 0xbac04c886c84d7101c1298f52810f17b40098279000a17fca6680650bb6188ca22808705320bec1d283391966265c13582c904350e960098279000a17fc31186d500ca037c8e584b4867317b400982790bb65334a2280870532188c2ee86cd080e32cc10d825d283a4fa47f142fb8d0e3b1214cc39b1d6e414c3d68f0b0ac600c411493e900924b847c387cd0faa420c37b87310e1a0a1c866426b9c9a08cc3994065a396019210ecc7f102a086a0eac42b1cb501960ea801304f200142ff94cd0bba176c36386cd01be0874a7c826b057e0192135c03b18fe086c17d941d102a0eb423a82930531087601d80e301d61b5436386cd0c465114a168705012e01943a381d7063e0b4415f833e81bf17b4009827920fa00142ff86d501bd07568ce801304f200142ff838f299a1b3403283ff0e0a188c63f821b23c242e4490873c80cb533407180eb0daa1b34190831b00e601e40aa88f90e8e221c17594f910b20cb45d74005a0fa004c13c85ed0d7a1aec36186ef0de607540738339000a019470b902b01d20384069802d0ac608d44918f0108de26cc10e83e1007e09ac7a6921904a23f7a135d2ad161e14845208fde843b132c5808ac515e22c1c12885d880cb00147d682fb1c2e40ac7d680e901c2034c016856312463c04032803f043a3d341288fdf243226cc5ec82db0a820d0c3a2421da6d24ab42a2821c80cb40ac81383e100c9001606983a5000a10b413585c7007e414c7b482511ffa154481f84032432317c82f426b8b8e011c8298fcf1ed200b4118825100ce1c0c84183e516de2c045628af1160e0b24218842f0e1a09aa216c0d3085a034c2e38f6904a24d9c7fe442d87c24fb4023845b1f9e08c48638b0b060e2bc2002c3a51c4e37a471b8743007e09447058005074e154470f84032432317c71a40058ac608cc97087cd0faa1be4398819f25760dfc70f82a3085a001410447439c4e0e941f087431bd209449b38e0a8e8738dc6fe8065846601921d2c0e901c207fc04792ad074a1d0c48393690a8a4ab411c83e10996274ca5d4743a6d21514956808f047207fc069821d2976132c1f0803f13821e9c7e785c78ac6116a1d2d2ad26d21514311808f03fe03a407087431c6e00fc3a881ff1bfa08744e082330f4d0ce600981d501ce1bcc37786c30d7a41f413c85ed074a0ce4667893b007e03a407080d304aa159c0168f4b1e92248c76785c7080a3d1a49dcccf07c2095426582351e950e962f6801304f241f435e86c30dde1bcc0ea80e70672034c1d293671275154601f921921ea26cc2a8855a942710146ef493b90fe09542b3825f08b63cda43fc25504be3762435c2551eb5156e0e28c1d015202ac435446f838a0b5423743a58672034c1d242fb9172083444b941105f621fa1d2c2550ace156c22d8f2b04620e922adc255074e379c11983a587ca132a19cc0e901c2156c9b48545255a023c0ff80e901c2034c1d28339120f00fc3a8c86b0ea1116e016845a8673097c11c83e10672132c11a890712764e2c5878971882e3f6249dc4171df5241e7f58f0927162c3a1d2c25f26d21514311808f03fe03a407083a5007e21ac5878e03080a3802435c54102660c7a1d2c25f04720f841d284cb045221ac9c58b0f1c06105c6ff486ba492105c6e4455ba6d21514956808f047207fc069821d1ba6132c1f0803f13821e9c2ad8edf1f5637c4384c5670d9f00b449144cb96022b145788b0709962c3210ec21d0d9e50722add3690a8a4ab404781ff01a6159c12f855b007e270410e8dd30e124b843e686f90f4e21ac016890690d7188c4b8893a8f4f1fdc3d3886b0266518a4b8cdf3269a371249dc1ff1bea380c3fb87a7161e04d443547098c461c240238971127527060ff941d0d9e21d24b8c047043a374ca5b82ef080a3eca49dc1ff1f7a3fac1188b0f296e150417747098c4638742028e248ab70f842ad8709005a08d4483470984be08e4384893b1906507419b828f065623e464782f71c0924ee5b784171bdd1c263118e0e8ab7097c1d283390ab6507419586cf1de5156e5b7821d1dcd0e9670884171c490756377801304f217b406981d50ab60e9438494bd128224463da80248e131bd453d86c301a624ec8158e9f1c2e08d42b193b504ba248c7ef8f010ad611bc7be82c912220c843d882a3205a1c24863493b81a624ec76287b51b8124ee31186f50d86034c12e893b08de244419082a312e2148c15f8ffc92e30afc705493ba9761ffc49d86b08fff32f471343a58ab60754009827920fa1bbc37985ed01a60e944a08713804a09542b382611cba08d43ff43a58dea29ec1d28712924708bc4e047138d86034c2b3825f04c239fc6db8e9d0ad600b411a8e631382390c23782c912220c843d882a31d4252dc384c00724ed11be18f81f517b10e9635d86c30e12188c37a8a7b0d861af4069856704c21c4c102846f074a15ac1758cd9122307d447c906701264c4a389c26104be08e4389831707ca323a389c0d306420a8c3898047296d1c4e19082bf1b651c2637a8a7b01a60c7c18d814703ea0a8c3648bd90e26097c130891110a2159c38494ac922300b49668db28e131cbc39587090df601ac9708dbe8ab7075400982790d7a1b0c37785ed01a6156c4888923297a250401282311275252615d8c7092774ed4634492d8216)) (q (ReplayFast.packedGroup 6 0x42406f8289246a420c394872c8213004c0338321063e0bb4032802b01fa09e40028b7f29962e8402c8bbb0bfe1aec37786f30ab6302c45c88911136139486040f1857e0362035c067063e0b240328279000a2dfc2f6806b01e215740848117045e15f44e29234822f095412f8eca8213004c0338321063e019401580fd04f200145bf94cb174201645dd85ff0d761bbc2ad820d0b9e226a078c06b0026019c19082a300ca09e40028b7f01a62434a55406b8026019c190831f05da019401580e701fa09e40028b7f10fe0d14a658ba1025601645dd85ff0db21aec37786f30ab622e4106863323e220ba033c065002600ac07380fd04f200145bf85ed01a6374c07880670fee42e41748059177617fc3798c0b00d5019e1d380671b9503c6009802b01ce09e40028b7f1ba603f407887f721720ba402c85cf177617fc37780f995fe2cc418989f281e3004c01580e704f200145bf80650bda034c1d394df0aba1b3c6e540df9ed209447fe40d981f237a2033c0671f9d01ae82d8f111c62019e2b186ce80cb004c01580e901c2039c07e8279000a2dfc2f680d325664da495684b900ce01640328b0f0a420c7c3fb8dd314823e5c76d8f990e1237b2033c02b256603840748514808f3a2c20c8fda8057019c01581f5028e03640098279000a2dfc2f680d3297a011c87d86f52976009488a803300d61c2c3ea80f101be0f4a078c01304f2001406c806700562dfc02394bb222a07d407686f521f60094069814700d61c2c3ea80fd14f603c41f388ab00820bac10086c081e352f42f6944701bf15dc2b185a0808f004c033802b01fa09e40028b7f00e601e410e8013000a01e461b85ff00e616e4015c1f5002603f4002827903fe188c5cd802b21f61bd40238a7b01e20f9c02086c0805709e43118b9b000a01e40158389172d019e06c80df06421eac00980df06420a8c18f80d901fa09e40028b7f00ce29ec5d0810880cf09e431180df063e0e2c03380048213004c13c800516fe03f402b838b01a6019412480eb03e212e430d8ffd1dea382c2b18dc681bf036400980fd04f200145bf810921720ba402c8bbb0bfe1bcc06f94bd18fe15ec39e40df802603f413c800516fe04241748a7b0716037a084c279108e1fdc65b40fd8d7a4c82078c6f521f6084c07640d981e21b3436a85dd0bbe042408b94f901b21bd453d85df0daa1b340098279000a2dfc12281f501da00cc060946b07ce448c45580fd008230045bc40d98dea29ec00280d903ea091208bc10904f203c42ed922f01da07d4002942d0c4629ec3668b7f00ae0c7c125410981e2177c3668279000a30dc028807907ae51ac1e594f9108e050c12240f1802609e40028b7f0bda034c2ff86bd0d761b0c37780f114f61bd40ea94bf1b5e53e4a7e855d048a051c88a81f518ba00cc2bb83d321ee307408b88390211091613c800516fe2e8442341d581e21bd453d80130bfe1bcc37786c30d7a09e40028b7f03fe188c5cd81d507ce09ac14c82eb0ad631f417d81f511f200cc364917d0082091217dcb7f00ca015c0f8861b0b9e2e2214cc31f063607d449680ec84d7004c13c80050bfe1af4078862314f62dfc174913704971fdc27c4213806645f42a283d283ab08e453d8b7f008e2e5c26581f500ae5142078c0130bfe1af413c800516fe03c4a7c81d507ae00ec10941d581e2075211dc37d06fe086e14783428427223410e40f1800a004c2ff86c304f2037e311806780560f5c80240658d92015e1748c5305d5011e37a80ed01b215148be402b800a014407180eb04f2188c5cd936d079a151412580970f364e52002c01304f217b400285ff0bba00ac07380e101d20194023902b1c2e503c7a686d501a600b42b1825112463f7c78081fd267a003400b805717a1011e009802b01ce019400285ff04f2503c2ed907d0bda034c87a80df01e2171c078804720a640fc016825108063ff482f81a5286e4cf4a5d8f1700ce4cbc9a640f19c4e38dc70f856304a2100c7058e35034a50dc99e94bb01e2375206fc0d319b6171c7b44065802600142ff82790056503c07486d500ca037c99e800d114e095412f92191e61037e00980050bfe09e4015940f00ca24dc0738ccf0bda034c2ae8255005a248c76740658bda004c13c907d000a17fc2ed802b01ce0192043c255010d0196a0780d300ca43d42e38cd104aa284a032d40f10d643d412a84051ea100ae009806501be00142ff82790bda034c109902b1d3e385c4a0802b0ac651144918017267a3c02109c01300ca037c13c85ed01a6084c48882130c461ed43ff4213a0a652f431182fa81bf019400980050bfe09e42f680d301be2504a228017267a084c2ae82611c861b3c6db421384c23a7206fc5ed002609e403280d301be188c38940df84c2265c06f8213080a116c6dc421388b636ea06fceb5080a3aa2043c4171e81019613c8065010e3a7c81389410c461c92043c01300ca037c04394bd1cb609e400285ff0076533407180eb0d8e17b413589971c9a397c024822925c21f3437c9083269a432c38682131d561234164823b108e086c03c8e7915ce0a64a71838f23962e62135c01300ca021ca5e8e5b04f200142ff85db299a41f42f6826b083a0fdc2b182530a4a3b647b392e109821f347b086f9124a1cf214cc6cd06420c6c036815511f2) (ReplayFast.packedGroup 6 0x3ac219807500de02b4013800501ce03ac071892c927709dc16a8485126f1c74802492d863e09f449680990e3a0b4419d8cc6925b02740ba8cc6924b302c3d594ce9207240c1404923800a09f238fc0eb01c61c7a48ec2d1065a075a10dc419043524562f5946a912f225c13e826701720a0403a80eb01c6039c190831f01b2014448a8433056a009c5bc891104ee026c802491ba622423248ac89704fa099c05c828100ea03ac07180e7063e036402882d503ae10cc013809920092446736946a920f0014481d1a304f523d636d8b3e83c7078c0a748ed889e23b244bc051000a0a32445cb0716122c042268c90816300dc3cd80b089ab13545bf47ab948a26f444584490f56303a441c6cd183514ee29d91828207009c07fc0ff020520be44b882f0626220a475d499151d1ea60fe82d50f51238e2dd83f6918302ec566859d169d22f62dd83fc917311f426848b39436288c2268a208b7716ec5a5440da0261034819472595a62b3c2268ad48e131c2448e8725168101960328c8511660c4ca1048b3986a2bf2455c36d06c22d1a127c43f087a434c0df81cd049d229e20f84051d4d2236446862291431abc902489b87162f0243ad0d3153d10362068eb48dff19248ed46b58d6a27bc43a8afa8d6b1bfc35a46718ce22f3a446d0d3212912ce2a384b29117113447643bf93062c4c4c188bd077d21a6434844290eb0c4c59642a185425382436c28f067e1b1402b485b96b21c1242ccc0323ad20268b0879b007201ec38288092725215e6508a38907f005c41f41f3895207ca411c4491045214e26f88c08f9f16443e7424986b60922423c4df116513c637884f0856f0adc47144c787b2131a422c2252801088e1b1822286530d3419448398956541a40ac1ed18c91ffe117939c8fab504442947d1a11a2dfa3e0c9d5062a488a3dac44b08aa498c51d87ab89562ff23d3c31513411e6e00790dc8e371c6c80d8ebf0832412a3a8c751082e307a3a8cfb508023efa3a4d01b201e106c80c436b801e240a1aec35d06d60d7c1b28a748e4b0c3c4ff428ba5fa1d2414547138e4a1c4a3a3cc4b0b5d1d161898a5e8e87111c476473386220c3c51f4725997e0c3c18a8bc68e272be4594831313d91c2648e8acc86d72d0c1b58a8c86bb2af45e4835d16d11c16a0888748dbf00ac36f841d1cd11c0e48d946f1089040e08181d68def02b442a46d994c22c341b28af08daf1b6436b46df80563e8236cd3a906ca0d2c57746d794da297452f46d583be1b8460b46cfa4760612364c6e1247a1fba361c54d0b8231bc18446c183e213dc0d3451d89ca1472350c6a11b72102c6e046a1884a103470f451d8dbe451428e468795460c2210fcb7b03ea229c475821e8c673bb41138e028bb702641fc45d98b4e11d22e3c0a90156009a2dcc8730d42121c635430386060c4405d457ba616227a2bbc66f18d515ae09283208abb1204852455b8a760ec22a8cfed1d0610947eb45258a4a08cc1188e088a4b3e5c11a8dec874b0e9411982251de50e46373839089f31b1461d44cb882e107c73e44b582e2216a237c2b90739116e450837e8863039ca85442f9b9a536c216c417085744446f744039f8e08d46fb43ff846208946e740c3a89e47a42ac40c18182030c42543e18dc21a148ff926485430a8450c831114650f365868b0709d229821e5c1f901d90e9676d82291f2d0ce605681a7007221e217dc1c5013a1502177cc6714e20d8c53c429989b2139c532428986aa29c213cc3410c3509ae189836313e5092e18994d881bf139406f424986920d845374245950244f425684a711ca40c451b421d836a245210dc4011d51084e1bf837d051e2e2a0c7cb1f09c2299a09ed0f722ed04261f2945c81e30dfc1be88f50435037e2758a6680cb0074032830306162892032c0650175036601d87d0810f04f4626406b9dba08a47d14067844a3c62032c315062227f2015d5031f76106473a401385de2ce2002c065028e004c078802b01ce09e40028b7f0bda034c03580ad010e00fc06c80672976037c52080a9026606244d940dfa976382c7fe8ef50ac60422033c06b00ca051c009802b01ce09e40028b7f0bda034c033811710fe037c2ae818e81bf097c12a8f3681b31bbc2ff86c72819021e03580ad00ca051c009802b01d203840738279000a2dfc2f680d327da037c05480ab0266148495680d9022e21fc043818f845e0422043c08710d5037e00993ed00d601940a3802b01ce09e40028b7f0bda034c06f818f297629047058ffd02123bd20c7c0df00264fb40358065028e00ac0738279000a2dfc2f680d300ce045c43f818f10ae245a0c7ca41021225c443541098afa317206fc01300d61bbc2ff86c7268e1a8206cd4bb01be0a242be8c5d01b101ae00980f10056019c08489b300d64d9c032802b01ce447a035c02b002603c44d9818f00ca039c035911e821304240338013005600140e28059177617fc35d86ef03ab067c445837e8213019c032801301e200ac07480e101ce04e43cd818f223e01ac9b340f18d861b542ff406b802600ac07480e104f200145bf88990f822ebc639831a80cf019401580e901c209e400292b3011e4da495692210a8a019c36b94370a29019e02c813907a50196009806706420a8c18f82c900ca00ac0738279000a2dfc03594bb01e2))) (q (q (ReplayFast.packedGroup 6 0x3efa111c455165105360028f911f7e4bbc1308e6e803b019400e4023846238ba00ec14d003a28144fe8a06803b053405d8023003a088c5b284ad0f3d088e011801d0f3e008c00e814d04ca088c01185cd29b6262c240846d08f6153c3518c0918fd088e05d84ad003a2da43dd94db131611a423d88e11f9907b623f83d5129906060708396829b080c011c06505e209ec01180bb15a6277456588cf10721c945b58ad080470604140827b018a05340f68b2d13de2bec372835b0722008c3b282230e9a187c46c82b116320a0c85541ed830205340f6828513c507b60c0828104f6053414a86e9018a008c111861f0aba079c37492d915ea114c467402383ce008c30f90a115b607b41ad81f11f26067c076402392463dbc8f788e70656008a14acafd050b114c9e8414d965227b45938af90dc60d6c1c881e50eca053456f88d9162e42e42a784088447248c7b788e7217907b630f81e72142121c52d84e71f890606032865918160bc40c094ed0f1218fc45c822313c6279c1ad81ed1045088e0f384ad050a2bf458a8b2316620d6c2268c4083030b2c32c8c0b05e20e540c088b904460a144f889e306b60e440f687690f7e232414a89cb237627aa142cc0b03ce12b457e90df0ed21efc464829514d646ec59142239172187c3318222830319646058b2913da2c9c57c8adf0dc60d6c1c887650ed21d4c390930905060a1457483e10cde1aa453383a303022c7c26b846902f213421f0caf906b62c9c59583e10b9619744694663895a2cc42e5848709ca3f321cac65918160bc44ff88b9072a12b44f1828106b607b42e68453104638cc4f385d116d90e561ca89ff1172196460589f115fa1fd40f390df23761da459187bf05290e564ff88b90cb2198c4f88b3115fa079c365839493ff196460582f113da2c9c57c835b03ca09ec4118b6b16211fd64f88a6b03ce139c229952921f20602165c65900ca0b2a32cc0bb15a612b44ee42cb98160bc416590f10b0e162424e847d07bd0b2e1788c0b059653b431f88b90b9a16dc7df463f93da2c9c57c8b1106b6079441142cb89660b2c45c85cd1fa60aa49c28f708597166459489ed164e2be456f86e306b60e4431f812d0eca1d4c3fa82cb055219624fec5cd08a63efa45ccbf31659198e25689ef13e618842e58fd287c327b430f8b2715f22cac2e5835b03ca51e41f087631892198c3f48b1f24ce05e426b88b907cd0a9615282ad1f1525ae13894448447278c11189f291273c9440ac2551f7d1eee5b285cb16d11c2628a80ec8d971da43df88d08d1b30b4a6d4223a1be1d8c3f483630446146493345ef818a09ea178c2f109ae1c24a6385ef01762b4c4ee86e503ce147c3e1876b0d962b2a2f7c0650e12531c34685ef12451c26101896b00ca1e7a381c47b13151a363468acd0d1a0bc4a6384d71616279458381e7102a542458187bb029a1c22346c065187e0bc43cf8a2b0e0611e44c58dd30b62547459b918b0ade17f42fd868d0d0d1c269058adc85e31c2444982f113fa1e7a40acb0b159a187c40a8af093fb28aca638dd313a712044c5d0a520f2127424f859327190bc62d88b371126462c2b785af0b121bbc1788b450b0201944de42f18b62531c4b5898b28ba0bc41858b76938b37e41138ee49383099c13d498b800a080c4ff8b4d1316018c6fc85191be9178e4e0826104aa097c11388331d92178c76d49c193420e9c13085e31b6126f67e4826104aa097c7398f270bc63e4a449c0650f3e224c03285ef040625aa2f7d4c71f92531c1308e7325de00142d88fb91f8e17bc58449a19bda097c6fe499d9f2a097c7e649839066098ca6d489380ca260c4b588929307248c10194c692473e4c1578fca81ff03fc14f4893a16e3e4a432c57121a11b7e73382611f3112862e6937080571b7c0158f9c871b2ca422c8984848b091413ec38d04f7248c13d4245848a53cc9ca831f04fa192c0a191d71126128213ec321057e091404180e704fa31dc51587f884fb0c8418f824505da31d4041800504fa03ac0739501272a53cc4c1803b004e337c2a0850f10ca04940d991bf09de1af402b817a90cb020c073800504fa16c44c1803b19be434c515812510c9265e12e8ec4930721d43c94865833621924b8ce891ff924ce5d5859d1751222e22984e517ed1b561b286d490cb3bbc4454811a25e13bc61147f99266098443240b1800a02c2122cac1048a0c821fac81107ea1fe2496c03726be235a3d6c4572915091612280b1048a1eb413d4897953e09da3d6c7ad07b60c7c122889710ea24b24a0c28f16fa1b145ac82412862179249dc93b08aa111c4ce493b9766267a3dac7b50e211fe63fc901d083e3a4a404c5ff212651323d6c7ad01fa0c7c1228808925b35c43cd88950072458415a854107564832492c3ab0bc91eb6140824586420afc12247a99d6a0984829471f880e40f2122c321024a0912267c7ad04c21c1a122c0eb01c61c7c03a806f015a10cc013809703ae225c18f814305aa248c11f809b012e038c21f80e7000a21d493e848508fe06cc2678683048a249238fc0ad00ea01bc07580e301ce001444b827d21a61c7c43c8433004e027449683190f521b042f283f6925b049438f4793a9f21e4a38fc71f000a039c13e80ad00ea01bc07580e30866009c18f892d0d460e3c49d492d81c6) (ReplayFast.packedGroup 6 0x11d42998613024a081c30e8b7d10e60df2103cc7f112a227c5ac8c0b0456044a0f6cc9b18fe170c65941139066373420f94da8213049405940f38482249202cc059003a0af41c890ab022612240794059822604240f6852507220074163828f00b24b1432a8657040d0e463fb8058845709b4498410987220164089827d003a1fdc140827b04ea09cc10b822b01d204241cac1fd057200f421990ab14e6009a115c059072a07b2089c01d03da0164089822b0ade458c31794db059a045c67884910fed08ae2b785ab0b0e458c15d82e50fed045e08b822b10fd044e089839180b207b41c886b487c32d641724113803a07b402c83950bd209f408982c7007a03ec3fb828104f6085c16d80e912fd044e8b185710bd216c400e82b9007a044c8ac87f704f6085c855802714e60f7a1cbd2a304da4d721cac54f190d0c0601e8857178a0752166c2cd29b50bde13d8281018a09da166c225046209846d64259883e105c1128e4084af12ec2d8425184f60a04070827680c3095c12c8e7880b301640f68061041f149412f82f0824f10f4846858e80c301640f68dd300c2153c1788c7f033e09441f38a3314621674a6f4059824e09f400e85b10bd20b3415382f7041e044c047803d00b2009a17ec227022d083e00e8125059a049c17b820f28160a9c01e80b501221d4202cc03d116a4dcc487805907bd0bde242899d0a323efc12f8f90854f329465386de8417067c01e9356840b03b4140406183da0184178820504be1492102c1ed00c20bc40938dd3095a153c63f8643033e374c256801d06e20ac412883e70a32146c54d8b95054e4f02030c12703da01842b78487040901860f681270416007425680610c8607b4093820b096616c416682f707bd0b360f681270602082e2b88485040b458c6e685191389049e389812703da374c1788205149e29442ce82550a9e3caa102c01d041618d4102420b83da049c61682f0840b07b409382f11ba608143518703072d081609381ed1ba6082c00e834505720dd42a78c7f04a20f9c5158bf126a642ac102425188fe4aec4c584d507ca28aa103c2311c7108161668b74824f049c2b782050b6216ac2c4839507bd081609386350039049e0f68205149e29440938a530b96081c32a82311c75081e0f68205149e049c52985cb29b6166400e8a4f14a6172c09289d706da3e6415c8a53149e0df4103854f182a27520a6c26d02990816093839503da0074128831502920bf46158c2f0b960812128c01d0852049c1ca85e90b6207b41f08c2d29b63e640a6826d04a23cb2214c713024e0e542d885e903da007421483e187c20f7a214c3df057242ac83c868c87c329141f085cb29b62dfc02d912d0f4a423463f8091007a30e21f0cc2f095630821cac1ed0ae2458c34642f783da0bdc01e87930dbe1e944c142f7803a0b1c07d86a308f60f82093c1ed05ee19ec2f484b30c5e16c400e82a3072a1a8c23d812702261c4c64f83e1072e15ec24e43e1803a0b1c33d82a3193e0e5c1e290a50cd2155413d43978b9a29121cac1ed05ee1c4c180c01d0b6217a40f683df0b120c042179079057242aa180c1ed04fa0074522830107231734a6d430196fe016c896910b211a0a043d28c7f012203a42198127004d0bde2d883af0ae216ac2c391631b9a50241ea85e9050209ec69080c50f5609dc8ab93fb011e29ea178cfcf046a37f2103ca21173e22845c142059c76384c102820705ed01866fe8061040e0bc217bc2a30b360e642ab86050ee637ac71687d7057211ec31493611c150bc67e982a31f4a0bc42cd87730c0e18143eb8f711f8618a415c847b1f321a044ce42f19bfa3f4c9578fa485971f4489641ed803a07b445c82f105ee27c416586350b9a49ea165c2f713e20bc40f688b9003a27cc2e5845324f6187c35382ca85ef07b445c801d095a0bdc60594c70c6a0c043aa8a6a8603114c2e684e71162029c46a85d50bae1ee458a8ac70f0a0ef435283e908510bde0f681e7095a22e400e8b3111a222bc3dc86af0fd214a40928a6a85e307b445c801d05e227c417b8655060218d42e68390860327c432a88b91816531c4f985cb06020e462299056860317a4317856f10b21fda17bc1ed13fa22e2178c59903da22e400e84ad03ce173422985f3024a1f8453587bf09ce54a20f6cc0b165227b40f682f10caa195c180814915be157471c42f1964e27b460594c7003a0bc42e68281071e2be45b681e5162216dc43e42f183da2c9c59486e3003a2cac2e5927b0c3e1a2c0928a6683db1c4c3178b271122302ca63801d0b9a0a8c5ea8fa50ae207b2165c1251395088e0938c38829b1324899401d829a00740328222829b01940a642b19f7a08d46fa414d8562053400e82f105960e4417b826588aa00143888265088e257217bc0051b9a080c17b89571f7e0994052825514023c94644826d13e90e461018a0485970014605895513da099437289e7089e02f47df825f04c2438c4f142b18176053410189f0852b11fc4c54285855e3e420a6c065029a0074111c0051f92097c1308f9325de39ca0a6c065003a00140a68223095a080c4c680631bfa268413092ef1b61088e0a682030175053600e814d000a24841788223095a26045fd8265800a225492685df077a110c04383df01960ebc0134223844626120a6c14d04be)) (q (ReplayFast.packedGroup 6 0x74089858b16f6057c0f780150b6200140594113802a16c4002801d04f631542fd82771b9a044c4a28f770ae2452c16682bc88070ae45244113803a046400a85b1003a17ec002827b18aa09dc8a583bf0026044a00ac403002a09f400e911f0812087c2ca83e48813100c13d826d003a1024214cc9708233ddc0594409802a2824201c0151ba5096608f864e802b096400e80150b162dec0af81ef223e09f410f8c9504f609b410b83ff875e31fa12cc0150b164a8c00e8b7b02be07bc88f827d043e03360598c96802b007413e827b002a005c09a882b019a141402e84ff05020f542fd8896802b0074106801504f604dc8f09167226e057c366864501f60a040df85a704ee2d641218241004e046c1ce4015803a09ec13e82590ae200541409409226e07d40628a7b0a2a0bda00ac01d04f609f42fd8015037a073413b851507fd005600e85fb000a09ec106801502be06fc13b914b07ff044c1d7c11f0025096600e82590272073413d820d075d0f8e2b785a50bfa17ec1f14259803a09ec1069137002a057c14081bf0bf6536c13b8dcd2296096408943e38c3211d44258243848609da1d7c84b075e0f7a1dfc11f00390ebe2c483d3122a423404d82768757434c13d43a78886033c8cf4395833e02ca08bc57122c5016605380a512cd00761ca8059003a0a8c08b873d02e60e9c13d8267077e034c1d54117872a01645a2801d075e0e9c07080e907c600fc08b81fd04f61fdc15082750432085c1f28a55225a1d6ca9589df2575045e00e8059022e0e541d782a30d6a09ec13385cd077d0f8e1f382a0877f416c7188f110e5a1cd46c643af80460a8c6fb8fc71f92102439681730e563b8c37d857d25ce3ee21cac117072a15c42d5858722c612942f484b30c5e01641d7873d197645f443490bd07fe0efc53d8abe875f045c1ca85712812458c2f4862f00b200fc3cf82f7011e216c3fb4395822e016400e82a3072a1cf40b9828101a60f8c1d5c2610ace36f46e38e48872b045c2d8862f00b22d1400e82a30f3e0e9c06980e101d20f7c1d5814d072a0ebc1f1ce311e22183c80d43af84aa3b4c4868de2872b41e402d915907290eae07480e102e633c43fb85150922314401943a7822e0a021c8c5eb074d0bf64bd8455160d045e02c811702e60e4439e4023880608cc011414d891e097c12a8f34822f17b402c8117029a09ec13382fd000a22542fe951d166e15c423a858703a60a844de43a781a209da17ec2a11bee3b8c7e385630ffd07b64aa8985062625e20a6c11700b20a84859411780b2045c3fb827b0bc20bf40a683e503da09dc3fc80fd0d061e7417242fd85fa053402c801d022e00fc13d87f70bc204ec1d58277011e03f438242fd829a0f9a0f6d0b9039a442c32482e8829b016400e811707fe00142fd814d094a07b465d827b0e261f9c4be422b89ae453a0f6c895007e09ec3fb813b075609dc04780270a8201720a6c5a50b4e17ec2fe801d00b2045c002889507be09ec3fb90b91282442c13b8b73211a0f4c38d800d26e5045e0028fc91f7209541308f271ce6023c20b8b551f3d016608b80591816374c2148173192d01660a68295022e374c85c842900b2081ca63848b217242543fb8cb4829b045c21481ed045613241368c97029908ae214811703da41e41f194c70456325a103c7f718fd07b66e9814d87ce531a08bc2070ade016400e827d0bfa17ec30c814d022e07b40b98265858a1e4a0f6ca2b0b4a302c64b8dcd229a10ba08bc2070ade016400288950bfa09f42fd8619029a28ac2d28475022e05cc0f6826507be120c1d78b55002e0244a9587b509a623bc17e87132062239420842fd902a29da132d12d16fe54ac068908d0b760b8428241eda0f241dc1ef801716a905ce136827a822f081c2b78059000a22542fe827d0bf618640a68a2b0b4a11d4605801d1b9a536c0b987f703da045c15d82e3039a179413d41ed800a1c448a6826504f505ce0a68c0b00b2536c1038005003a05cc60594db1b9a023c5aa842c82e70bf41d3414d829a01642fd85fd04fa081c2b78005112a531ca8e82a122d6536c2f18686829b146402c85fd040e09f42fd86190ade001444a801d0b4a11d40f6846d029a1e4c0b987f688db1464103856f00b2001444a85fd04fa17ec30c85a508ea11b40f6451980b217ec103856f000a1464a63916b0b5e16146e68589039a110c6584519840e274c13d82070ade016400288950bfa09f42fd86190b4a11d400e90b90a3209dc045893885fb0b1417e451984fa0014047826f0b822d542bf83df0f9e1412103c0590722081a132d08d11da1c4a103c20704ca0a82236d0b90fed099602c85fb0bfa09f41038005112a00742d385a504ca11d429982c7024a10ae2d38005112a169423a842b10e619cc1be442b8bf617f4002889511361fda132c059040e10ac2e080251cb605241328712885f17ec00290050f6a129421e442b80b209f4103801d0afe10ac32587f6885700143888c0b0bf6049464385c3200a0294252848508fe10f457184cd0f6a1f04759442980b20e4600281090039081e02c801d000a042402c8c9b054e31fc2fd85fd04fa001400e81ed040e531c1c8830906661ff408943919456531c63f8895113e192c2b8822b057b10ac20c8832840f0a9c2fd85fd04fa001444a85a70b4a) (q (ReplayFast.packedGroup 6 0x1a72163c0930fa50af63129126852703ec3274279865a0b8a0f6c29307c104d609a81ec84b318d4856425195f20d7c59542379fae3f842058fec844325e49be8980843f26444c4896c841f4acc6608cf0840f1afca9542058e92105420b905883df073417d41a5834a2bfc1ad8ad883ab07bc10281d5144108161868305178d07de4a9883083df02ec5a18313140907561838a50839f04440c48033004d07062389146834b0da41b18aca829b173c332851c82974bc4a09413d8c5618c423a40af8c4a02ba09ac135061e1e9a09ac95b0622259208ac7331435044e1788af1159a0c1c58540f1a82e052a066cb2915f20c1c569401da0963ac42139046802b25f45fd89808027004c00a801d019a4fc41e58280803b0054009827b003a008c078401d802609ec00a801d01e30454140401d81e2005400e82a118fd0076078951d00261bcc84e81bd04f6099c05c8015003a09b408987f717420b8c5ac832b0ae22dcc8024113802603c4379917b002a09f400e8c7706fa0ccc2c085af0ae2542a078c01318ee16942d380130de642740dd917b0bf609ec13380b9002a00741be8b7d0d8a03c400986f304f645ec00e837d225e0054120842b090a542a078c23b040d005600e801304f600540118281036606948df86bb23fa03840fc827d286e22d428a81d4802b004c07885b1000a0052078c01301e200148df81b30d7e06940a683df007a11ec8d484d504160942078c013002b4e0c00a401d803a004c0fb80cd01e2081400993f1003903c60568013003a04f488f811303ee03340eb813511f24d2c07883b9038207bc00288c523fa2dbc0e741efa7e20a020e0c1f70a5a44d435f952b03820f9209ec27b223e044c00981f7019a075c09a88f920ee27ec13b80f10a5a081208ac0c50795007600e801303f2149c27e8013003a07e484e86bb0d7a47f409e8005039e01943fb86b5132a173430d8ff51ffa382c11b8114839f083c52084a11f3104f60098661003a004c13d80c503f2001407691bf0d7e04f40a6c03f022e02d40478250827b004c13e801d000a16c48df86bf0c5e0f7c009827b018a07e407694370a4e001427790e9088224bc23d851513160bda00ec013003a04e69208280822b195c0a489f081e709ec011c6f3234500760098015090a13bc05987932622401200ad12f0501004e00e811904f6099c05c801d01e60a0489b8139026e07d44158115068a004c00a802307fe0ee4048908d227607041f2813d1925008e13d801d01e60a040fa8115019a008a08ac0f3003a033408a814d050239b489b82f7026e41e4221414d822a03cc0098015003a0a04415913703ea04e40e083e5027a05320e0d12d12220bda08ac0ad01e6007406680f128ea0a02078c0cd01e2023c0fa83b881e7007408c81c101e6177c00e80cd039e07bc13d8277003a03cc2ef8115002a087c8e99079131642ac3258213023e159483141ef838207ba079c01d0232070408a8015039e03ca10fc73d18fe45dc8eb8b6e81e7001407941ef822a1e4a0e7c27b0bc2007406681c104ee0454009911f0f2600149e9890307ca1bbc11d90788383004c00289030dde09ec136801d01fa478408a8c57075e0a9a08ac01d0232001400e9127012203340788013002a447c07e93d304f6240c2f086ef04ee07541a086d7022a22fc8d89177160e2bc41e6914e822b0074002801307ca104483c41138382073c0af40f39cb625ec580844f160d03c60ff803d011e4acc09985048027007406680130b6209ec140882b226e04dc09c907701e209dca0489110ae20f7a078c01d00260a040fa882b04fa03343844013803a033400a80050bf6004c13d82770b162dec0af81ef01e245ac2b880f3042e044c8e99177088625ec5808b0714c22bc422783611925044e00288950bf642948eb952108f6212ca9583f481e741dc64a8b6f18fd03c600e80130bf6033413d82770b4e00142fe80f30b162dec0af81ef112a447c08f80b30f2603c41bb951705ba2df2079c01d0b162dec0af81ef20ee32541ff401382e6004a066c1bf22a1004e002801d002a03340098f772172459c8a5917708061fe2009c01d019a001444a8015002607bc08a813d10e2023c0794013803a033413d951d22fa001444a8015229603cc08f8013054e326c1bb823f109645dc09c947f196103ce5b790bc819b007408c827b0b4e001444a85fb0bfa09f400e80cd23c2459c5ac80fb04820962066c01d000a452c13d85a70b4a22542fd85fd04fa033407983bf00260ddc11f8241023a212c09984ff07f632d202ec3c500b903ce15380130236042c163866b0a6603cc23a40cd84de169c2d28005112a17ec2fe83e30c3204d402e83c50d8611d2011c11f06ee04744e34015822609ec15e827504da005413e801d223e03340208c97043e008c1408f7701fa4f4c44c821304f21492011c01d019a01040898023057a005413e911f043e0464110421f8ab6087a110d079008209ec13a826d04e60a0464a91270442007c2a3859327a622648d88301023e12242328f6d0aaa0cea066c01d019a09ec15e826d026e44dc21442f186062eac1858b40819b007400a811304f60af408c826d019a325c01e820d223e2b5c04886d305e21d44a0540cd84f60af413680cc857b374c089c27b022609b415e8c96859b429423d83f4857b) (ReplayFast.packedGroup 6 0x396c2e684c1006a10642cd86051d750e2e1c587f68a6748ac29945e780da09122f2c7bd2329178e883904a8bb7020c009452b89de11a43b6852b0d8a4e62203c2bf080d16ee27192048b3f2bec8608b26896b172452b444f846a113a0c0c06d0301063647584b5150104860568848821f07c40d3810f024206322c6c06d000a28c42298a2e8a873c2c6e38e268a47023c910451986c22ed226eca9b17562fac4448bf8898b2ea454c8be911122fda168d05704c23ae204bc2d1012e075a24ec49d0a3112d622684b514fe0d2454544b586aa0d845c3446784c23c2a181c18b060506360d186f70319119617186ff235d0f4e5bc928707a5113e350844e854b0a945e343f39fd63bb41178e02879f1374535433783fa016c013430ba04e389c291905285df09547af42a5976e11345e540ff84ea2e0204bc097066e4c8c07f406d823201b2124c449179907d6a328ab882f70c2c7f540739532114c54b406d80da039c03980128183319c177407382a607d4036811d065901b60bd80ad018209240fa882b07e601cc0bd80ad04fa2a1c13d806d02a224da0bdc3f302f6038c144c27d0b3d05c6002817082f7047c37a837704f605ec13380b88493056c1f9421d898a176a101d1d304ee0e44a2d4171a2260ffa03cc249051101b608f846701c609f403684852a4d01b60b8846700da01cc03c92b90a8614fc29e800524fa122423f859f02f608741ce820322460f3c478420387a20a948bb820308c90a9615288c112524122152c2a51edd119e0b8801288bf09f40eb43af938202e20b8c11902b605c405683af023a054c0fa832d84fa30420b8c48502b6043408e811f091207d4966837702e20e24100832d10aa119a0b8c45f01c205c222fc3af0dea07fca8b443ba5222dcc1268675099905c613e827b06ee117c0ba831b10ba0dfc1bb8ced138e05c4636827687f32a5c5d383a317cd0fce0fa835b8bde03b2198d4fd29790b36435905282f705d425a40b7964e02be2e48b2a80c7225403180af06b6056c1f3815b0dde20142d285a710e617ec18d80b707be1a6c1c5889b02f649341f9417b821a056408c86ef08f61a4434b83050b1a0f4c00b803307f205ec19882cc86b7018c19040af815e018c86a40af80c622541ad85a50b4e02bc21d831b05a617f42fd814f96fa0a4a057c063064204640a98159023a053c18d838b015e0fd20a7c0630642056c1ef811927e20d6c2d385a50a06225423d85fd10c60c1418d838b021a04740ac8153023222a4057857f05ae09ec46b814f153d0fce1f9884a829f1fec454814f07de226a2aac2551cc10b36441831a80c7047c03142cb8bfa16ea031c12500c5053e1658555211a2d5a031c2bf063e02cc16680b3048a0f7c1d982ed0bc6018c89784ef26221e4a031c0b3173e1c6c6058711099e018c22a804706c2053a2f1c0b3200916fe1c588e307f20fdc16b8242829f2be45e38bbd133e053c51044cb8b7e5272023c4cb008d17066e88851084e52ea2aac88305d6073409f8d55125d113e7098e0d082636d2177c8ab05dd078e227894680c7115455d89d7155a018c0f141d38c92074a206c00d00320f0210dc21b0819146e5088a1a86b74f8c28d425184a22b4a06fc0df06b629b2214c429156e2af426f8ab2850b145414280ba86b7139c5954353925e0f7a158cb9d08aa0d4a10dc21b06b508c61588231046638921aec45506b90be68668563195107262aa82f8838707240e1442d992a10b2214c4e7085116f620d88a689ef05bc36043c38c8e0f0a0e0c4f7038116de37095108487032412145af840226ea2c8c4d707e9163e44a8005123116161968c4284970c3c125457b83fa277a2aec50b114513e636684f884d70c44135455b83ce24220e1c1bb0385126e368849a8aaf0bb45b044dd96461374594455586262dc21e0c3c108d90d9e6dd82351d690d3e43c81a684930d9c124834f14f914ce4b583088a5307bc173452792360e42144c24905122cf2292c0a512d1147646b827e86031af418041d583aa1154a1d4285850a0ab463d451b87ba0f9c028915e8a332aec2708c248a2b521c28a9488850b0a1463d45158caa195c82a44bb89760f9a24ec4e709b22ad2214c4eb08510f0e1e1849c86a716f41a98999069625da282cb5f0956282a06ace8701aa381a21fc16b01390f4639c843f0bce0f4227fca6714d6129c5314127a0f2049a1f1d08d16fe0f8a269c4d3095613fc22b844b182513fe4e484491371134e269845708962ffa269c9bf089226c2264c8e90e7112469868547261d123e0ca818b0a1d122e00893b688e30b4c197830888db0efc221444f87120a6a217c5910c2910ae1bd8389085510b644a92f1094510ae0eb88b70611073e0c981ce88531384613414f80c6053a20acb31165213a45354411a0d6115c22989a888131b9432d4407856a1fea1ffd37708a62f5a1f1c43f087a033c99e43c596920f121e6cba917ee0d9454c43c58f5a26d422489b6877f032c46643b99c52089c78643af83ea0304076418f8532063a1b4c78f06350c0e0a981d6832f0c0c7ba418d832e06340eb435ba016101c74a43418a820baa199c7a31df10c2e11a8e02860f429c8a34305a14a0c6a181c2af1f110c0636286cd0da21a1a17dd0d320f20e4208ac733176e0c5408a42f1882e10147ea40b7816e))))) (q (q (q (ReplayFast.packedGroup 6 0x192c85581430faa0a0c0eb880d02c221e44f589cb03db199c1a58b6723720c9a0b3c00500da1ad403489f10dc6278c03a806f01c603ac073813b029a07fc3fb838b091a142c31e827b04da08640b380270a8215ec65581ed1395059e4f1834913e2059c4e5843f07d208ac4f985cb048617544f383f1194627aa115c06523360dd43898c0b04560d3a0b3c9f10dc6278c0ef816713ce42341f881ed874627aa0b3c9e30692208a034c06900da01d403780e301d6039c09d814d00ca059c1aa812514bd059e036806902ce079c0ed87130cc2297a0b3c06915fa01b43fb81ed02862bd431e84ab0a1604ec002854f03fe01d407381ef07d2150403780e301d6053435a85cd02ce2bdc1f88af3070a1754278824315fd059e2e68afd0dc6059c333824b14be1984389845309b212fa125cafd0956029c0bb8b3f0e26484c57f41ed80da001435a806915fa1b8c03a806f01c603ac0ff838b03ae06d443c8af714be17340538b3f10062bfc8fe871280d301b403a806f03fe001435a83130dd601a40da887916460e8c535406980da001435a85cd00ea01bc09d806d0fee03ac071838b03ae050c16d82e103fe15040f280050d6a1bac18980e7029a019417683490a9e41d4294876907d21d7c0348b310496135c135834706ea07b2125c31300da479459184f11816092a135c00500da1ad407380eb09ae0d1c19c81ed8e260f3c13583f1162901a6002806d0d6a1bac0f2834920ea1d8c3f487650f421d8418987f701d6038c1c581d702862c6c285832300ca0a8c0a2867b0cca1f6c172806912863ff20a6c06d03da05345768ae5062627820a6c06d03fe019400286b50fee0e2c176828f124e075c9eb82e10a9e3054294834306760fa432e834506de0d5c1c78afd15fe2bdc0a68a5e871f0c4c5538b31164629ac2e585ba86af278c4f989eb1396172c271886683db01b40ff838b03da2a1c03680650fee0a3c00286b502ea153c9eb809d067630541f4834506de06a41948311154e295c4ec8a4b0b9613ca194ca25144e273450f814d8dc605320d4c30f062a20d45e78bc30dba05362e584e3118d04ee03681ff00ca1fdc176806f00ea04ec0138329035205340f6c1ed061e0c545c641ed942e0c4450a414d835201d4176806d0fee019409d806f03fe009c0f690b9000a1ad40a28383029a1b8c2ce8315062232044108a1d0cca18f41ab87c70fb2172c2f8435786220c542ea85d7022a27dc84683f10a4d05360d481ed00da19c40d4806d0fee019403a82ed027601bc0ff8027065207b400286b501ce19942e58357029a0c3c1c786610e2635fc22991d8871f0df471189d884d71754226883c829b0bb403687f721722efc51280e706ae001435a85cb00ca01d409d806f03fe009c19481ed029a1c4c330837d1c462a420a6c35708a612a40a641a980da1fdc032807505da04ec03781ff004e0ca40f681a9166209ac5764329865209ea135c06d13e22bf40f282ed0fee42e458d850b000a1ad436e8065054619941a690750eca1d843b187a10fd2172c3ed82e500d22e0c2e885d505ee09ac58a40698dba01a42e9857925390b9658d806d13e204bc30286070c06124c2f28c0b0cc229aa0d4c07505da01b43fb8065027601bc0ff802703da06a457f82ed00da1fdc85c8af50c7a142c03280050d6a09ec2e582e506522b941ab8242865316ac11f828f0d9a1b1ca0a42e5800a17442ea82f715e609ae04d875a84871994371929d0fb220042f886530d0906a6002806d0d6a1b8c03a82ed0fee019409d806f03fe009c0f690b907020c4c4f989e90a1618f413d826b0b9606a417b85ab0472026c4f083290eb6199426b89e7126a17544e585b32382113438941a9a17227a428583810d9a17441728283051e2784332929d0d721d843ac85b703520c9a0ffc20d105d07b60368065000a0e3c0f681ff05ed07b603680650fee0bb4121854d0a7e07b2121c06d00ca0e3c00282f704f601b4032838f00ea0bb43fb813b00de009c0a282430b2e18dc1f0459780da039c03a82ed0fee019409d806f004e026c1c7875b01d60e2c163814505be2a7c31b80d90b2e1542307c06d000a22ca1c2cafb15f22bcc0f383848aa311d441d8242808f011c2a845ef80da001435a8449022a2c5209cc06d0271078e35e82d303c517ae5d68ba511ea2a222f4d26312760c4400a45ab803e003c11f88d68b47056c122414b828a0a02040c181029501fe03f806d01011526071883685eb00dc5e2836b01ca168a10ac57d0f021be438087310f9a085410482f50a91166e35e83688b0f0c849eb831e834f19bc840416b907609fa090c1a702d60482259c0a71519125e24b84b280c7001403144c780da0a02261c48707e912ce1de84af110a110a24bc3bd0d7e1b344c9447997de43045d443c384be53da1a9c3530dd24f821a9cb270dc62ca210ec35307cd0516036814507b24de426383c9171d05160a2806d24fa039c122950a828b49f407580e301ce0fd48028497043a477c2b782ed00da00142d884b30c5e17a41c585ab281221a468383fb08f2161c1e190950986075c0a2830907c21a4c63882bb0f2508762b7900507ea0bb4036800504ce434c43a80b9043a18bc3fb940922c614441f0449781ce49f413d90d310ea1fcc156871b0caa40141fa806d000a18bc35a83f7092e) (ReplayFast.packedGroup 6 0x40613e8100871f09f4289438b84fa143a1c4c27d09710e1613e8432861309f4184438384ea53321acc03906af337c005916086ab1164870434f84fa1bbc3368580869749142349336869309f40028895215a12e409e43478196212219dc93315e10c0e1ff8005196101d613e82bf00ea0ce418d832106062ccc47c433982b20c82194c31328d90c9e09e86a2858f09f41638a8685eb09f417a425b8076096a192c5df21a60e9a107c565041d0c8e020934e861f177c0788cac84f3071413c42f9900e213a0e4c1c90a3628fa035c1451dc201ac07384190f6d0a360278d4b00160a32177c00500da27ba173c4c126210b960ef92f885c3002c03d42cb8bce0a0215ec97b08962c02152c4a500c50a1e5b986230ff62d6a135d3110ff62dca12dc05107ae01fa129c775255d093e05481890a8226ca125ceb50836121476042038ace1e543f2820284870aec99f422b811e42ea101c5cf150907fe0ff8405081e413c0ff84050816121480941ffa066301420d84852075008601085508353006c0d441f784fa21320fac27d107d070e0e381c282ef1bc40bb41e38d9a078a029c053148507be0a2891283db051404141e7832609f43f6408184fa02020ebc6770b09073e1c481f6837300f40e741ab83e222020d4c00d0781064613e82bc81e3162407841778cda520a0b3c1f508a6111c5524163800a002c1ff414d85de415a099c141274501f60488895006e10b403e8133032104fe165862e82770a8c190412b807601fa082c7752551040e2be82f880fb01f464e804b009a0642071c4a3002501568e9839100aa080a06cc13f05c5022601c80d9010601ec13e883f011103660738088817f0a0413d85e104ed0226243848907e901d6137827a80df136426f8b2a80d301b419040498026002e2f3806f020a01a403680e7028a04ac06c80751ee23eb41cd8ee900923efc73c8fcf18fe21ec2b18031111a3ed4044934d0f021c04398800b0e1a0a1c104407580da04ac06c806901ce051403a841f084e3ef47dc8fa71f76120c7e081d108ee3eda03ace6f083639d4241813a80df01a407380eb01c601bc03a80bf196a0804968809b020504ee20f841b1cee39ac7398e7b1cea074423b8e70825701a42184105800a153c05fc06901ce31fa034c06902560c5405f806d00ea01bc07180eb01ce04ec0a6906900ca001435a87f707160bb413d854f02ee20d40b38163214a192c855814308ba1f54288880d0132475c5e180d90cce197c25e8105179e13ec389416780d204ac18a81670bdd058e05f806902560c545df80bf00d204ac18a806d03fe01bc03a80eb01c60e2c0d581d7036a2f0c073813b029a0c8c0bb913d106a059c08a80050d6a058c38983eb035106ae095806902ee20d4036807500de038c07580e7027605341918315227a00142a781ff0d6a1fdc0f783e90352058c38941a998ee06cc27781a882ef01b43fb813b000a153c0348167022a04ac18a80bf00ea01bc07180eb01ce07fc1c5887903ae050c5df866100da019400286b50e260a940f384a906b2172c2658375179d059e034812b062a02fc036807500de038c07580e70276053483480050d6a110c5b683e307662efc09781670cc21c4c0f384a90ab6114c359849482cf01b41f483150646019400286b50fee0bb441a913d02c61c4c8df91fd0d7a059c0d441638dd212a40bb412b817e01a4036807500de038c07580e70276053403280050d6a1fdc1768145144a167409589cd04f6153c1aa816316d6423450e81ab0e26129c7b18ebd04b6416a0d5c3e900da46fc8fe86bd0652059e1f887d482c704ec03680050a9e051403486b5017e289407381150892167475a82531eb504ae03680e7027601bc0718069000a1ad405f8a250b3a41a40a2812b088603643f8412b80da01d403780e301d6039c09d814d017e051400286b503fe01a451287f7071621e40eb854105b605cc04e8143143a18f40958a1f0cce167441086e3070604542ea855d0f8e183c3ec919b0be2172c640412b8b3a2084371838307e2045422485cd0baa3e147ad83250b6502fe034806d00ea01bc07180eb01ce04ec0a6832303fe001435a87f707160c4418780bf13b221e40eb854102e602741f4812b14960fc42f781150baa454c41189c303561e0a095c4b700da01d407580e300de01a4188830f017e2764073813b029a0c8c00286b50cc21c4c96491530e2902fe034831100da0c3c03a806f01c603ac176838b0fee001435a806503fe039c09d814d02ce291c28586eb07062d9c3b487610ebe02fc01385410faa32ac31d86bd0c92292c8ed86670f8e175451f908d07d242743ef8712817f001403686b500ea01bc07180eb01ce04ec0a68b670ece1f743b4875f0ec20d2c0ef816300d20c4418782ed07161fdc03281ff02ce291c28586eb06460e0c0f68a4b101a04ac0dc822b04da1e9404d824f13f202fc08a422b836a0c3c002806d0d6a1bac188809d07e2209408a85ef0e2617542fa84f1096907b63ab850b07061fdc33390d91bca0a0c11c81ed03de0fa43ef85390e2631dc52b41ed8fee0e2c17681d705ce026431d83e30f8e175408a416780da192c85581430faa0a0c0eb880d02c221e452581ed13b101a6036807500de038c07580e7027605340ff8065000a1ad43fb838b05da01a44f1816713d2)) (q (ReplayFast.packedGroup 6 0xcbe01a80311d1d0b960a9815908bd064e1df802703261ce216fc00b112a103417080950991081631d80fd0b320b920e9c2050bc507468cf933d0bfd064e04c845e831316f41978ec2825710446568cb081cb005c00680e501ce2f141c5407d941a102203dc5a300fa49f4244847f090a2aac095800b07ae062403d912f24c63f747f78fed1fca07447f5407b80fa49f424484850256002c0e9818907ae11fc01d80ad00f61e6c0c9894f05be3fa20e9c11f2a4e0faa0c9c07d24fa12242428aab025606241eb800b0d4611fc01d80ad002e013c038894f074a0b7c5988fef0cfa3fb20c4cff51fe2106c7f3412b891249f4555812b009e0e94585407d80fa0f5c1d5407d807606240c986cd0d7e1b1c23f807f002e012c4d2845901ce01f40e94193831200ec12d80ad087a3484236842d0232122a0c4c4850312064c137cffb083e3a1a0c9c41b083a3a2a0c4cfed1fd2109c741408f815a452c0478189032616bc013855304de0e121f5caab24b60a121f0c11f06b10f164b8825f132d05ae028816a85c30b8403f401b801a006c00c943711f5025604a884a80ef01c403b8926876f01b444a88e91aa90ed60f680128763162c5bd909b06b2004a1ccc18b032a117a1a5c4ef06950cbe2de871e83a713348a3829080df01bc0e98b24860f0c2419783e0860312dc8744109813610ec988403f824a49c401f810901d20cb49ab800507b615c4009909b28120bda16fc4d308d628f4225896285bb00fca9b42d985b2210216dc4eb0d9e465215dc607006a1c8a11dc17304750a7e2ca805b07d50a7664089f306262bfa06bc50101ae0192090c1f1022202b42e38120852f1bbc877427f89de44ba13ac6ef00c60eb44c742478dce036e05e80da83af3bac7e8408b9a862f14045828883a7139458f41ab9b82097c6d9416b809611120a8d04b208e3884821904d005a2542083c4851201038e37984ef088d021e306860b07350086047924680230084008906e8043021c0094011810e18c401082bb0c2208041698321011201b42ac80110975021e8378da5052e0cac318861104f6054404482dd0072235a010d06f0042184415d808905be0b4c9d88087091a004a043c0e305763694195802101120b4c0898c7e804309ec100886080230aec00881a706ed00462b986110402008414b80110ab2226449e8202802305ac044861105764ec434c8021020e427c14b801f00220cac2b980e3040231dc1d881ab010e0c041de81d6835710bc326854507fa10f41e28e5a82d718442b9820102d5008630882bb053a008415d832b0ae618449d886990d2a1a3c10081ab048e09fc0e9839102a211d42e2847d0f89091e2b986950c2208042ac84711132080e93e8012804315cc01081ab859e0b7416d81aa804318442b9868f0d2a09ec0e9802081c70a0410186950402038c04484b10bba04f2071c1a70d1e1a541018c9525e203f430882bb053a0cac100856f0bf60e6c23880e31105080e30882bb034e4bc414f41c384de091a0d5c61104020224174855904e9069e28082810dde069c6d240e181c206aa0dbc005112a15620d6c0e70025054613380b9107503d6138942c81df054c0a88012800300043e340898d2a1a3c184402988a6163a004c6bb0dde4ca2001c56f078211d2000c75d0052080c2408089028e06b40a4800325521dbc3ca8009000a080c2b78001094e1424285880b0f5e207423180f50b120b0c24380ef101e16a40d99413060e316a004c1ad25521dbc3ca87790406000c2b780890292051c253803d00021434284850b112a202c3d7881d08c6118407a85890586002407785370c02203c0e18c0907da11d46d29515102d000e0018820835b000c4108827000606dc044814700021ebc1ec81ac836f209c0a28820835b209c000920700a21eba044c50b0a0e4ccc95440038006080c0448003094e001e03681f68007209c2b0802f07321dc437d876f0f2a1adc28481ad036e1aac28582351016118c23080070a6a1dfc2d685a0800300042058202800300a428685090a1600042318461000612a2000c50d0a161e5c37e877b0ee60ed41db852f000112a6003853125b60eda1a5c52b0d7a0d2a253c203090e00a41d484a688171204405434b8d760d2a014c203091200a207ac60901ea4baa0f3c04d0096079a101c4b904061214014420389721f2440c84a9103612d4a98840b0406205c15482af012254cc407889d00da239a25cc819103e12e42108028897312a440d803f103e20643e4867d0a12141c23f880b2a62103c3cc88170f66024497b84ec895312a440c44b588f6202a254c4250052109c242881e894f206c40f842300510f1e0368a0e81b707a406d405d842e01720f9c6e303e50b9637383c705c909d613a827e870f2bf41c38b2889472abc3d482d10ca6326224acee1044a08cc784427d844a08cc78b424f84fa093a249c27d0e2d04fe13e813e80fb09f403e409584fa0252247c27d091d123613e8548890709f4299418184fa0602087c27d021d025e13e809688ef09f448e40ff84fa03fa238c27d08e1053e13e814e837309f40dc429384fa0a4a22cc27d117906ae13e81aa888f09f4471443384fa1d3a1ffc27d17b10fae13e857a87d309f44d9403384fa00ca1f0c27d0c9d0f3e13e8624878309f430c43a784fa16021cdc27d0afd) (ReplayFast.packedGroup 6 0x418493e87f28087002c2b18042809b083c02e404380720b84028902d008600c41008d5b044a160c82b804d08a225544228978809b0894018804b009a040c20c82a30556408407c807a80cf00c41ac8f1b00720b84028902d0b06010c0f68245025e019c7e989e5108a2bc2097c5671bf504b603680051446112450d41118a32059a07cc3990f2103360368005183103161258ec4817304bc18982f8816f0c4c096884e80fb4dbc0b9845b06ee0a0419a85fd01fe0c6a037c23705e23f8c2008fda805701f4037827b04ce02e401581f1016e0314066811103160e3c00940cd83e201b4007801701520b841ad40c586ea01a205bc07d00de09ec01580c503e201b400282670172135c91381212286003400b80b7063e085c17b83412436025a05bc02b035a00ac03e806f00da035c153402b80fa01bc13d84d705021bbc2f080f901ae02dc0159227024a41b42b28293019a0c6415340cd82be0baa015c07d09ae01bc07c80b7031e033406b84890055033613d826701720a0405b888f01ae1784066819904f6099c05c83bb05010666377802b094a32d45718443088d063e03e806f06ea03e419040b7816e0dd41908199035d02de97a827b0502178491381c3125a02da0afc38904ce02e410c832681f3046403e40cd823203341ba80d72376466c1908c0b0f3d033606682970501033627b80e7016f0ff4009406f80fa049403e80b701f213940af806f15f226040f48ad3019a1ab432e921100ba102445640cd82be03e4272825115a602dc57c898103d223f406685cf0d91057e05b8281248201f207cc07d0cc202dc03e89871656115457f811901f2057c4f98b2b02ff12b402e415f83d61bb45ae40b780fa00140368787016e2cac59789f308a6022457f938700b902de3c3806f00fa135c2728005164e1b7403689ed016e2be4044805d03521d943b187a10fd2057c9488c490d0a23f40928ad2811304940d2407d89ae01f406f81b300fa037c26b817f14da137c0448a6482ff01f406f84eb09c20d3c26b805d2a4e2bfc4f9829d0dce04bc25582f88113549c4e584b706a6259c02e84ab011209fc53440898b92115c825407d811201f463b84d7031e05fc14086ef15f219b44488259018642b402e80cd0612187c102417f80da27b40ed8005164e2be4a52870f014e1da439081bb02c205fa0ddc005164e1c3c3b287a100da27b484f805d02bf11742349285162d022603e8c7714cd01f626b851709ce0a64336815f13960174606807d14d2114c3a28517181a01744e581f314c611a485282f480fb017442f8005215a469c12c80c312ce187c0448a5908aa18ec186807d2721057e26b85170532139c036896708aa19b4530815f08d213fc0dd847d03a506ee35190ad068a29a41aa8a5e82bf145c03689670cda057c3518ae3215a0d149f78a6914be13fc1aa415f90be4c6c33684d1037607140af82ed00ba01b44b381eb0c3e18d44d1830514c5057e0af807101290d4e531834b14c90d3e592834b16390b7e01c82de865346549d68538832301b40ac815303210bd63fb831f0f3d053e15a80fb03c6053a16dc65700b9085628a805c841f49ec2ab879e835f06bc00941c38dde083a049c093038500460088948835307941944019803206a2100c22d0429053e100814e84fb53fc2df41e184fa21ea0ebc13708c90706a208bee835f039c21941a781ce0bd2039c28f05c5019e0eb823300cd00ce036831e8053145c0d780050052139c0394029835e135c28b8303034e00cc69080c7000a00a49188869289e222a019c1a70a2e0c0c26b81af018e0b6c1f8816f092607c4019834f0cda32bc0e084990a9607821a7c1af000a222a16dc7390d8e47520f0c5c703e20e3c30b41af834e145c18184d7082206bc33685df16a242b41f78895027a0d3c1dd41af88aa13944d741a788aa114c26c89a7000a2fa206ec0a70a49028605280a712e90176050805d1652037463b81ae81bb01743308b288143017459480a114d6466c5988afd000a26140f485cf06c6498491f8b2281432bf40508b3100ba31dc59440a1800a2614050836105b5017602e8a6b09ce069c596805d14d6145c0f0838d01b9078628b81a706a62cb402e8a6b03c201b41c387c311aa147c22694c718160ef458a43878ed64d4457e407780ee447a0d3c005130a0174535845509ce03764658afc80bb01745968005130a115402e8b2d000a26141fe8afd01ba2cc41b188dc80bb17b41408afd034e0174598836311b501760d3806d15fa145c06e80d704f60b2c190831f070e204c0628375298e302c26b8121028601720d3c00508a62cb206ecafd0a2e102c14080dd11fe43845768345034d037628b827b0816261457e801300be0464376851701ae531c60580dd07d9102e03680d7070e0124a6344098232302a1fec1190ad506be1fe8b2d166229ac57e8409035e2612204cafd06ca46543b187e90366211c2778b2287fb2cb45988afd14d6077c59483fd158e175c45743fd965a29ac57e8b31165246cc4c2806d082a0d948a791f9298e302c22683ed96d62c521dec0c700160ef48e285f907be4aec53d438b87160b820d3c6a9000a069c2bb43eb813635521ddc0c31131079e01d82e0835706ac130825d1c15023e1dd825f2495008601b802118c6079c04743ab8b4a17621d2c5fb0005))) (q (q (ReplayFast.packedGroup 6 0x2dbc176811301ee041c1888b0d14c21b648ca87690e4213ac0518184820f2fe437081e9027204bc83a87690e422a6c09b84eb0146077494c84dd172a058433c828f00e608ec19f40fb998a0a8207bc97b062226b2072c0cf0e71026601d838a812f00a48a7409380da09147894089847e120a029c44f0435010e01f8080804f023c04484ce803b037400f801d00a61224013804300b9009e0138489057e040c4a58acc80a7037400e805301260a341f280c90f4a396a049c0dd003e0074029809307ae122404b805c8127037400f801d004e1e7c244848508fe054202dc04f00b60f92029c3db00260afc02940278082017401380930912043408f829501320394029c3ad22c60c6c2fd82d700a5039604980270912010402e810d052a080c04cc1fd012e145402d912d02a605641f184370325025e1f2828d0a29024e013847f13161214a9391768087026428a40278912336402e82030a29007600f80dd003a12240138043057e0852042c0c31b7501de07d84030656065404980970535010e02180770ca2017203bc48900820b440a6819f03020212021c027059a082c3d4401d81ba0074244904c803b037400f8043003a11fc30f802720923c1c7c0904b1296157c2be848520860e7c30390470cfa103c3138393205e1f9401887950e4e3ac497e85b50601007615f80fb00ee1214604801c80ef412c0368119090a411c207902f052232e2021c0dd0c3e010c013c0f70405007e06e8077003e009c07280f7857e15c402080690642046407b80fb03c6100c09e94090a3903de15f832102320da435e86c5020e0dfa072c077057e11fc00f80790ae207f408b916b06360b3c16b886300a7426c2c581fd057e014c19c85fd07360e64439842a804f039401340998ae245aa013c0dd003e01dc03c927d0082534c31985f7004e0ee423f867f013204841fe83230252065c07b8b5307aa127c28280ba8133007c03b80790132048624286a28133009c00f927d0c6604640604027803e00fc267401f80ee168c13d8077249204840bd80c9057e05cc106827302ea085c190804102b20b941c280270912026400f417580ee048426d817a824349241a280e582e6023a03bc203046212541ac80770912047c1424077840608c4020849506b204640ab8077038e014c13983ff0a8e164c0729253073a11fc244848525221454a93817480ef080c1188041092a013c03f8359023201b4106828900ee06d40bf81210912121428a8175893a05d20bfc23107c212520bad04f04663eea0b5d1d120a504f62fd85fd060d040e159936e81cb1254081835681bb405409e80dd1e7a082c07290148043039c010413d84c23a3a072c25f1fad037612a901481930afc04040c38b4602fe1308e2680871e7c28a904900863c1a058c06d112a03441638390813b2f5480a409589de4c42043c017001e0b82024c0cb237e081c1e5400380060122008c0e50395000e04e8095200a01e4009800306b2001444a85fd0bf60f0404383ab0b86027403c8095000615bc008950b04ca0bca008c0b105c600443c940b1839a02fa04ec0790026000c058409580f2080a043c005000601e42ed404980f2021c0248280810f000c03c83b480e300aca61400380e2000c0368079120a004a038c0790026000c2b7893f010e01b41b5927d00e1021e0368039283101c6a8e83fb2009000e001808700da2254243828110e6469a001c087023201b444a80790ade0b1434a868f074e000c04e911f00e243c404a839b0c5605aa04ec06d02320b1404386950d1e0e9c001856f0022116a001c89504f60ddc13882410005021e2b7811f230a021c31c40799582131c161856f063601e430882b705a606dc2b28da480f32b0418d813700da22542b787470b4a01e4618817e80f301e42b78ac1063604dc3a385a500da225434c88730232030c09e8349021a047416b827b1216235a03ccac10ade0c6c09b874700da225403c85fd0b7101e6618853b015a05fa037c04721d201ba00fc01f019209ea00fc06d002e007c248809d02ea10fc1bb8079032e037474140cf819e0d1a0c7cb3b1d7102061fe81910101062e17e800529e905fe2fe83a482db0294053896d12e623cc4bb416b89f2220c637412186f633148c640d79cca1df47c3408987fa452a006c28115f602240d98b2702d60034a5c802b229d02260068a6905de079426b8089164e05ac1b0914e811313ec2778b2f16420d94344400d805601b406b800d15c2022427e8b2702d6167a044c02b00da035c0068ae1165e0bbc0f2808902da2bac332812082db01b42508ffb1f9a0dbc18c40898112035e036919b01ae2c9c0b5802b218100360068aeb05de07945978665069a0486597802b024105ae0bf82ee82431284902400d80ba05b4036816b165e14041b98587244e09ec006812082d70494177831315aa18841af91870cc22c9a0afc1e506664be2097cbab06ca2a6a006c00d002e085c382410383ae4a8207cc03905c2123c3c8406784c21552026c623288a05aa003c007009a00e403f804f1e3608a4112906103de3f4a026c0f924fa01340338ec7000e091403680a512f503e63f9806781ce001c4824043845a0172003c0070b463f4a003c04305da001c830820f04660172003c3db000e1fca021c039008607d417040439d8e019c1ac8f1b0086) (ReplayFast.packedGroup 6 0xc631780ad0ae211d461e87f90e8629140b380a715021734745402f82e61e4a016d4bb083e214200ec04300760074018827b009e00bc15180350ace00b410487292106097c064826700ee3634044404f809e09ec0058035003a492411a826d10d5013e13d800b003a00bc924826d01ad010e0218030806b00d401882a30087020401d4035806200ec1fe801d0016034c18590530ac6028401a92bb08fe135201ac01d001605ac04e403180160014027803b017e396c0b98467003a1ea42b1823504c200c403680d30142038c15182c90639007602184cf006a0ea400e4043806a010c01d403580d6173401a404587fa00ea01ac03b07fa00ec06e803500da09ec1338051063e002c7138f0b008a534c06982c926d60842028c00b00a203a400d9497076241dc1e7804c80a3037401d800b0b320bb40358005009e164480284250c5e17cc5f187e10fc60f2c07687bf0ed607640f8952928f212ca026c03d049e1504196403b8026002e2f3800a803f00e4170400b801610c400f800b801601ca00fc0e70752017c026803b003d013603691fd001630a40a2805f000a01443e581e08077096c01d90d302c5007e00f802e807701b401d82e1010e058c0268c7e80a30194005802f000a014413d90d30c59019603681e6805f00bc032800b0bce039c075803b028a01b4a808c2905c202642678085078e036413c805d0486128a032ce27005e0ea400e825f1c0500be01780650016039c2f383c7010b001464c804e805f00bc03280e7099e0d14002800b01ce013c06e806b00da279405385cd084629841b7837515e22b9c58681e51051019603585cd1c4d00be017806d00ca37d40408084805f00bc03680f8805f00bc07384ce805f380c01780dd000638a41578bd4805f023c081802f04be389a017c10301ba00bc03585cd20a500be01782c901a6038c12f8f0a8207037416480d31c060224017808f07e63bb4071d42b2469023e002854f011d035e6688e2681771d2c1f340a181a6150a035c0a1000a01b400686b5017609ec13680d7003e0ea40358dcc81af09ec136801f07520014165825724910286002806d0d6a028402784cf19b23262050c005001a01b435a80e704f614f405080bb072e534c06b825f0c65035e0738dcd018701b466c40bb80da023c66c88928143007c1d4806d046249242ba826d0f62023a044c0a11fd63ff420d808881433f647f584171ff9022e01c80e7120a07d40fb82e0811312147fc4083a1ca01661818010806f00dc93e86f30bfe0e0c07e8d9f002200149f8852d22f644bc0de82e9016601640718cb480b307242258958806f1bcc8bd8027006e4fc4002879b248e204201bc6f321260f6429681bf21c9009e00293f1010500869f88502802300440028089004d00460108e5b01420014009803701160042010c01300420162050c013011e0084267408980b200141ca40118022016203bc08f04da3bb202cc27b01120ea400f802b000a01dc02c8661099e02941a280a0812b000c0614089812a000c04480bb0187018c00940bb811202541ec88751cb5025604a85a30185025603b8c9900ee1ea404a805d0cae02ea061c0130046396c136924900ba133c3d480c30ca2041c16840c3899e0d14176800500ee029411040bb84c2412a04ac0771cb605cc05d408980ee025404480c30056108c00f40c3800a01dc72d84cf014a05cc1a280a101771254a6280c2814325e48fc898081132194802951d07ea341c00187f30bfa01dc06e842507ea401404a80051cb6133c12e8a9f10ea0b9c9888b73208a12dc044832b0936035c0ce82a9051613d4050805905fe05b204ac077017640141fa80951cb502ee00283a9003e490402c4077822e187c03b82af1d06043472d407780ee36ec08980bb04a61cba05dc1130ada0ea41978121041101de75b870700ee168c73740779d621954156811301760ae415d8e64809f09ec08980771d36099c082812f009e3ae43c58bd51cde0abc0c781031d05013e09780770252099c03b8e9b020a044c1d48039009e01fc00183dc825f044c03b83a9025e0f7c2d88366825f01dc74d8267020a131c1ac41059c8e0414113892b0b4636ea082c105022501de03b801300ee39bc758814b1d6a08cc16d40778596044c2b680771b76396c3d28e47050210d4036813a8253044c1d48e9b065e01dc6dd92d70e161ddc9544105a65a041439b4077822601dc2b683a9065e04a47378315061a47da094c14719b2133a090ce5b044e05cc72340779d6201dc08bceb902260ea42614077828e044c03b8e6f029236ec156835912562f5203bc14700ee09146dd81131d6e097c15d82271d0639940818e4680ef044c30f8bd50546063c72d8077099d044e00e84ce821b3ae408686010c0e3994195846e821b3ae4089801d021a3ac2089c01d057e3adc08984211d65044e0d18eb1022611ec75741139d720074302810d259a01dc33d818f034104362b48e6f021a1954156878c821b05cc495410784f609c400182c1020e22642638320820f0b041bf80fb82321ec2039c2a100da0a04150807301ee4fc4002899b08aa2e9a039cb6f0542044c17680fb026e00140b991e100e603f4a8e824d06d6004a07dc2ed011e396c0d3801281ef03ec150806d01ee041c22a8bf0820f03ec188818a81f70a8409c806d01f6)) (q (ReplayFast.packedGroup 6 0xdf4085807302360ae403b806707d60d0a007c5df0032003c170807d0025003e00f85df0032003c377805f02460dfa03ec01f0bbe006415f807d063a0afc377837f032a0de42ef806f0122023c04d8477001101f615f801f0dde42d200fc5df0bfe006400f8097023201d416f801280eb0afc03a827b00fa0e4200fc5df0bfe169c2d280190132007c009814f012a1294656828701121e4a04ac5df0bfe006404c801f0129027600180628133177c2ff801901de0264009803907b2055c13d8325016102662ef85ff000609ec15287e6812f336400f801281271bbc8d181d0803b0ff400e4091875e033a047c3af01c9000600082b080fb000403e408d800204aa044c00105b9021e1d78274810b00042f4408180020af203bc3af124d01ce1d78c4680df0ebc424406d875e2582035c0010f6901a600081d480cf0ebc1df405f875e088a02bc00112dd0156000821e809f0004931401580020052026c00122a901260008134808b00043884043875e257a01fc3af11d100f61d788a880770004a01402f875e212a00ec0010165006e0008280802f00040fd400d800225e2005c00112f500164c08001808a00bc01d806d06420c7c00b80e9000250dc13d803f000a16c4056800b007a013419680910286423410e4001802e0034021801b003a0014088802f1cda1d6c95d8000802f030c01d400d8056012400b8005001a00bc04f801b003a01b42298af913da299c59586eb030e1a7c569837115d1012600e801b005e50dc002913b018e062c006809f00da114c57c89ed14ce1bac1d181870d3e03a413d8b1f15a62ba45b58068802f19ec00d80df00da006c5cf8017047219ec002800d005e027c01d82ed003a2904229867b15f202bc39d87ee802f19ec017809f003600ec176806d173e005c57c8a6706ca1fbc3b4872118f2060c574816102ca2c7c33c8c1d2111005e00280170019010e00580308003002c1f38000805f0154017803a8063010c11a808880530cc43288032803747f400d4001800a0004014401b836600ec0618005003600a40188a8309de1214005800507ce18bc037403180760154036831f051e46fc35e86bb067e0cf40e2817300ad006e00d84d700760bb4000804f00be01549d7836500621da404f947c8037000402f804f00aa002c0fc80ad0036019c024822280d342243fd828f039d019e2e4801d08921b74018809f025a076c1b68b3f09de2ec202fc01d00be11240338a8a80bf01b402f801d08922744033c05509de019a02fc04f00aa00740f2844909de00ec176806710a62a82027c0550062013c5498ac300da276c01d82ed003a112455484971562057c1d984ef0e81013e277805f009e2ee4033805480bf01541b0805e80cf46fc35f86bd001600c4a95844121d204fc05d405f807600c404f81df09ae0bb4367945e8003017c239800080bf007402f806900d6019c01d82ed00da11245148bd303ca214a035c44917b501a602f800500d61f2c034406b8002017c01d80930e820ecc03386eb05da01b448f8a3517da2fe40af8be5079203841d18a9c80d300043c380010076024c3a08a2d013e031c033805f03f20bb4034806b01560a7c293827a80d701b44e78a950336480a034c17d06ca222436a84dd160a1abc43b406780be000401d801d00da001450c8bad089217245d18093013e01a454484eb03b616c45d58067033617aa033c00509de019a034c4fd0365019e19d905e80cb0b04618405fa3fa000600e830300020156034803a800300ec000802f857e00ba00bc45300390006443801d08a6529c3758017007a000200bc0c7002e023404880a92a560f441fc86c723c5000601d801d294e0bb42c683a10ec21d5c22980b500aa05040004055818e07c41f4852102de05a43a09259066e149a000c01d08a62f7c05a81f10b9a00eca5382ed0b1a0e843b287530ec2031c0e2854116ea190409882830002434c8468055020209ac115810880031bac1c0809f0a462cd42eb82690002237c5c84051822a22ea027c01d000a092201ac0351d0d010e7018e0b082e37fc20d84851c0d00d620f841d090a3fea019c06711ed00a6140802900662ea401a8a9917de1bb41d18be8806b00cc00e800b03e2163c0b880a900520c0c0dc8740806700d45d48661153200a45f484e303be222419483650826480a014c029006600d663b8bf68067131c014834b17c22ea45188bf509561b6c05c4029975200cc0148bef08aa2fd44678a3102322932019c02917de1154870803317ee00d43f58a98806b46ec0e04033805223745f7402993562ea40198bf723fa00a2019c9ab00da28c40198035024a2d3a01ac06d146200cc0b7835f036207c40368a31003a002c2c78bef060605c404b8493015602a40994029803a2fbc0668ba901ee00a423c403383ca1b8433d83cd20ea1da43908a99006600d45f784e9030900d654c8033111219ec26281e50dc20f3483a87610eae1d943d08719069613bc5f08bf50e7e4a14255845d016e4a441459289172500ce0538a98806300ec017c033005e002c53d86f5021e01b4164886d0062002c1ad81f9003a0014069879301ea2dcc3ad818d078a06ac48b800d07863bd49da80e28063002c1ad81f900da29ec0178a030dea21b4087801d000a16c4317879301ea2dcc126875b002e00c41ef82b507a5) (q (ReplayFast.packedGroup 5 0x3f4004801902320c6c9f8800300260f8c02c805b0126030410980308033056c0044007804a005c001801d00321944003841f080a3ab2012c003003a1a0a011c6f3120e005e00b80090046009c8974023800600744329004802f005c00885fb0012000c0128023011a03c423d8304804f121404e402580120ad400885fb0006047c18f8023011a22fc5bc80f08047005c2428022802f004400480790006005c2b888650b4a021c23f8043004e049401240278006005c43285a50ae211fc021800900f2021c008800900060c8408c80258852009200bc0090006005c01180591aaa20b4065803f00be0c8200bc00900f2000c00b806300b1009600e818880470274004c00900020044001801d196602149f880490896014200fc18b00e1004e00e802c801b00742e040098042004a001c011003a000c0068009013642545b988c3101200046cf818b1ba62144a5d8263122e1e742cd836f00ad00260068003002200743c980250662008c0008d9f2126062c64b822f04f60b6486982fb221200241608317003e0132011c00d0006004400e8023192e03cc00a4023801a00743c989070dde009c11e80fb0022007413d8023001e013a013c00d003a1e4c13d83310022008c02789070dde009c1fb400d805e0074014800d09b61e4a017c02f003a00a4006879304f617ec2fe8079002209f401980590b4e169401e839b01fe1cf432582d304ee01ac0e38119114900ce91f8177047900be00e8029001a1e4c13d839105f60b5413d80d1073201d2014c00d212a22345b99311087205e41728407064100360098003802200740108001212a003493e80030e7a00cc0148c7f006e1954027402980c60082006c01d0042000484a879300220cc4006824502ba09ec0aa93f1120e1c74377804f07f6009e032801e801b00840008011003a31fc01b8084800b00344098004804300e403f804b0076009c041401d81160074009401f8066194439e4019843607fc35880c4802f0004187400f80521cf2000c001006a00bc010800f003e1bbc37986bb0bbe0064008805f095e005c023804108fe121403d806d08523fc406a8044802f0d7402a4001803e1bcc0108035002e00bc00786ef0d7600440658d55260e0fc4000842910de09ba01ac02f0042007c3798011006a032c6aa809b024a01a40108321001e018201ac5df003201ba017c5df003254ac03791ac8043177c08c811d1866177c00c801f0de61bbc01080670232003c35d8011023e00bc1db83f1260e10a41a8803480cf007c377811d0232177c00c802118660fd2010c119004200bc1f883b6801f007c37786bb0bbe0064007811906fe) (ReplayFast.packedGroup 3 0xd80230006002400c800f062e000402c8127004200340024001801e4fc40008007009e0042003c005001200640078317002e004400383e520f2004a003c01d000640140088489000d0016004800f05da0174005800127e200540158005014a001400f8b11048e2be200fc6e51026210c05e8af28017003c004811900ba005c176801f00162bc45308d9f0dce028c04080db1601003e0048245004a008c0008017000600740089005002a013c00981730912003a012c01701e60044012801700060164a6383e30025003600b8003003a014c242800c803300641908008803300449f88019002a00040c54019802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32460 : (runProg 6 (evenMask 217) (s32460,get4 s32460 0) p32460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R Z7734 u104 104),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4971,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1925 38),(R Z5826 u124 124),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2912,Z6831,Z2912,Z2912⟩⟩,⟨⟨(R Z191 u84 84),(R Z4206 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5134,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6087,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3196,Z6984,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z447 65),(R Z4540 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R (R Z5269 u36 36) u84 84),Z1404,Z1404⟩,⟨(R u106 Z2393 106),Z6496,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3328,(R Z7368 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z694 u10 10),(R Z4780 u84 84),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5643,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2608 49),Z6663,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3651,(R (R Z7613 u104 104) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4008 u96 96),(R Z7768 u118 118),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z5008 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1941 38),Z5859,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2978,(R (R Z6864 u104 104) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u22 Z261 22),(R Z4326 u96 96),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1287,Z5167,Z1287,Z1287⟩,⟨(R Z2238 u108 108),(R Z6266 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3227 u118 118),Z7008,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u74 Z502 74),Z4628,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R Z5304 u84 84),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨Z2478,(R Z6551 u108 108),Z2478,Z2478⟩,⟨Z3456,Z7424,Z3456,Z3456⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4857 u96 96) u124 124),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5706,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),Z6700,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3719,Z7648,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4078 u96 96),(R Z7817 u118 118),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1064,Z5042,Z1064,Z1064⟩,⟨(R Z2027 u104 104),Z5984,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),Z6922,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4408,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1327,Z5191,Z1327,Z1327⟩,⟨Z2326,Z6320,Z2326,Z2326⟩,⟨(R u127 Z3251 127),Z7031,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4704 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,(R (R Z5532 u36 36) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2528 113),(R Z6584 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3536,Z7450,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z745 79),(R Z4892 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1798,(R Z5742 u96 96),Z1798,Z1798⟩,⟨(R u113 Z2744 113),(R Z6729 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3763,(R Z7672 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z155,Z4138,(R Z7852 u118 118),Z155⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z5063 u36 36) u84 84),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R Z2104 u42 42),Z6038,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3126 63),Z6945,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4490,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1387,(R Z5244 u84 84),Z1387,Z1387⟩,⟨(R u38 Z2357 38),(R Z6443 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3268 63),(R Z7336 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,Z4747,Z618,Z618⟩,⟨(R u22 Z1514 22),Z5577,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2544 49),(R Z6624 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3614,(R Z7477 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z762 15),(R Z4925 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1867 u104 104),(R Z5776 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2841 127),(R Z6786 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3831,(R Z7705 u104 104),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,Z7744,(R u1 Z12 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4977 u124 124),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u38 Z1929 38),(R Z5830 u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2932 49),Z6836,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4216 u36 36) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1257 u17 17),(R (R Z5138 u36 36) u96 96),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6095 u118 118),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3201,Z6989,Z3201,Z3201⟩⟩,⟨⟨(R u74 Z486 74),(R Z4550 u96 96),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1408,(R (R Z5274 u36 36) u84 84),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6512,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z7380 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u74 Z702 74),(R Z4815 u96 96),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5659 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6675 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3677,(R Z7617 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,Z4036,(R Z7792 u118 118),Z35⟩,⟨(R u18 Z974 18),(R Z5013 u36 36),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u38 Z1948 38),(R Z5868 u124 124),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2991 u42 42),(R Z6868 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z275,Z4346,Z275,Z275⟩,⟨(R u18 Z1297 18),Z5171,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2249,Z6278,Z2249,Z2249⟩,⟨(R u63 Z3234 63),Z7013,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4642 u124 124),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1471,(R (R Z5308 u84 84) u124 124),Z1471,Z1471⟩,⟨(R Z2503 u108 108),Z6559,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3488,Z7430,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z726 15),(R Z4864 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R (R Z5714 u36 36) u96 96),Z1712,Z1712⟩,⟨(R Z2694 u124 124),(R Z6711 u118 118),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3729,(R Z7655 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4090,(R (R Z7824 u104 104) u108 108),(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),Z5047,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z2033 38),Z5996,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3062 127),(R Z6927 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4422,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R Z5222 u84 84),Z1341,Z1341⟩,⟨Z2339,(R Z6344 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3255 127),Z7295,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z585,(R Z4716 u124 124),Z585,Z585⟩,⟨(R u22 Z1502 22),(R Z5543 u36 36),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2532 113),(R Z6596 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3560,(R Z7454 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z749 79),(R Z4901 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,(R Z5749 u96 96),Z1809,Z1809⟩,⟨(R u38 Z2767 38),Z6769,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3771,(R (R Z7680 u108 108) u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4158,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1153 u24 24),(R Z5070 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2110 106),Z6060,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3151 127),Z6972,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4502,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1392,(R Z5254 u84 84),Z1392,Z1392⟩,⟨Z2364,Z6456,Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R Z7341 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4754,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1518 22),Z5583,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2549 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3618,(R Z7486 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z766 15),(R Z4931 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z5780 u36 36),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z6791 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3847,(R Z7714 u104 104),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R Z7750 u104 104),(R u65 Z21 65)⟩,⟨(R Z938 u17 17),Z4983,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u38 Z1933 38),Z5834,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2947 113),Z6845,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4238 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1264,(R (R Z5146 u96 96) u124 124),Z1264,Z1264⟩,⟨Z2204,Z6248,Z2204,Z2204⟩,⟨Z3213,(R Z6996 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4566 u36 36),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1412,(R Z5288 u84 84),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6532,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,(R (R Z7390 u108 108) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z706,Z4825,Z706,Z706⟩,⟨(R Z1628 u24 24),(R Z5668 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3688,(R Z7636 u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4056 u84 84),(R Z7799 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z984 18),(R Z5018 u36 36),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1984,(R Z5872 u124 124),Z1984,Z1984⟩,⟨(R u106 Z3008 106),(R (R Z6876 u108 108) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4366,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1311 u10 10),Z5182,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6286 u118 118),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3239 63),(R (R Z7017 u104 104) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4678,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,(R (R Z5312 u84 84) u124 124),Z1481,Z1481⟩,⟨(R u49 Z2511 49),(R Z6564 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3496,Z7435,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z734 15),Z4877,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1761 u102 102),(R Z5727 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2698 u84 84) u124 124),Z6719,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3739,(R Z7662 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R (R Z7828 u104 104) u118 118),(R u65 Z118 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5052 u124 124),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2040,Z6008,Z2040,Z2040⟩,⟨Z3085,Z6935,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z346 79),Z4450,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R Z5229 u84 84),Z1370,Z1370⟩,⟨Z2344,Z6412,Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R Z7300 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4730 u124 124),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1506,(R (R Z5549 u36 36) u124 124),Z1506,Z1506⟩,⟨(R u113 Z2536 113),Z6608,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3574,Z7465,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z753 79),Z4913,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1815,(R Z5762 u36 36),Z1815,Z1815⟩,⟨Z2806,Z6775,Z2806,Z2806⟩,⟨Z3797,Z7686,Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z176,Z4174,Z176,Z176⟩,⟨(R u88 Z1159 88),(R Z5104 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2116 106),Z6068,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3162 127),Z6976,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4516 u36 36) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1396,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1396,Z1396⟩,⟨Z2377,(R Z6468 u104 104),Z2377,Z2377⟩,⟨(R u127 Z3293 127),Z7349,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4762,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1533,(R Z5600 u96 96),Z1533,Z1533⟩,⟨(R u113 Z2570 113),(R Z6644 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3633,(R Z7576 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4935 u84 84) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,(R (R Z5784 u36 36) u124 124),Z1912,Z1912⟩,⟨(R Z2881 u24 24),Z6820,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3858,(R Z7723 u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3982 u84 84),(R Z7759 u108 108),(R u65 Z25 65)⟩,⟨Z961,(R (R Z5002 u36 36) u96 96),Z961,Z961⟩,⟨(R u38 Z1937 38),(R Z5855 u124 124),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2956 113),(R Z6856 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4248 u84 84) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,(R Z5154 u36 36),Z1274,Z1274⟩,⟨Z2230,Z6256,Z2230,Z2230⟩,⟨Z3222,Z7000,Z3222,Z3222⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R Z4578 u36 36),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5300 u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2465,(R Z6543 u104 104),Z2465,Z2465⟩,⟨Z3434,Z7396,Z3434,Z3434⟩⟩,⟨⟨Z711,Z4848,Z711,Z711⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5683,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z6692,Z2647,Z2647⟩,⟨Z3701,(R Z7641 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4068,(R (R Z7810 u108 108) u118 118),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1023,Z5031,Z1023,Z1023⟩,⟨Z2016,Z5956,Z2016,Z2016⟩,⟨(R Z3013 u124 124),Z6882,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z300,(R Z4384 u36 36),Z300,Z300⟩,⟨(R u74 Z1320 74),Z5187,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2300,Z6304,Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R Z7021 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4688 u124 124),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1492,(R Z5510 u96 96),Z1492,Z1492⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6575 u104 104),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3506,(R Z7442 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z741 15),(R Z4881 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),(R Z5731 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),Z6723,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3759,(R (R Z7668 u104 104) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4116 u124 124),(R (R Z7844 u108 108) u118 118),(R u65 Z129 65)⟩,⟨(R u22 Z1085 22),(R Z5059 u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2050,(R Z6022 u118 118),Z2050,Z2050⟩,⟨Z3093,(R Z6939 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z375,Z4466,Z375,Z375⟩,⟨Z1377,(R Z5234 u84 84),Z1377,Z1377⟩,⟨(R u38 Z2350 38),(R Z6424 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3264,(R Z7305 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u74 Z603 74),Z4738,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1510,(R Z5564 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z6619,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,(R Z7470 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z758,(R Z4919 u124 124),Z758,Z758⟩,⟨Z1854,(R (R Z5766 u36 36) u124 124),Z1854,Z1854⟩,⟨(R u63 Z2826 63),Z6782,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3826,Z7694,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z185,Z4186,Z185,Z185⟩,⟨(R u88 Z1218 88),Z5114,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2168 106),Z6080,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3166 127),(R Z6980 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4532 u96 96),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1400,(R (R Z5264 u84 84) u96 96),Z1400,Z1400⟩,⟨Z2384,(R Z6486 u118 118),Z2384,Z2384⟩,⟨Z3318,(R Z7357 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4773 u84 84) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5627,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2596 49),(R Z6651 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3642,(R Z7590 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z793 79),(R Z4964 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),(R (R Z5788 u36 36) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2885 u24 24),Z6825,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3863,Z7727,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R Z7739 u118 118),(R u1 Z5 1)⟩,⟨(R u22 (R u18 Z875 18) 22),Z4973,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R u38 Z1926 38),Z5827,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2914 49),(R Z6832 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4210 u84 84) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1235,Z5135,Z1235,Z1235⟩,⟨(R u106 Z2179 106),Z6088,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3198,(R Z6985 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z449 65),(R Z4542 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,(R (R Z5271 u36 36) u84 84),Z1405,Z1405⟩,⟨(R Z2398 u102 102),Z6500,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3351,(R Z7370 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z695,(R Z4781 u84 84),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5648 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6664,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3661,(R Z7614 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4018,(R Z7769 u104 104),(R u65 Z30 65)⟩,⟨Z969,(R Z5009 u96 96),Z969,Z969⟩,⟨(R u38 Z1942 38),(R Z5860 u124 124),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2986 u42 42),(R Z6865 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4328 u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1288,Z5168,Z1288,Z1288⟩,⟨(R Z2240 u108 108),(R Z6268 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3228 u118 118),(R Z7009 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4634,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1447,(R (R Z5305 u84 84) u124 124),Z1447,Z1447⟩,⟨Z2479,(R Z6552 u108 108),Z2479,Z2479⟩,⟨Z3458,Z7426,Z3458,Z3458⟩⟩,⟨⟨(R u74 Z716 74),(R Z4858 u96 96),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5709 u36 36) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u36 36),(R Z6703 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3722,Z7649,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R Z4080 u96 96),(R (R Z7818 u104 104) u108 108),Z88⟩,⟨Z1065,Z5043,Z1065,Z1065⟩,⟨(R Z2028 u104 104),Z5988,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3056 127),Z6923,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4414 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u74 Z1330 74),(R Z5192 u124 124),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2329,(R Z6322 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3252 127),(R Z7032 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4708,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R Z5538 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z6588,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3540,(R Z7451 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z746 79),Z4893,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1799,(R (R Z5745 u96 96) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2745 113),Z6764,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3764,(R Z7676 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,⟨(R u22 Z1096 22),(R Z5067 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2105 u42 42),Z6040,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3127 63),Z6962,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4494,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1388,(R (R Z5245 u84 84) u124 124),Z1388,Z1388⟩,⟨Z2358,Z6448,Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R Z7338 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4748,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1515 22),(R Z5579 u124 124),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6631 u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3615,(R Z7480 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4926 u84 84) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1868 u108 108),(R (R Z5777 u36 36) u124 124),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2846 127),(R Z6788 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3832,(R Z7710 u118 118),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3879,Z7745,(R (R u1 Z18 1) u17 17)⟩,⟨Z917,Z4978,Z917,Z917⟩,⟨(R u38 Z1930 38),Z5831,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2940 113),(R Z6837 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4222 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1259 u17 17),(R Z5140 u96 96),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6096 u118 118),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3203,(R Z6990 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u74 Z488 74),(R Z4552 u96 96),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1409,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6516 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R (R Z7381 u104 104) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z703 74),(R Z4816 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5660 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6676 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3680,(R Z7626 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4038,(R Z7794 u118 118),(R u1 Z36 1)⟩,⟨Z978,(R Z5015 u36 36),Z978,Z978⟩,⟨Z1977,(R Z5869 u124 124),Z1977,Z1977⟩,⟨(R u106 Z2997 106),(R Z6869 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z284,Z4350,Z284,Z284⟩,⟨(R u18 Z1299 18),Z5178,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2252,Z6280,Z2252,Z2252⟩,⟨(R u63 Z3235 63),(R Z7014 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z512,(R Z4644 u124 124),Z512,Z512⟩,⟨Z1478,(R Z5309 u84 84),Z1478,Z1478⟩,⟨(R Z2504 u104 104),Z6560,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3489,Z7431,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),(R Z4865 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5715 u36 36) u96 96) u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6712 u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3732,Z7657,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4092,(R (R (R Z7825 u104 104) u108 108) u118 118),(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),(R Z5049 u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2034 38),Z5999,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3063 127),Z6929,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4426 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R (R Z5224 u84 84) u96 96),Z1364,Z1364⟩,⟨Z2341,Z6348,Z2341,Z2341⟩,⟨(R u127 Z3256 127),Z7296,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z586 u10 10),Z4718,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1503,(R Z5545 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6600,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3564,Z7458,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z750 79),(R Z4904 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,(R (R Z5750 u96 96) u124 124),Z1812,Z1812⟩,⟨(R u22 Z2768 22),Z6771,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3773,(R Z7681 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4168,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z5071 u84 84) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2112 106),Z6062,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3152 127),Z6973,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4506 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1393,(R Z5255 u84 84),Z1393,Z1393⟩,⟨(R u38 Z2368 38),Z6460,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3273 63),Z7342,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4756,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,(R Z5584 u124 124),Z1519,Z1519⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6639 u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3619,(R Z7488 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z767 15),(R Z4932 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1873 38),(R (R Z5781 u36 36) u124 124),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2852 127),(R Z6816 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3848,(R Z7715 u104 104),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R Z7751 u104 104),(R u65 Z22 65)⟩,⟨(R Z940 u17 17),(R Z4989 u124 124),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u38 Z1934 38),(R Z5835 u124 124),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2952 113),(R Z6846 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4240 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1265,(R Z5147 u96 96),Z1265,Z1265⟩,⟨Z2212,Z6252,Z2212,Z2212⟩,⟨Z3215,Z6997,Z3215,Z3215⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R Z4568 u36 36),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1413,(R Z5289 u84 84),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6536,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,Z7392,Z3397,Z3397⟩⟩,⟨⟨(R u74 Z708 74),(R Z4827 u96 96),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1629,(R Z5669 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3691,(R Z7638 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4062,(R Z7800 u104 104),(R u1 Z42 1)⟩,⟨(R u18 Z985 18),(R (R Z5019 u36 36) u124 124),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1990,Z5902,Z1990,Z1990⟩,⟨Z3009,Z6878,Z3009,Z3009⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4370,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1315,Z5183,Z1315,Z1315⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6287 u118 118),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3241 63),(R Z7018 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4680,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1482,(R Z5429 u124 124),Z1482,Z1482⟩,⟨(R u49 Z2514 49),Z6567,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3498,(R Z7437 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),Z4878,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5728 u96 96),Z1765,Z1765⟩,⟨(R (R Z2699 u84 84) u124 124),Z6720,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3745,Z7664,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4106,(R (R Z7830 u104 104) u118 118),(R u65 Z126 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z5053,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u38 Z2044 38),(R Z6011 u108 108),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3086,Z6936,Z3086,Z3086⟩⟩,⟨⟨Z353,Z4454,Z353,Z353⟩,⟨Z1371,(R Z5231 u84 84),Z1371,Z1371⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R Z7302 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u74 Z594 74),(R Z4732 u124 124),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1507,(R Z5550 u36 36),Z1507,Z1507⟩,⟨(R u113 Z2537 113),(R Z6612 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3575,(R Z7466 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z754 79),Z4915,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z5763 u36 36),Z1817,Z1817⟩,⟨(R u63 Z2811 63),Z6776,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3799,(R Z7687 u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z178,Z4176,Z178,Z178⟩,⟨(R u88 Z1161 88),Z5109,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2121,(R Z6075 u104 104),Z2121,Z2121⟩,⟨(R u127 Z3163 127),(R Z6977 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4522 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1397,(R (R Z5260 u84 84) u96 96),Z1397,Z1397⟩,⟨Z2378,Z6472,Z2378,Z2378⟩,⟨(R u127 Z3298 127),Z7350,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4764,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1536,(R (R Z5606 u96 96) u124 124),Z1536,Z1536⟩,⟨(R u113 Z2575 113),(R (R Z6646 u104 104) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3637,Z7577,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z788 79),(R Z4936 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,(R Z5785 u36 36),Z1913,Z1913⟩,⟨(R Z2882 u24 24),Z6821,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3859,(R Z7724 u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R (R Z7761 u108 108) u118 118),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z5004 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1938 38),Z5856,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2958 113),(R Z6858 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4250 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1282,(R (R Z5155 u36 36) u124 124),Z1282,Z1282⟩,⟨Z2235,Z6260,Z2235,Z2235⟩,⟨(R Z3224 u118 118),(R Z7002 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4582 u36 36) u124 124),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5301 u84 84) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2471,(R Z6544 u104 104),Z2471,Z2471⟩,⟨Z3437,(R Z7397 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z712,(R (R Z4849 u36 36) u96 96),Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5694,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2654,(R Z6695 u118 118),Z2654,Z2654⟩,⟨Z3703,Z7642,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,Z7812,(R u65 Z65 65)⟩,⟨(R u22 Z1025 22),Z5032,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2019,Z5968,Z2019,Z2019⟩,⟨Z3018,(R Z6883 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4390,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1321,(R Z5188 u124 124),Z1321,Z1321⟩,⟨Z2312,Z6310,Z2312,Z2312⟩,⟨(R u127 Z3248 127),(R Z7025 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4692,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,(R Z5519 u124 124),Z1494,Z1494⟩,⟨(R u113 Z2525 113),(R Z6576 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3527,Z7445,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z742 79),Z4889,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),(R Z5738 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6724 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3760,(R Z7669 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R (R Z7846 u108 108) u118 118),(R u65 Z130 65)⟩,⟨(R u22 Z1086 22),(R Z5060 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2055 u36 36),(R Z6023 u118 118),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3094,(R Z6941 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R Z377 u24 24),(R Z4470 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1381,(R (R Z5236 u84 84) u96 96),Z1381,Z1381⟩,⟨Z2351,Z6428,Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7332,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4740 u96 96),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u22 Z1511 22),Z5573,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2541,Z6620,Z2541,Z2541⟩,⟨Z3594,(R Z7471 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z759 15),Z4920,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1860,(R Z5767 u36 36),Z1860,Z1860⟩,⟨(R u127 Z2834 127),Z6783,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3827,(R Z7695 u118 118),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4188,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5125 u124 124),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6082 u108 108),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3177,Z6981,Z3177,Z3177⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4534 u96 96),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1401,(R (R Z5265 u84 84) u96 96),Z1401,Z1401⟩,⟨(R u106 Z2386 106),(R Z6487 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3320,Z7359,Z3320,Z3320⟩⟩,⟨⟨Z669,(R (R Z4774 u36 36) u84 84),Z669,Z669⟩,⟨(R Z1549 u96 96),Z5628,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2597 49),(R Z6655 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3644,(R Z7595 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R Z810 u96 96),Z4966,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1920 u102 102),Z5823,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2892 88),Z6826,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3864,(R Z7728 u118 118),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R Z7741 u104 104),(R u1 Z7 1)⟩,⟨(R u22 (R u18 Z876 18) 22),Z4975,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨(R u38 Z1927 38),Z5828,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2920 49),(R Z6834 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4212 u84 84) u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1236,(R Z5136 u124 124),Z1236,Z1236⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6091,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3199,(R Z6987 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z450 65),(R Z4544 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,(R (R Z5272 u36 36) u84 84),Z1406,Z1406⟩,⟨Z2401,(R Z6507 u104 104),Z2401,Z2401⟩,⟨Z3352,(R Z7375 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4782 u84 84) u124 124),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5653 u36 36) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6667 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3672,(R Z7615 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4028,(R Z7774 u118 118),(R u65 Z32 65)⟩,⟨(R u18 Z972 18),(R (R Z5010 u96 96) u124 124),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u38 Z1943 38),(R Z5864 u124 124),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2989 u42 42),(R Z6866 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),(R Z4330 u36 36),(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨(R u18 Z1290 18),Z5169,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R Z3229 u118 118),(R Z7011 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4636,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1465,(R Z5306 u84 84),Z1465,Z1465⟩,⟨(R (R Z2501 u104 104) u108 108),Z6555,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3465,(R Z7427 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z717,(R Z4860 u36 36),Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5712 u36 36) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2679,(R Z6704 u118 118),Z2679,Z2679⟩,⟨Z3725,(R Z7650 u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4082 u36 36),(R (R Z7821 u104 104) u118 118),(R u1 Z91 1)⟩,⟨Z1069,Z5044,Z1069,Z1069⟩,⟨Z2029,Z5991,Z2029,Z2029⟩,⟨(R u127 Z3057 127),Z6924,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4415 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u74 Z1333 74),(R (R Z5212 u36 36) u84 84),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2330,(R Z6330 u108 108),Z2330,Z2330⟩,⟨(R u127 Z3253 127),(R Z7034 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z562,Z4710,Z562,Z562⟩,⟨Z1500,(R (R Z5540 u96 96) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z6591,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3542,Z7452,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z747 79),Z4898,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1800,(R Z5747 u96 96),Z1800,Z1800⟩,⟨(R Z2750 u118 118),Z6767,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3765,(R Z7678 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4146 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5068 u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2107 u42 42),Z6052,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3128 63),(R Z6964 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z390,Z4498,Z390,Z390⟩,⟨Z1389,(R (R Z5247 u84 84) u96 96),Z1389,Z1389⟩,⟨(R u38 Z2362 38),Z6452,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3270 63),Z7339,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4749 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,Z5581,Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z6632 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3616,(R (R Z7481 u108 108) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4927 u36 36) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5778 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2847 127),Z6789,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3842,(R Z7712 u104 104),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R Z7746 u118 118),(R u65 Z19 65)⟩,⟨Z922,(R Z4980 u96 96),Z922,Z922⟩,⟨(R u38 Z1931 38),Z5832,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2943 113),Z6840,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4230 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1260 u17 17),(R Z5144 u96 96),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2189,Z6100,Z2189,Z2189⟩,⟨Z3209,Z6993,Z3209,Z3209⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R Z4558 u36 36),(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1410,(R (R Z5276 u36 36) u84 84),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6519,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,(R Z7382 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u74 Z704 74),Z4822,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5661 u96 96) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6680 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3682,Z7633,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4046,(R Z7796 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨Z979,(R Z5016 u36 36),Z979,Z979⟩,⟨Z1978,Z5870,Z1978,Z1978⟩,⟨Z2998,(R Z6872 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z294 u86 86),Z4354,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1303 18),Z5179,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2261,Z6283,Z2261,Z2261⟩,⟨(R u63 Z3237 63),Z7015,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4646,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,(R (R Z5310 u84 84) u124 124),Z1479,Z1479⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6562 u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3493,(R Z7432 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4866 u36 36) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1752 106),(R (R Z5716 u36 36) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2696 u84 84),Z6715,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3735,(R Z7658 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4098,(R (R Z7826 u104 104) u108 108),(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),Z5050,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2038,(R Z6003 u104 104),Z2038,Z2038⟩,⟨(R Z3068 u124 124),(R Z6930 u118 118),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4428 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R (R Z5225 u36 36) u84 84),Z1366,Z1366⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨(R u127 Z3257 127),Z7297,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z588 u10 10),Z4720,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1504,(R Z5547 u36 36),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z6603 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3566,(R Z7459 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z751 79),(R Z4910 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,(R Z5751 u96 96),Z1813,Z1813⟩,⟨(R u38 (R u22 Z2769 22) 38),(R Z6772 u104 104),(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩,⟨Z3793,(R Z7683 u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z172,Z4170,Z172,Z172⟩,⟨(R u88 Z1156 88),(R Z5072 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2113 106),Z6063,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3153 127),Z6974,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4508 u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1394,(R (R Z5256 u84 84) u124 124),Z1394,Z1394⟩,⟨(R Z2371 u42 42),Z6464,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3274 63),(R Z7346 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4757 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1520 22),(R Z5586 u124 124),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6640 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3620,Z7567,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z768 15),(R Z4933 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R Z5782 u36 36),Z1897,Z1897⟩,⟨Z2859,Z6818,Z2859,Z2859⟩,⟨Z3849,(R (R Z7716 u104 104) u118 118),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R (R Z7752 u104 104) u118 118),(R u65 Z23 65)⟩,⟨(R Z941 u17 17),(R Z4991 u96 96),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u38 Z1935 38),Z5853,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2953 113),(R Z6851 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4242 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1268,(R Z5152 u36 36),Z1268,Z1268⟩,⟨Z2214,Z6254,Z2214,Z2214⟩,⟨Z3216,Z6998,Z3216,Z3216⟩⟩,⟨⟨(R u74 Z496 74),(R Z4574 u36 36),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1414,(R (R Z5290 u84 84) u124 124),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6539,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3399,(R Z7393 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u74 Z709 74),(R Z4836 u124 124),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1630 u24 24),(R (R Z5670 u36 36) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6688 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3697,Z7639,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4064,(R (R Z7801 u104 104) u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z986 18),(R Z5020 u36 36),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2001,Z5915,Z2001,Z2001⟩,⟨(R u106 Z3010 106),(R Z6879 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4378 u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u74 Z1317 74),(R Z5185 u124 124),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6288 u118 118),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3242 63),(R Z7019 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4682,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1483,(R Z5469 u36 36),Z1483,Z1483⟩,⟨(R u49 Z2515 49),Z6568,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3500,(R Z7439 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z737 15),Z4879,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1786 u36 36),(R Z5729 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,Z6721,Z2700,Z2700⟩,⟨Z3756,(R Z7665 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R Z7831 u104 104),(R u65 Z127 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5054 u124 124),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R u38 Z2045 38),(R Z6012 u108 108),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3087,Z6937,Z3087,Z3087⟩⟩,⟨⟨Z366,Z4456,Z366,Z366⟩,⟨Z1375,(R Z5232 u84 84),Z1375,Z1375⟩,⟨Z2347,Z6420,Z2347,Z2347⟩,⟨(R u127 Z3261 127),Z7303,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z599,(R Z4734 u84 84),Z599,Z599⟩,⟨(R u22 Z1508 22),Z5560,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2538 113),Z6615,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3578,(R Z7468 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z755 79),Z4916,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1847,(R Z5764 u36 36),Z1847,Z1847⟩,⟨(R u63 Z2814 63),(R Z6777 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3800,Z7689,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z180,(R Z4182 u124 124),Z180,Z180⟩,⟨(R u88 Z1162 88),Z5111,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,(R Z6076 u104 104),Z2135,Z2135⟩,⟨(R u127 Z3164 127),Z6978,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4524 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1398,(R (R Z5262 u84 84) u96 96),Z1398,Z1398⟩,⟨(R u106 Z2380 106),(R Z6474 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7351 u118 118),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4766 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1545,(R Z5613 u36 36),Z1545,Z1545⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6647 u104 104) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3639,(R Z7581 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z789 79),Z4952,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1917,(R (R Z5786 u36 36) u124 124),Z1917,Z1917⟩,⟨(R Z2883 u24 24),(R Z6822 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3860,(R (R Z7725 u108 108) u118 118),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R Z7764 u118 118),(R u65 Z27 65)⟩,⟨(R Z965 u84 84),(R Z5006 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1939 38),Z5857,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2961,Z6860,Z2961,Z2961⟩⟩,⟨⟨Z244,Z4314,Z244,Z244⟩,⟨Z1285,(R Z5156 u36 36),Z1285,Z1285⟩,⟨(R Z2236 u108 108),Z6262,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3225 u118 118),Z7006,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R (R Z4584 u36 36) u124 124),(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5302 u84 84),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2475,Z6547,Z2475,Z2475⟩,⟨Z3452,Z7413,Z3452,Z3452⟩⟩,⟨⟨Z713,(R Z4851 u96 96),Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5700 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R Z6696 u118 118),Z2665,Z2665⟩,⟨Z3704,(R Z7645 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4072,(R Z7813 u118 118),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u22 Z1026 22),Z5033,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2024 u104 104),Z5980,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3024 63),Z6917,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4400,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u74 Z1324 74),Z5189,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2318,Z6312,Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R Z7028 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4694,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,(R Z5521 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2526 113),Z6580,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3528,(R Z7446 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z743 79),Z4890,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1796,(R Z5739 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2739 113),(R Z6726 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3761,(R Z7670 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z139,Z4120,(R (R Z7848 u108 108) u118 118),Z139⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5061 u84 84),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2083,(R Z6024 u118 118),Z2083,Z2083⟩,⟨Z3124,Z6943,Z3124,Z3124⟩⟩,⟨⟨(R Z378 u24 24),(R Z4472 u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1382,(R (R Z5237 u36 36) u84 84),Z1382,Z1382⟩,⟨Z2352,(R Z6432 u108 108),Z2352,Z2352⟩,⟨(R u63 Z3266 63),Z7333,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z608,Z4743,Z608,Z608⟩,⟨Z1512,(R Z5575 u124 124),Z1512,Z1512⟩,⟨(R u49 Z2542 49),(R Z6622 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3595,(R (R Z7472 u104 104) u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z760 15),(R Z4923 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5774 u36 36),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u127 Z2837 127),Z6784,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3829,(R Z7698 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z189,(R Z4194 u84 84),Z189,Z189⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5127 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2170 106),(R Z6083 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3194,Z6982,Z3194,Z3194⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4536 u96 96),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1402,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1402,Z1402⟩,⟨(R u106 Z2387 106),(R Z6488 u118 118),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3324,(R Z7360 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z671,(R Z4776 u84 84),Z671,Z671⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5630 u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2598 49),Z6659,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3647,(R Z7603 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4968 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),Z5824,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2903 88),(R Z6827 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3866,(R Z7730 u118 118),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R Z7743 u108 108),(R u1 Z9 1)⟩,⟨(R u22 (R u18 Z877 18) 22),Z4976,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨(R u38 Z1928 38),Z5829,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2921 49),Z6835,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z194,(R (R Z4214 u36 36) u84 84),Z194,Z194⟩,⟨Z1238,Z5137,Z1238,Z1238⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6092,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3200,Z6988,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4548 u96 96) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,(R (R Z5273 u36 36) u84 84),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6508 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3353,(R (R Z7378 u104 104) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z697 u10 10),(R Z4783 u84 84),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5655 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),Z6672,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3675,(R (R Z7616 u104 104) u118 118),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4034,(R (R Z7780 u104 104) u118 118),(R u65 Z34 65)⟩,⟨(R u18 Z973 18),(R Z5011 u96 96),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u38 Z1944 38),Z5865,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2990 u42 42),(R (R Z6867 u104 104) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),Z4338,(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨(R u18 Z1293 18),(R Z5170 u124 124),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2248,(R Z6276 u108 108),Z2248,Z2248⟩,⟨(R u63 Z3232 63),Z7012,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4638,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1470,(R Z5307 u84 84),Z1470,Z1470⟩,⟨(R (R Z2502 u104 104) u108 108),Z6556,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3467,(R Z7429 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z721,(R Z4863 u36 36),Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5713 u36 36) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2685,Z6708,Z2685,Z2685⟩,⟨Z3726,(R Z7653 u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4084 u36 36),(R (R Z7823 u104 104) u108 108),(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),(R Z5045 u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2032 38),Z5992,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3061 127),(R Z6925 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4416 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1336 u82 82),(R (R Z5220 u84 84) u124 124),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2338,(R Z6332 u108 108),Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R Z7036 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z565,(R Z4714 u124 124),Z565,Z565⟩,⟨Z1501,(R Z5541 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2531 113),(R Z6595 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3553,Z7453,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z748 79),(R Z4899 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R (R Z5748 u96 96) u124 124),Z1808,Z1808⟩,⟨Z2755,Z6768,Z2755,Z2755⟩,⟨Z3767,(R Z7679 u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4148 u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1129,(R Z5069 u84 84),Z1129,Z1129⟩,⟨(R Z2108 u42 42),Z6056,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3140 63),Z6971,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4500,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1390,(R (R Z5248 u36 36) u84 84),Z1390,Z1390⟩,⟨(R u38 Z2363 38),Z6455,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3271 63),Z7340,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4751 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1517 22),(R Z5582 u124 124),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6635 u104 104) u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3617,(R Z7484 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z765 15),(R Z4929 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5779 u36 36),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u127 Z2849 127),Z6790,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3843,(R (R Z7713 u104 104) u108 108),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R (R Z7749 u104 104) u108 108),(R u65 Z20 65)⟩,⟨Z934,(R Z4981 u36 36),Z934,Z934⟩,⟨(R u38 Z1932 38),(R Z5833 u124 124),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2946 113),(R Z6841 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4234 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1262,(R Z5145 u96 96),Z1262,Z1262⟩,⟨Z2191,Z6244,Z2191,Z2191⟩,⟨Z3210,(R Z6994 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u74 Z491 74),(R Z4560 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1411,(R Z5286 u84 84),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6527 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3393,(R Z7389 u108 108),Z3393,Z3393⟩⟩,⟨⟨Z705,(R Z4824 u124 124),Z705,Z705⟩,⟨(R Z1627 u24 24),(R Z5662 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),(R (R Z6682 u108 108) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3686,Z7635,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4054 u84 84),(R (R Z7798 u104 104) u108 108),(R u1 Z39 1)⟩,⟨Z980,(R Z5017 u36 36),Z980,Z980⟩,⟨Z1983,(R Z5871 u124 124),Z1983,Z1983⟩,⟨(R u106 Z3001 106),(R Z6875 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4364 u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u18 Z1306 18),(R Z5181 u124 124),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6284,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3238 63),(R Z7016 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4676,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1480,(R Z5311 u84 84),Z1480,Z1480⟩,⟨(R u49 Z2509 49),(R Z6563 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,Z7434,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z732 15),(R Z4867 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1753 106),(R Z5726 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2697 u84 84) u124 124),Z6716,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3738,(R Z7660 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R Z7827 u104 104),(R u65 Z117 65)⟩,⟨Z1075,Z5051,Z1075,Z1075⟩,⟨Z2039,(R Z6004 u104 104),Z2039,Z2039⟩,⟨Z3083,Z6934,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z344 79),Z4446,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z5227 u84 84),Z1369,Z1369⟩,⟨Z2343,Z6408,Z2343,Z2343⟩,⟨(R u127 Z3258 127),Z7298,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z590,Z4726,Z590,Z590⟩,⟨(R u22 Z1505 22),(R Z5548 u36 36),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2535 113),(R Z6604 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3572,Z7464,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z752 79),(R Z4911 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,(R (R Z5752 u96 96) u124 124),Z1814,Z1814⟩,⟨(R u38 (R u22 Z2773 22) 38),(R Z6774 u108 108),(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩,⟨Z3794,(R Z7685 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z174,Z4172,Z174,Z174⟩,⟨(R u88 Z1158 88),Z5103,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2115 106),Z6064,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3154 127),(R Z6975 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,Z4510,Z406,Z406⟩,⟨Z1395,(R Z5257 u84 84),Z1395,Z1395⟩,⟨(R u106 Z2375 106),(R Z6467 u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3292 127),(R Z7348 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4758 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1532,(R (R Z5598 u36 36) u96 96),Z1532,Z1532⟩,⟨(R u113 Z2569 113),(R Z6643 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3632,(R Z7573 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z785 79),(R Z4934 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,(R Z5783 u36 36),Z1911,Z1911⟩,⟨Z2871,Z6819,Z2871,Z2871⟩,⟨Z3854,(R Z7717 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3978,(R Z7753 u104 104),(R u65 Z24 65)⟩,⟨Z960,(R Z5000 u124 124),Z960,Z960⟩,⟨(R u38 Z1936 38),Z5854,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2955 113),(R Z6854 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4246 u84 84) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R Z5153 u36 36),Z1273,Z1273⟩,⟨Z2215,Z6255,Z2215,Z2215⟩,⟨Z3219,(R Z6999 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u74 Z497 74),(R Z4576 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1423,(R Z5299 u84 84),Z1423,Z1423⟩,⟨Z2454,Z6540,Z2454,Z2454⟩,⟨Z3432,(R Z7395 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u74 Z710 74),(R Z4838 u96 96),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1631 u24 24),(R Z5671 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,Z6691,Z2645,Z2645⟩,⟨Z3699,Z7640,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4066,(R Z7806 u118 118),(R u65 Z62 65)⟩,⟨Z990,Z5030,Z990,Z990⟩,⟨Z2015,(R Z5947 u118 118),Z2015,Z2015⟩,⟨(R u106 Z3011 106),(R Z6881 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4380 u96 96),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1318,Z5186,Z1318,Z1318⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨(R u63 Z3244 63),(R (R Z7020 u104 104) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4686 u124 124),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1490,Z5499,Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6572,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3505,Z7441,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z739 15),Z4880,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1787 u36 36),(R (R Z5730 u96 96) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2706 49),Z6722,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3758,(R Z7667 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4114 u124 124),(R (R Z7832 u104 104) u118 118),(R u65 Z128 65)⟩,⟨(R u22 Z1084 22),(R Z5056 u124 124),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u38 Z2046 38),Z6016,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3091,Z6938,Z3091,Z3091⟩⟩,⟨⟨(R Z374 u24 24),(R Z4464 u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1376,(R (R Z5233 u84 84) u124 124),Z1376,Z1376⟩,⟨Z2348,(R Z6423 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3263 127),Z7304,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u74 Z602 74),Z4737,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u22 Z1509 22),Z5562,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2539 113),Z6616,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3589,(R (R Z7469 u104 104) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z757 79),Z4917,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1848,(R Z5765 u36 36),Z1848,Z1848⟩,⟨(R u63 Z2815 63),Z6781,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3823,(R Z7690 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z182,(R Z4184 u124 124),Z182,Z182⟩,⟨Z1181,(R Z5113 u124 124),Z1181,Z1181⟩,⟨(R u106 Z2167 106),Z6079,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3165 127),Z6979,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4530 u96 96),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1399,(R (R Z5263 u84 84) u96 96),Z1399,Z1399⟩,⟨(R u106 Z2381 106),(R Z6476 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3317,(R Z7355 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z4767,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5615 u36 36) u124 124),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2594,(R (R Z6648 u104 104) u118 118),Z2594,Z2594⟩,⟨Z3641,Z7587,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z791 79),(R Z4955 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1918 u102 102),(R Z5787 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2884 u24 24),(R Z6824 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3861,(R Z7726 u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4006 u96 96),(R Z7766 u118 118),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5007 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1940 38),(R Z5858 u124 124),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2965,(R Z6861 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨Z1286,Z5166,Z1286,Z1286⟩,⟨(R Z2237 u108 108),Z6264,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3226,(R Z7007 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R Z4586 u36 36),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5303 u84 84),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2477,Z6548,Z2477,Z2477⟩,⟨Z3455,Z7423,Z3455,Z3455⟩⟩,⟨⟨(R u74 Z714 74),(R Z4855 u96 96),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5704,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),Z6699,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3716,(R Z7647 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4076,(R Z7815 u118 118),(R u65 Z68 65)⟩,⟨Z1063,(R Z5034 u124 124),Z1063,Z1063⟩,⟨(R Z2025 u104 104),Z5982,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3025 63),Z6920,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4406,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u74 Z1326 74),(R Z5190 u124 124),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2319,Z6316,Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R (R Z7029 u108 108) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4696,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,(R Z5530 u124 124),Z1496,Z1496⟩,⟨(R u113 Z2527 113),(R Z6583 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3531,Z7449,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z744 79),Z4891,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1797,(R (R Z5741 u96 96) u124 124),Z1797,Z1797⟩,⟨(R u113 Z2743 113),Z6728,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3762,(R (R Z7671 u104 104) u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,(R Z4122 u84 84),(R Z7849 u118 118),Z141⟩,⟨(R u22 (R u18 Z1094 18) 22),(R (R Z5062 u84 84) u96 96),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2096,Z6028,Z2096,Z2096⟩,⟨(R u63 Z3125 63),(R Z6944 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4482,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1383,(R Z5243 u84 84),Z1383,Z1383⟩,⟨(R u38 Z2356 38),Z6436,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3267 63),Z7334,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4745,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1513,Z5576,Z1513,Z1513⟩,⟨(R u49 Z2543 49),(R Z6623 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3613,(R Z7473 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z761 15),(R Z4924 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5775 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z2840 127),Z6785,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3830,(R Z7703 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4202 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5130,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6084 u108 108),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3195,Z6983,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z446 65),(R Z4538 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z5267 u84 84) u96 96),Z1403,Z1403⟩,⟨Z2390,Z6492,Z2390,Z2390⟩,⟨Z3327,(R Z7363 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z692 u10 10),(R Z4778 u84 84),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5640,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2606 49),Z6660,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3649,(R Z7610 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4969 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z5825,Z1923,Z1923⟩,⟨(R (R Z2906 u104 104) u118 118),Z6829,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3868,Z7731,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32460 ok32460)
