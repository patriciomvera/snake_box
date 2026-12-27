import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s32116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 129755526299716) (lf 57349)) (node (lf 417827) (lf 981863890047156240) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 8053850198) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 7231754255613330292744) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731907719) (lf 13086933016) (lf 9731907719) (lf 9731907719)) (node (lf 101166412513444) (lf 138546787385368) (lf 101166412513444) (lf 101166412513444)) (node (lf 1728595) (lf 122604942589964) (lf 1728595) (lf 1728595)) (node (lf 16980599027) (lf 8707691942095406694412) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 13087014958) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602945179827) (lf 810740297675210792) (lf 133602945179827) (lf 133602945179827)) (node (lf 139103053766813) (lf 1098983323848310826) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056881) (lf 747687705076613156) (lf 1056881) (lf 1056881))) (node (node (lf 14698127515) (lf 6198808649475800924176) (lf 14698127515) (lf 14698127515)) (node (lf 3825655833) (lf 9298239971626505338924) (lf 3825655833) (lf 3825655833)) (node (lf 16577781927) (lf 107759119622212) (lf 16577781927) (lf 16577781927)) (node (lf 3440955) (lf 801734199140040746) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3539325) (lf 15838576720) (lf 1335435)) (node (lf 125905424130181) (lf 1080949679992307736) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436432453) (lf 860268901815189512) (lf 5436432453) (lf 5436432453)) (node (lf 8255332435) (lf 6789149491433807593480) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476787339) (lf 878304192388087836) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 774704905868115996) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482323) (lf 1004411578487455764) (lf 16443482323) (lf 16443482323)) (node (lf 14020102025499227619436) (lf 8117477196528920117260) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161207443) (lf 1135014320561684532) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864371) (lf 92365419888680) (lf 64325255864371) (lf 64325255864371)) (node (lf 876645) (lf 12348809272) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 11006509092) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 8855193839290336739344) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416630952) (lf 113257751363630) (lf 12416630952) (lf 12416630952)) (node (lf 7181262891) (lf 108858631249990) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 8117396152626348228658) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 107212047581200) (lf 1098986069003206724) (lf 9463472261)) (node (lf 127005875298439) (lf 94563771711512) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315628101) (lf 105012487913480) (lf 7315628101) (lf 7315628101)) (node (lf 13724936101522781798452) (lf 120955406614536) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 95118293082253) (lf 107213658980392) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 8855364982673246896156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856248672278) (lf 12819136548) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056891) (lf 93468420816916) (lf 1056891) (lf 1056891))) (node (node (lf 12147990677) (lf 113262784675918) (lf 12147990677) (lf 12147990677)) (node (lf 134702591025317) (lf 94563771727916) (lf 134702591025317) (lf 134702591025317)) (node (lf 1925315) (lf 14966882372) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 945846087204864036) (lf 3359007) (lf 3359007))) (node (node (lf 778263) (lf 837748699420803088) (lf 778263) (lf 778263)) (node (lf 1564855) (lf 927840485727911988) (lf 1564855) (lf 1564855)) (node (lf 8389500973) (lf 1098989372571549770) (lf 8389500973) (lf 8389500973)) (node (lf 3359063) (lf 1062947375842918450) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134560903) (lf 89619862323216) (lf 120953259130960) (lf 10134560903)) (node (lf 57727112241161) (lf 1080962874132037656) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717199) (lf 860280996711710732) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781943) (lf 90169349013516) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 1080958476085461027) (lf 9731956875) (lf 9731956875)) (node (lf 368681) (lf 8043555127638289121320) (lf 368681) (lf 368681)) (node (lf 9224371956933029675162) (lf 1062954526426628132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 120956211920916) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345598996) (lf 131954482544752) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101717107957911) (lf 837764095133827116) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443613413) (lf 15839256684) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 828753597881057318) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 8043600150440423374864) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 981884780768084022) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211051) (lf 1062972121699680338) (lf 7584211051) (lf 7584211051)) (node (lf 3162467) (lf 909828285167910968) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 115462009143366) (lf 286739)) (node (lf 1466531) (lf 1080943082923098128) (lf 1466531) (lf 1466531)) (node (lf 7181393995) (lf 119854821277786) (lf 7181393995) (lf 7181393995)) (node (lf 7584161873) (lf 81372987424776) (lf 7584161873) (lf 7584161873))) (node (node (lf 11342520453) (lf 138549404860440) (lf 11342520453) (lf 11342520453)) (node (lf 1400875) (lf 6641584557038233780252) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972421186) (lf 1098983321835044876) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315739) (lf 9395896332) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970662154376) (lf 13087211566) (lf 87970662154376) (lf 87970662154376)) (node (lf 102816619585683) (lf 810740299956912168) (lf 102816619585683) (lf 102816619585683)) (node (lf 794719) (lf 882810542271004722) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 7231925407792333471780) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 6715317483540607893520) (lf 14698111115) (lf 14698111115)) (node (lf 3825639449) (lf 1080962874132037678) (lf 3825639449) (lf 3825639449)) (node (lf 66528037642341) (lf 1062972120760156228) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408193) (lf 8117396148228301717546) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 129757136912476) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 810740295393411096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6241738821) (lf 860280996443275272) (lf 6241738821) (lf 6241738821)) (node (lf 16846332147) (lf 97865662087176) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 107212853477404) (lf 13624500363) (lf 13624500363)) (node (lf 7315234859) (lf 85768349794332) (lf 7315234859) (lf 7315234859)) (node (lf 16443400341) (lf 122605479264276) (lf 16443400341) (lf 16443400341)) (node (lf 14020102025498824900700) (lf 1062926485121794060) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 7748434236364146507923) (lf 107214598307894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 981877085797302312) (lf 31339638464533) (lf 31339638464533)) (node (lf 843843) (lf 891817741928415288) (lf 843843) (lf 843843)) (node (lf 3195157) (lf 129753378816036) (lf 3195157) (lf 3195157))) (node (node (lf 8117288054694580748428) (lf 6641602564839673528336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414197357163462682) (lf 119853210615854) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15906726059) (lf 1098987173548294214) (lf 15906726059) (lf 15906726059)) (node (lf 3539277) (lf 120958225186866) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074117765) (lf 89619861717008) (lf 9003074065242245660740) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 94566053412888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285802479684) (lf 990896930509520904) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16443662517) (lf 882780299124572168) (lf 16443662517) (lf 16443662517))) (node (node (lf 774698310208405636) (lf 810742494416699427) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154468879) (lf 8855419025868775440412) (lf 3154468879) (lf 3154468879)) (node (lf 51133398278171) (lf 891802892548751396) (lf 51133398278171) (lf 51133398278171)) (node (lf 1007727) (lf 101165002326036) (lf 1007727) (lf 1007727))) (node (node (lf 1677910035) (lf 10939531350) (lf 1677910035) (lf 1677910035)) (node (lf 1098979476296319140) (lf 94566053429292) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8929278100447367282850) (lf 13556768842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 1098968476817162276) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 1080943082922688528) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 98964100268084) (lf 581699) (lf 581699)) (node (lf 139104127639725) (lf 120959097602128) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539287) (lf 12348686392) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355835527) (lf 107212852920344) (lf 134148204068944) (lf 13355835527)) (node (lf 31338833158153) (lf 100063611633688) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998018190) (lf 14966423564) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306077753) (lf 8117306059743079727116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 107213927415852) (lf 13892706439) (lf 13892706439)) (node (lf 335889) (lf 9297933724652820332584) (lf 335889) (lf 335889)) (node (lf 6510321755) (lf 14966636582) (lf 6510321755) (lf 6510321755)) (node (lf 1958111) (lf 882786896194338836) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 756683904919994384) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 927836089292013612) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443547813) (lf 16375513183) (lf 16443547813) (lf 16443547813)) (node (lf 3244337) (lf 11140726822) (lf 3244337) (lf 3244337))) (node (node (lf 6509830173) (lf 9297978747454954586128) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 1080963974181027894) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960527) (lf 120953259155548) (lf 7449960527) (lf 7449960527)) (node (lf 3342691) (lf 101162049732664) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 134153707094086) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 9298239956233342550032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 131949449314400) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541484) (lf 6567779555349635563528) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2885787659) (lf 756690503801831452) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 8855193845887406506012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 860280997248581652) (lf 14698569875) (lf 14698569875)) (node (lf 16846119099) (lf 134149814779916) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 927848737702264884) (lf 3422724115) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 819747499211669544) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1827035) (lf 122607492530226) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 7231952429390097743908) (lf 3285391) (lf 3285391))) (node (node (lf 10477894764999764770828) (lf 702640714760290320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8120639529) (lf 100063611633710) (lf 8120639529) (lf 8120639529)) (node (lf 13282160193960349040680) (lf 1004413780866187334) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3547567) (lf 11409162282) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 107212852977692) (lf 134156257230956) (lf 2483101701)) (node (lf 30239724216359) (lf 1080956277062172696) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738765) (lf 12818907144) (lf 6241738765) (lf 6241738765)) (node (lf 16309182643) (lf 7231952413996934955016) (lf 16309182643) (lf 16309182643))) (node (node (lf 3020038157) (lf 107212853674012) (lf 3020038157) (lf 3020038157)) (node (lf 7315234853) (lf 8043591149838238384156) (lf 7315234853) (lf 7315234853)) (node (lf 2007237) (lf 1004423673115541524) (lf 2007237) (lf 2007237)) (node (lf 141304224719069) (lf 1062926485121990668) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 29139004497941) (lf 981891933633462330) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741530132) (lf 1134999473396383784) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1990885) (lf 1004418177973239864) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 8117450188125295378468) (lf 3375385) (lf 3375385))) (node (node (lf 990879889489035404) (lf 774698306516647952) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 138001260109979) (lf 8053850158) (lf 138001260109979) (lf 138001260109979)) (node (lf 16846250155) (lf 990902981514461258) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 7453367409167124955186) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221798021) (lf 837759150552727568) (lf 1062958370958999622) (lf 13221798021)) (node (lf 31338833174565) (lf 113254932529176) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028331806791) (lf 1062924286098661384) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443547829) (lf 1062924286098538504) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171471) (lf 837764099630121004) (lf 1171471) (lf 1171471)) (node (lf 11142328842320922066958) (lf 85769960816668) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 104576584825608357357895706) (lf 105014366961700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093889000144529899614) (lf 828743700665794580) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 12282159251) (lf 138551552344150) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296204436) (lf 8043591158634331406380) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7047258181) (lf 14094426194) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 1098968476817358884) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 6862999522521609830416) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 1080962874132398132) (lf 1630403) (lf 1630403)) (node (lf 139104127590573) (lf 129757338239056) (lf 139104127590573) (lf 139104127590573)) (node (lf 3318163) (lf 134152767569976) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 10939121688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046897705) (lf 1080977167783411736) (lf 7046897705) (lf 7046897705)) (node (lf 5436465169) (lf 1004413776973873164) (lf 5436465169) (lf 5436465169)) (node (lf 13872528070710125199416) (lf 93467883945996) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1140973577) (lf 102265520603182) (lf 1140973577) (lf 1140973577)) (node (lf 1466419) (lf 927833887449923624) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 12819185706) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 81370840432660) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 819734300642705424) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651925142) (lf 981879283209945132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7449944167) (lf 909834883244310596) (lf 7449944167) (lf 7449944167)) (node (lf 3424565) (lf 134151559610406) (lf 3424565) (lf 3424565))) (node (node (lf 270353) (lf 837748703581650960) (lf 270353) (lf 270353)) (node (lf 15503777927) (lf 1135009369001033786) (lf 15503777927) (lf 15503777927)) (node (lf 16175194347) (lf 1062972122370768988) (lf 16175194347) (lf 16175194347)) (node (lf 3309929) (lf 8707854095871248138296) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 129755928952906) (lf 1204359)) (node (lf 95119098552453) (lf 85764994203672) (lf 95119098552453) (lf 95119098552453)) (node (lf 981897982089117834) (lf 105014367084580) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 738665111048454152) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 810737553593761820) (lf 9597722763) (lf 9597722763)) (node (lf 837764100167843978) (lf 7600833263271384809500) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1728709) (lf 12819005460) (lf 1728709) (lf 1728709)) (node (lf 68727732084829) (lf 882782499758440460) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10403094675) (lf 107214464090164) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 837761897721184296) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450695200) (lf 1062954527366152242) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 8707691955289546227748) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 6641584550441164013584) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717040857256) (lf 102262634922030) (lf 101717040857256) (lf 101717040857256)) (node (lf 1925227) (lf 945864779774967878) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 134151828045866) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 119859854393379) (lf 8707773037675025088580) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 810742494416699416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436383245) (lf 1004410478170505224) (lf 5436383245) (lf 5436383245)) (node (lf 68727329415221) (lf 107761266884616) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 95117487743115) (lf 837761900606865448) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 9297969746852769595420) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443482261) (lf 1098983322371915796) (lf 16443482261) (lf 16443482261)) (node (lf 1153060609606975708) (lf 7231862348601457147924) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537312403) (lf 107214866939962) (lf 10537312403) (lf 10537312403)) (node (lf 99517816152213) (lf 810742494416715820) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990887) (lf 1098983324787834936) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 891802891542118436) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 774698308798349328) (lf 221207) (lf 221207)) (node (lf 1126004372998078618) (lf 138546787581998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129722712109) (lf 122609103339594) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162451) (lf 945853783786258482) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764803079) (lf 89619862126608) (lf 1062960569982255178) (lf 4764803079)) (node (lf 2751782921) (lf 8053440536) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929465358) (lf 666609717040283660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 81373255860236) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723147) (lf 94564442800163) (lf 5301723147) (lf 5301723147)) (node (lf 385065) (lf 774711497971826728) (lf 385065) (lf 385065)) (node (lf 121510733373595) (lf 990896932388569124) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 107762072190996) (lf 2105567) (lf 2105567))) (node (node (lf 18143619751945) (lf 131952334995552) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512781245968695334) (lf 9297969755648862617644) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 7315693605) (lf 14764728412) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 101166210285606) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 810727105817378832) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 9298239976024551850036) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399415980) (lf 990907373118521426) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3473761) (lf 8117450199120411656248) (lf 3473761) (lf 3473761)))) (node (node (node (lf 22541666230281) (lf 102265520603160) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 119853210615832) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223377) (lf 990896930777956364) (lf 6510223377) (lf 6510223377)) (node (lf 8389615675) (lf 7453313345080875483148) (lf 8389615675) (lf 8389615675))) (node (node (lf 82209907356971112272592904) (lf 119852807602211) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 92487031301390908245950482) (lf 1134999473395974184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057693) (lf 1004413778987139114) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 91270471270436) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 79171279847440) (lf 6107389979) (lf 6107389979)) (node (lf 3825655861) (lf 1080958476085887020) (lf 3825655861) (lf 3825655861)) (node (lf 6912794663) (lf 945863686705791044) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 909818391173873702) (lf 3506487) (lf 3506487))) (node (node (lf 10805805200) (lf 9298086833846011674640) (lf 10805805200) (lf 10805805200)) (node (lf 13356277897) (lf 1080977168320561230) (lf 13356277897) (lf 13356277897)) (node (lf 16040911055) (lf 1099008064269221996) (lf 16040911055) (lf 16040911055)) (node (lf 3285391) (lf 111063828348996) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3309941) (lf 134153572876356) (lf 286725)) (node (lf 1351843) (lf 8855419019271705673744) (lf 1351843) (lf 1351843)) (node (lf 6107553867) (lf 138546787385430) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695761) (lf 6051198663690790535176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11342520455) (lf 119859854393368) (lf 11342520455) (lf 11342520455)) (node (lf 92919873962120) (lf 131949449314328) (lf 92919873962120) (lf 92919873962120)) (node (lf 63228026216531) (lf 1062954524816015372) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599019) (lf 107761535320076) (lf 16980599019) (lf 16980599019))) (node (node (lf 79724123619464) (lf 131952334995502) (lf 79724123619464) (lf 79724123619464)) (node (lf 102816485367955) (lf 8043591156435308150824) (lf 102816485367955) (lf 102816485367955)) (node (lf 16980353181) (lf 860288695843356722) (lf 16980353181) (lf 16980353181)) (node (lf 1056865) (lf 93469494558756) (lf 1056865) (lf 1056865))) (node (node (lf 12550627475) (lf 6346382602065745772560) (lf 12550627475) (lf 12550627475)) (node (lf 8120639543) (lf 1135001672419835948) (lf 8120639543) (lf 8120639543)) (node (lf 15503777959) (lf 122608700686404) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 101166478721066) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3359103) (lf 16375513168) (lf 1597579)) (node (lf 99517413499013) (lf 1134992876326060056) (lf 99517413499013) (lf 99517413499013)) (node (lf 6241787979) (lf 1004384089891045384) (lf 6241787979) (lf 6241787979)) (node (lf 8255332403) (lf 91268592222216) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624270987) (lf 927848736091652124) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 9297933718055750565916) (lf 1417261) (lf 1417261)) (node (lf 14832787605) (lf 909808494965243924) (lf 14832787605) (lf 14832787605)) (node (lf 14020102025499227619420) (lf 8707773006888699510796) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12013756563) (lf 837769597188259894) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 1080956277062549544) (lf 29140480991253) (lf 29140480991253)) (node (lf 827459) (lf 14966784056) (lf 827459) (lf 827459)) (node (lf 3457297) (lf 115459727441956) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682637) (lf 756683910288834576) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416614568) (lf 1135020364117164078) (lf 12416614568) (lf 12416614568)) (node (lf 16040960235) (lf 1062958376529264710) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 107764085456946) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 878287698908119056) (lf 8707854102468317904964) (lf 10000343173)) (node (lf 819747502366670982) (lf 981879282806915096) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6241689613) (lf 945860934235734024) (lf 6241689613) (lf 6241689613)) (node (lf 13724936103172250566708) (lf 9127657480) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 95118293049477) (lf 1134999476013858856) (lf 95118293049477) (lf 95118293049477)) (node (lf 129753983303820) (lf 85768350122012) (lf 129753983303820) (lf 129753983303820)) (node (lf 12618104422856248573974) (lf 14966620196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056887) (lf 97866467393556) (lf 1056887) (lf 1056887))) (node (node (lf 12147925125) (lf 113262784872526) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025301) (lf 981879282806931500) (lf 134702591025301) (lf 134702591025301)) (node (lf 1925283) (lf 13289119814) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 990882084149657636) (lf 3408159) (lf 3408159))) (node (node (lf 10551960966120767406094) (lf 927820693310390288) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 175930450837536) (lf 8855364995867386429492) (lf 175930450837536) (lf 175930450837536)) (node (lf 110016824881924623630630956) (lf 1099000918181838922) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408215) (lf 107764488110136) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208302727) (lf 107212048367632) (lf 1062970465587003472) (lf 11208302727)) (node (lf 3825541157) (lf 98964099989528) (lf 3825541157) (lf 3825541157)) (node (lf 1071978770998051014) (lf 860288693293219852) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 135805928259766) (lf 7231862344203410636812) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 9731956871) (lf 1080958479508570156) (lf 9731956871) (lf 9731956871)) (node (lf 368657) (lf 774711501327269928) (lf 368657) (lf 368657)) (node (lf 9224371956933029609626) (lf 1062972118612672548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 9932963860) (lf 2056383) (lf 2056383))) (node (node (lf 10330428896601853558792) (lf 138549404860536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135802102669491) (lf 8855274919476792344620) (lf 135802102669491) (lf 135802102669491)) (node (lf 15906676933) (lf 15838576735) (lf 15906676933) (lf 15906676933)) (node (lf 3195179) (lf 107763280150566) (lf 3195179) (lf 3195179))) (node (node (lf 2214830105) (lf 819734303461523472) (lf 2214830105) (lf 2214830105)) (node (lf 47834057990151) (lf 1080963973644025910) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211047) (lf 1098993770618060882) (lf 7584211047) (lf 7584211047)) (node (lf 3195235) (lf 8117477220718175928376) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 120959567364166) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 79172891050000) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1135026961187078234) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541484) (lf 7231790284410349322248) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11342585993) (lf 138551552344088) (lf 11342585993) (lf 11342585993)) (node (lf 32438747504683) (lf 756690505076899868) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512451469747699730) (lf 860277698713649172) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315707) (lf 120955675049996) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 138549404860462) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 9297969753449839362088) (lf 133603213631667) (lf 133603213631667)) (node (lf 778331) (lf 891817741525762098) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 801730898994544676) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 7600761199080276983824) (lf 14698373275) (lf 14698373275)) (node (lf 8120639541) (lf 98964099989550) (lf 8120639541) (lf 8120639541)) (node (lf 66528037642281) (lf 1098986074036666436) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 107763548586026) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3506559) (lf 134155183489116) (lf 1089541)) (node (lf 8412526037914533249156) (lf 819747494782369816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7315480645) (lf 860285394489851912) (lf 7315480645) (lf 7315480645)) (node (lf 16443662515) (lf 7231925392399170682888) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 1080953531236483100) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 1080949679992455196) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810629) (lf 945837291984273428) (lf 1810629) (lf 1810629)) (node (lf 139105067245805) (lf 1098955282677628940) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1220629) (lf 107214598504502) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 9298140890235679752232) (lf 64325255864357) (lf 64325255864357)) (node (lf 106994141370981130044981282) (lf 909832140437930040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 134151425392676) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084564) (lf 6715389541134645952528) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1414197357163397146) (lf 119854821228590) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 16040943819) (lf 111063492853834) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 11946229810) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221601413) (lf 107212047761424) (lf 909835981749305414) (lf 13221601413)) (node (lf 1035927981061849222) (lf 1135001672419213336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285802430476) (lf 105012488110088) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16980549861) (lf 8117450172732132589576) (lf 16980549861) (lf 16980549861))) (node (node (lf 774704907479523466) (lf 810742501865848876) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3154436111) (lf 981870488727535644) (lf 3154436111) (lf 3154436111)) (node (lf 104576584825608357357961290) (lf 909832139095752740) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007711) (lf 7231952420594004721684) (lf 1007711) (lf 1007711))) (node (node (lf 3691192343) (lf 13087014998) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319124) (lf 1135001672419229740) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1876069) (lf 14966931530) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 8707854084876131860516) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 79172890640400) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 981883681256456244) (lf 614467) (lf 614467)) (node (lf 139104396091621) (lf 12818645072) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359067) (lf 120958627840056) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 107213658325016) (lf 1099008059235991632) (lf 11208417415)) (node (lf 57728185999397) (lf 102261024309272) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 891789698409218060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515448) (lf 738667311682322444) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 927820697673220230) (lf 1135001675037114412) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 925737) (lf 810740295393460264) (lf 925737) (lf 925737)) (node (lf 68725987057755) (lf 1062972118746890278) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 9002893894868871446548) (lf 1958079) (lf 1958079))) (node (node (lf 1946378259) (lf 774698303697911824) (lf 1946378259) (lf 1946378259)) (node (lf 135801968418983) (lf 9298086849239174463532) (lf 135801968418983) (lf 135801968418983)) (node (lf 15369543845) (lf 16376389748) (lf 15369543845) (lf 15369543845)) (node (lf 3162419) (lf 120957419880486) (lf 3162419) (lf 3162419))) (node (node (lf 2214797329) (lf 837748701299949584) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 102261024538682) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960495) (lf 122610311299164) (lf 7449960495) (lf 7449960495)) (node (lf 3178857) (lf 1062950674377605176) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 13556645962) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 1134986279257047056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416439435) (lf 1135039055815114848) (lf 120410416439435) (lf 120410416439435)) (node (lf 17181843694) (lf 6789140484234552836104) (lf 17181843694) (lf 17181843694))) (node (node (lf 5033271307) (lf 774708756574732316) (lf 5033271307) (lf 5033271307)) (node (lf 102815948431499) (lf 9297915703657241051164) (lf 102815948431499) (lf 102815948431499)) (node (lf 16309182611) (lf 860285395295158292) (lf 16309182611) (lf 16309182611)) (node (lf 9298289549712696230074) (lf 7453367388276404027404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 107214464008244) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273753084066) (lf 7600896320263237877800) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827023) (lf 945860937054306354) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 828752496758816804) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 9297861653864642740240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8120639513) (lf 1135007169977434158) (lf 8120639513) (lf 8120639513)) (node (lf 13282196222757368004648) (lf 108864469598278) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178821) (lf 120957688315946) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 107214463729699) (lf 7453376426261984362564) (lf 4630585349)) (node (lf 56628540203047) (lf 92367030124568) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315480589) (lf 9127583752) (lf 7315480589) (lf 7315480589)) (node (lf 9224480056519836713138) (lf 828737103596027912) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946263557) (lf 1135014318951071772) (lf 1946263557) (lf 1946263557)) (node (lf 7315234829) (lf 810733701276532764) (lf 7315234829) (lf 7315234829)) (node (lf 1613973) (lf 105013293416468) (lf 1613973) (lf 1613973)) (node (lf 141304224653533) (lf 9003074034455920082956) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182836929063844724740) (lf 107214866743354) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 1080956277599633448) (lf 101716973740197) (lf 101716973740197)) (node (lf 1876163) (lf 990896933730746424) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 882795693897973796) (lf 3424537) (lf 3424537))) (node (node (lf 270363) (lf 8043555114444149587984) (lf 270363) (lf 270363)) (node (lf 138001260044443) (lf 138546787385390) (lf 138001260044443) (lf 138001260044443)) (node (lf 15772246187) (lf 1004423676739420234) (lf 15772246187) (lf 15772246187)) (node (lf 3178833) (lf 882803388868755506) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 927848735286345744) (lf 1098987168514834502) (lf 1105927)) (node (lf 22542605918217) (lf 119852807602200) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523106831) (lf 1062972116733624328) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135041812513980596) (lf 1098953083654373384) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3154255887) (lf 927836092177694764) (lf 3154255887) (lf 3154255887)) (node (lf 385069) (lf 1134992876326617116) (lf 385069) (lf 385069)) (node (lf 104576584825607806998102042) (lf 122606553006116) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105595) (lf 8117396136133673811988) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 119859854442586) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 810742497369554988) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 14093639762) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 93469628776486) (lf 3309861) (lf 3309861))) (node (node (lf 1564827) (lf 7600869285471334072336) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 98964100350004) (lf 1663171) (lf 1663171)) (node (lf 1135039063399416036) (lf 134153237332048) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375457) (lf 7305793459875714990136) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 13086605336) (lf 1122313) (lf 1122313)) (node (lf 7046766601) (lf 113257751363608) (lf 7046766601) (lf 7046766601)) (node (lf 53331750412305) (lf 105012756348940) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056315) (lf 765688907835981836) (lf 2056315) (lf 2056315))) (node (node (lf 1140957193) (lf 113260637044782) (lf 1140957193) (lf 1140957193)) (node (lf 32439284441139) (lf 92365419561000) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725718605853) (lf 14966669354) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 1062930883168305172) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107127827) (lf 837748699420622864) (lf 6107127827) (lf 6107127827)) (node (lf 9076653869361651826838) (lf 8855419034664868462636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274567) (lf 1004413780731969604) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 7453367402570055188518) (lf 3359031) (lf 3359031))) (node (node (lf 6509830161) (lf 927820694518611984) (lf 6509830161) (lf 6509830161)) (node (lf 127007486173319) (lf 113256140816462) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194343) (lf 129755190755432) (lf 16175194343) (lf 16175194343)) (node (lf 3342697) (lf 9003002001051137835064) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 134153975529546) (lf 1335431)) (node (lf 125905692598437) (lf 810733698323546136) (lf 125905692598437) (lf 125905692598437)) (node (lf 1053955576127045770) (lf 129755190755423) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 8117306057544056471560) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 878300893853155356) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578930204834) (lf 8043555121041219354652) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 2007251) (lf 14966489108) (lf 2007251) (lf 2007251)) (node (lf 70926889558125) (lf 8707745985290935238668) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013707411) (lf 98966986227764) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 927833888658145320) (lf 1482805) (lf 1482805)) (node (lf 106390194929471084095471648) (lf 1062972119552196658) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178761) (lf 107763145932836) (lf 3178761) (lf 3178761))) (node (node (lf 10478164982626875768844) (lf 6862945479326081286160) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 101717040857256) (lf 981897974504865838) (lf 101717040857256) (lf 101717040857256)) (node (lf 7449976939) (lf 990900776048754758) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 909820590197129258) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 13087014947) (lf 990899676335702084) (lf 2483200005)) (node (lf 100616656707719) (lf 819749693805658136) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315628113) (lf 891817738707189768) (lf 7315628113) (lf 7315628113)) (node (lf 68727597867109) (lf 111059801817096) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 95118293049483) (lf 981877088682983464) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 819740900531290140) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443285653) (lf 860280998322323492) (lf 16443285653) (lf 16443285653)) (node (lf 1153060609606910172) (lf 738671708118220820) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12147925139) (lf 1135014320964337722) (lf 12147925139) (lf 12147925139)) (node (lf 134702322573477) (lf 819749693805674540) (lf 134702322573477) (lf 134702322573477)) (node (lf 1892547) (lf 1099000916973879352) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 909817290051633188) (lf 3440925) (lf 3440925))) (node (node (lf 221199) (lf 9297933711458680799248) (lf 221199) (lf 221199)) (node (lf 1126004372998013082) (lf 8855256909476329340980) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389501035) (lf 1062960575552520266) (lf 8389501035) (lf 8389501035)) (node (lf 3195219) (lf 97863514849330) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4764852231) (lf 107212048171024) (lf 1098989367538090058) (lf 4764852231)) (node (lf 7046766631) (lf 138546786975768) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929432590) (lf 1004384090159480844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 666609716033650700) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239495) (lf 94568939520044) (lf 3154239495) (lf 3154239495)) (node (lf 385041) (lf 6641602578033813061672) (lf 385041) (lf 385041)) (node (lf 138003407855819) (lf 990882084351082532) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 108861583835156) (lf 2105535) (lf 2105535))) (node (node (lf 31337759285257) (lf 131954482479200) (lf 31337759285257) (lf 31337759285257)) (node (lf 11437512781245968695318) (lf 819749695953223724) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7852564549) (lf 14967079004) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 7231952430489609371686) (lf 3227943) (lf 3227943))) (node (node (lf 1564815) (lf 9297969740255699828752) (lf 1564815) (lf 1564815)) (node (lf 1876165) (lf 1135006070466347060) (lf 1876165) (lf 1876165)) (node (lf 1135037413930598572) (lf 1004423677276291154) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490145) (lf 882806689014251576) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740061023700435124228) (lf 107214866432024) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716168335497) (lf 1135026961187029016) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965201) (lf 990868890211549196) (lf 7583965201) (lf 7583965201)) (node (lf 8255332443) (lf 828739302619283468) (lf 8255332443) (lf 8255332443))) (node (node (lf 79724190736521) (lf 119857706909742) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 6715425583125804515368) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8389369885) (lf 945849386612178986) (lf 8389369885) (lf 8389369885)) (node (lf 8658034785) (lf 7231871364596804927524) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361555) (lf 1080943082922508304) (lf 10537361555) (lf 10537361555)) (node (lf 31339772813337) (lf 94566053838892) (lf 31339772813337) (lf 31339772813337)) (node (lf 16040911047) (lf 990899676537126980) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 990883183661285414) (lf 3522871) (lf 3522871))) (node (node (lf 303139) (lf 79171280355344) (lf 303139) (lf 303139)) (node (lf 1630345) (lf 9298239990318203011150) (lf 1630345) (lf 1630345)) (node (lf 1080995317913796814) (lf 1099008066416705644) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3482023) (lf 13153992772) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3342709) (lf 111063962566726) (lf 90119)) (node (lf 1368227) (lf 981863891657768976) (lf 1368227) (lf 1368227)) (node (lf 7181295691) (lf 131949449314390) (lf 7181295691) (lf 7181295691)) (node (lf 7584194665) (lf 6567707497755597504520) (lf 7584194665) (lf 7584194665))) (node (node (lf 92918464454789) (lf 13087014936) (lf 92918464454789) (lf 92918464454789)) (node (lf 101166412513416) (lf 6346436651858344083484) (lf 101166412513416) (lf 101166412513416)) (node (lf 50033618214931) (lf 1062926485121916940) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599003) (lf 108861046964236) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662170764) (lf 131954482479150) (lf 87970662170764) (lf 87970662170764)) (node (lf 133603213615283) (lf 810740298346299432) (lf 133603213615283) (lf 133603213615283)) (node (lf 138553297944732) (lf 12819251250) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050865) (lf 765702101975515172) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 702640709794234384) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136281) (lf 819754091852234798) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108016365720617126) (lf 1062957277017636932) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3350935) (lf 7231952432688632627242) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3383707) (lf 14093713490) (lf 1335443)) (node (lf 125906229502117) (lf 774711497837576216) (lf 125906229502117) (lf 125906229502117)) (node (lf 7315529803) (lf 860277697908342792) (lf 7315529803) (lf 7315529803)) (node (lf 7718199347) (lf 747672311913824264) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 107212853395484) (lf 11476885643) (lf 11476885643)) (node (lf 3020251173) (lf 819740897712652316) (lf 3020251173) (lf 3020251173)) (node (lf 16443400389) (lf 1004413777510744084) (lf 16443400389) (lf 16443400389)) (node (lf 14020102025499227553884) (lf 990868890010124300) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161240211) (lf 107214598225974) (lf 14161240211) (lf 14161240211)) (node (lf 64324987412517) (lf 981877084186689576) (lf 64324987412517) (lf 64324987412517)) (node (lf 876647) (lf 882810542673657912) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 120957285662756) (lf 3490065) (lf 3490065))) (node (node (lf 121506572181645) (lf 9297915697060171284496) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 6443155502) (lf 1531963) (lf 1531963)) (node (lf 16846266603) (lf 1062958370959122502) (lf 16846266603) (lf 16846266603)) (node (lf 3342663) (lf 111062620389426) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 756694357259911184) (lf 1062957271447568452) (lf 11074084997)) (node (lf 1035927981128999074) (lf 94564442800152) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7315431437) (lf 945830694914506760) (lf 7315431437) (lf 7315431437)) (node (lf 16980549875) (lf 129751499767816) (lf 16980549875) (lf 16980549875))) (node (node (lf 6346382602072256233604) (lf 1135014319756378152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129753983254668) (lf 1080949679992782876) (lf 129753983254668) (lf 129753983254668)) (node (lf 1794139) (lf 882810541331480612) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 7231925398996240449556) (lf 1056863) (lf 1056863))) (node (node (lf 810733704834072708) (lf 1135020368882270286) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322458773) (lf 94564442816556) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990851) (lf 13288333382) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 90166933454884) (lf 3440927) (lf 3440927))) (node (node (lf 1319067) (lf 79170608939024) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 927840487338524724) (lf 1597507) (lf 1597507)) (node (lf 139104396091627) (lf 115461539381328) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424599) (lf 108863999754296) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355786375) (lf 1135014318145765392) (lf 1098999263142838352) (lf 13355786375)) (node (lf 2751766537) (lf 100062001020952) (lf 2751766537) (lf 2751766537)) (node (lf 999912930287337614) (lf 12818939916) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440393833) (lf 7453223273088327909388) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892722831) (lf 1080958476085649452) (lf 13892722831) (lf 13892722831)) (node (lf 925741) (lf 8855211866882985787432) (lf 925741) (lf 925741)) (node (lf 9224371956382669815962) (lf 1098983323445657636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 129752305074196) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345598984) (lf 138551552344184) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101717107859607) (lf 927836087681400876) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906676901) (lf 15839518828) (lf 15906676901) (lf 15906676901)) (node (lf 3359023) (lf 108862791794726) (lf 3359023) (lf 3359023))) (node (node (lf 2214830097) (lf 8855256889685120040976) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 100063611977782) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211023) (lf 1099000918718709842) (lf 7584211023) (lf 7584211023)) (node (lf 3260771) (lf 945857082321141816) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 13288407110) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 1134986279256850448) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 50033081278475) (lf 9298239996915272777818) (lf 50033081278475) (lf 50033081278475)) (node (lf 140753663541484) (lf 9002677715489687502856) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 756683911430455428) (lf 756690501989851164) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 8043537106642709839900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512453668770955282) (lf 738671709124853780) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250203) (lf 9396092940) (lf 16846250203) (lf 16846250203))) (node (node (lf 1543675923) (lf 138551552344110) (lf 1543675923) (lf 1543675923)) (node (lf 133602945163411) (lf 819747497601056808) (lf 133602945163411) (lf 133602945163411)) (node (lf 778327) (lf 909832140035276850) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 8117369123332002562084) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 702640713149677584) (lf 1286173) (lf 1286173)) (node (lf 66524279119897) (lf 100062001020974) (lf 66524279119897) (lf 66524279119897)) (node (lf 13282196226605860044900) (lf 1099000917779185732) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506497) (lf 108863060230186) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 3539327) (lf 15838576744) (lf 872488965)) (node (lf 8412526040113556504708) (lf 927833887449874456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033730061) (lf 1004400582565707784) (lf 5033730061) (lf 5033730061)) (node (lf 16577880243) (lf 9002812823478508863496) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 1080971123422527516) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 85769960407068) (lf 59926403964965) (lf 59926403964965)) (node (lf 2007261) (lf 990896931314827284) (lf 2007261) (lf 2007261)) (node (lf 139105067180253) (lf 990868890815528972) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15944596496403) (lf 1135007172595253302) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 1080956277062631464) (lf 64325255864341) (lf 64325255864341)) (node (lf 1892581) (lf 105015709139000) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 7453367401470543560740) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489084556) (lf 6862963493724590800912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 102816351084699) (lf 1135026961187029038) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040943787) (lf 122609103142986) (lf 16040943787) (lf 16040943787)) (node (lf 3408207) (lf 129754318340146) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11074183301) (lf 810737552788455440) (lf 990900775847329862) (lf 11074183301)) (node (lf 1384489) (lf 98959536537624) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 74773770788872) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 990866690986868744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 774704907278172292) (lf 810742495423397932) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468943) (lf 9298140883638609985564) (lf 7449468943) (lf 7449468943)) (node (lf 104575551798932480008470554) (lf 909817291058266148) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 974959) (lf 7305739396888977145876) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 131954482479190) (lf 5838675991) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 6862999537914772619308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7315726437) (lf 778320) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 9003001990056021557284) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 1134986279256440848) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 981883682867068980) (lf 680003) (lf 680003)) (node (lf 132507057823917) (lf 14966128720) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391835) (lf 12348883000) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 94568939094040) (lf 1062970465587101788) (lf 13355901063)) (node (lf 57727112224777) (lf 102262634922008) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510223439) (lf 909832137485139980) (lf 6510223439) (lf 6510223439)) (node (lf 13872496543863466164280) (lf 91268860657676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1187857) (lf 98966985670702) (lf 1187857) (lf 1187857)) (node (lf 925713) (lf 819747494782418984) (lf 925713) (lf 925713)) (node (lf 53332555816989) (lf 860285396771553322) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 909808493958610964) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946378251) (lf 79167924404240) (lf 1946378251) (lf 1946378251)) (node (lf 7010591510958326464662) (lf 94564443144236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1099008066820014244) (lf 891820491177246788) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309875) (lf 11140923430) (lf 3309875) (lf 3309875))) (node (node (lf 270361) (lf 837748701971038224) (lf 270361) (lf 270361)) (node (lf 15503843527) (lf 981886979791339578) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 1062970471157170268) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 1098979471933440056) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 120959835799626) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 756690501989793816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129206509461643) (lf 138546787582048) (lf 129206509461643) (lf 129206509461643)) (node (lf 17181843692) (lf 90169080578056) (lf 17181843692) (lf 17181843692))) (node (node (lf 2885804043) (lf 89620667023388) (lf 2885804043) (lf 2885804043)) (node (lf 129205167038635) (lf 774704900902060060) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970752647314) (lf 860288693830090772) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2072701) (lf 882782498147827724) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 981883685752750132) (lf 5570453523) (lf 5570453523)) (node (lf 8929043885775664726162) (lf 837761896110571560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12987084341976450695248) (lf 990896933328093234) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3318163) (lf 8117396144929766834212) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875818004) (lf 6346436645261274316816) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 66524279021593) (lf 102261024309294) (lf 66524279021593) (lf 66524279021593)) (node (lf 13282196226605860044840) (lf 122608834707526) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195205) (lf 11409358890) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 107214597963811) (lf 909834882237677636) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1134999473395925016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6241787973) (lf 14966390792) (lf 6241787973) (lf 6241787973)) (node (lf 2007157) (lf 8117396129536604045320) (lf 2007157) (lf 2007157))) (node (node (lf 3020136461) (lf 774711505823563816) (lf 3020136461) (lf 3020136461)) (node (lf 95119232770189) (lf 8855247889082935050268) (lf 95119232770189) (lf 95119232770189)) (node (lf 2007189) (lf 1062930883168428052) (lf 2007189) (lf 2007189)) (node (lf 139104664527069) (lf 6789140490831622602772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182836931262867980292) (lf 1080966176089964602) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973740181) (lf 9298239969427482083368) (lf 101716973740181) (lf 101716973740181)) (node (lf 1876131) (lf 105015709335608) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 8707745998485074772004) (lf 3490073) (lf 3490073))) (node (node (lf 270359) (lf 774698307187736592) (lf 270359) (lf 270359)) (node (lf 855786745484361882) (lf 131949449314350) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224444023324234301610) (lf 111063493050442) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211601) (lf 882803390479368242) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1006706695) (lf 107212048089104) (lf 990902974870585418) (lf 1006706695)) (node (lf 57727112241189) (lf 6442827800) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 1098983321566609416) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147507) (lf 1062924286098735112) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 927848737165393964) (lf 5301739535) (lf 5301739535)) (node (lf 3154485265) (lf 1080949680529866780) (lf 3154485265) (lf 3154485265)) (node (lf 121510733439179) (lf 945860936114782244) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 828743702276407316) (lf 2105591) (lf 2105591))) (node (node (lf 100065692762246) (lf 119859854639194) (lf 100065692762246) (lf 100065692762246)) (node (lf 31339772796967) (lf 8855247897879028072492) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852630117) (lf 14966997074) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 97867675353126) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 810727104206766096) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 1135006070466150452) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167084) (lf 134155384815696) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408225) (lf 7453367412465659838520) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13745036271623) (lf 107214463729688) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999369) (lf 6443155480) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434513) (lf 122604942393356) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615723) (lf 101164465455116) (lf 8389615723) (lf 8389615723))) (node (node (lf 5435957261) (lf 113262784528430) (lf 5435957261) (lf 5435957261)) (node (lf 32439284424723) (lf 1080956277062221864) (lf 32439284424723) (lf 32439284424723)) (node (lf 8389402717) (lf 882810541734133802) (lf 8389402717) (lf 8389402717)) (node (lf 8658067553) (lf 1098959680724140052) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644171) (lf 927820693310210064) (lf 3959644171) (lf 3959644171)) (node (lf 9076653868811560468630) (lf 981879284820557868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274535) (lf 107764957970500) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 882796793409601574) (lf 3424567) (lf 3424567))) (node (node (lf 794657) (lf 8855364976076177129488) (lf 794657) (lf 794657)) (node (lf 1035941177349128326) (lf 1080977167783559246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 129749620686943) (lf 16175194319) (lf 16175194319)) (node (lf 3260781) (lf 1062950674377801784) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 14764703824) (lf 1597575)) (node (lf 99517145063557) (lf 981870486713761816) (lf 99517145063557) (lf 99517145063557)) (node (lf 1053962173196812426) (lf 134153237332063) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896979) (lf 738665112659066888) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476770955) (lf 819744752848519196) (lf 11476770955) (lf 11476770955)) (node (lf 1053936882281627786) (lf 774704904257503260) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728661) (lf 882810540257738772) (lf 1728661) (lf 1728661)) (node (lf 68727329366109) (lf 9002893890470824935436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161191059) (lf 107214464286772) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 8855364989270316662824) (lf 31339638579237) (lf 31339638579237)) (node (lf 12987084341976450596896) (lf 1098983324385181746) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 108862657576996) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 7600815242275805528080) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416630964) (lf 113256140750894) (lf 12416630964) (lf 12416630964)) (node (lf 7315742795) (lf 1004423676470984774) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 990885382684540970) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 138551552344099) (lf 107759119499332) (lf 4630683653)) (node (lf 127005875314855) (lf 837764092583575576) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241787917) (lf 909832137216704520) (lf 6241787917) (lf 6241787917)) (node (lf 68727597867061) (lf 9127460872) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86321394720901) (lf 92369916264488) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119165653132) (lf 8855256896282189807644) (lf 95119165653132) (lf 95119165653132)) (node (lf 1098999269451923604) (lf 860285396368900132) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1139548161054703836) (lf 6789149498030877360148) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99516339626117) (lf 113262784593998) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 837764092583591980) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892515) (lf 13154902084) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 909817291662245924) (lf 3490077) (lf 3490077))) (node (node (lf 778267) (lf 810727101253926928) (lf 778267) (lf 778267)) (node (lf 9224227823600260169882) (lf 819754096281436212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389533805) (lf 1062960569982378058) (lf 8389533805) (lf 8389533805)) (node (lf 3277139) (lf 1098976173398556722) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4765048839) (lf 1080953530431176720) (lf 8707854105766852788298) (lf 4765048839)) (node (lf 31338833174537) (lf 819754091852234776) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 860277698176778252) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 6125057699778824273932) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723143) (lf 94564442988588) (lf 5301723143) (lf 5301723143)) (node (lf 925743) (lf 6862963506918730334248) (lf 925743) (lf 925743)) (node (lf 9224371956933029675210) (lf 105014367158308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 111060607123476) (lf 2056439) (lf 2056439))) (node (node (lf 84626873552489231146975240) (lf 13087211616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11437512781245968597014) (lf 819749696624312364) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7852564517) (lf 1564776) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 828753596270444582) (lf 3309863) (lf 3309863))) (node (node (lf 1826959) (lf 6863008529720864587792) (lf 1826959) (lf 1826959)) (node (lf 1613957) (lf 100062001283126) (lf 1613957) (lf 1613957)) (node (lf 1135039063399366828) (lf 115455701016658) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3514795) (lf 8707746009480191049784) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061028098481635332) (lf 113262784528408) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 131948912312344) (lf 101716168319113) (lf 101716168319113)) (node (lf 62128917192721) (lf 1004423672578670604) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255266907) (lf 8117396131735627300876) (lf 8255266907) (lf 8255266907))) (node (node (lf 88520417976457) (lf 119859854393390) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619602099) (lf 6862999535715749363752) (lf 102816619602099) (lf 102816619602099)) (node (lf 16980353243) (lf 1062954526829281322) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 7453232293481722200100) (lf 1056889) (lf 1056889))) (node (node (lf 10537361547) (lf 79172890460176) (lf 10537361547) (lf 10537361547)) (node (lf 66524279136309) (lf 1135001672419639340) (lf 66524279136309) (lf 66524279136309)) (node (lf 16040911015) (lf 1004423676336767044) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 91266445082662) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 1080943082923016208) (lf 319523) (lf 319523)) (node (lf 1613961) (lf 119853210615894) (lf 1613961) (lf 1613961)) (node (lf 1974385) (lf 6789032397843495747592) (lf 1974385) (lf 1974385)) (node (lf 3178869) (lf 120959433146436) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 13288210502) (lf 155655)) (node (lf 1400995) (lf 9298140877041540218896) (lf 1400995) (lf 1400995)) (node (lf 5302214667) (lf 1080983764853325914) (lf 5302214667) (lf 5302214667)) (node (lf 7584194641) (lf 6789068426640514777096) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731907717) (lf 13087211544) (lf 9731907717) (lf 9731907717)) (node (lf 101166412497032) (lf 756690502392545308) (lf 101166412497032) (lf 101166412497032)) (node (lf 63227757748243) (lf 1062972117002059788) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980598971) (lf 111060070252556) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662170760) (lf 10939727918) (lf 87970662170760) (lf 87970662170760)) (node (lf 133602810945683) (lf 8855247895680004816936) (lf 133602810945683) (lf 133602810945683)) (node (lf 1826911) (lf 14966734898) (lf 1826911) (lf 1826911)) (node (lf 17249042672) (lf 97867541135396) (lf 17249042672) (lf 17249042672))) (node (node (lf 12550627467) (lf 6641530507245635469328) (lf 12550627467) (lf 12550627467)) (node (lf 3825639465) (lf 98962489376814) (lf 3825639465) (lf 3825639465)) (node (lf 66527500754985) (lf 1062957271447494724) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375425) (lf 828755795293700138) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3408255) (lf 14764802140) (lf 1597587)) (node (lf 6641602578041397330052) (lf 92362064068632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436432397) (lf 738665112055087112) (lf 5436432397) (lf 5436432397)) (node (lf 16577896691) (lf 93467615510536) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 981891931620196380) (lf 13624369291) (lf 13624369291)) (node (lf 3020251149) (lf 927827290380156956) (lf 3020251149) (lf 3020251149)) (node (lf 14161584277) (lf 105013293219860) (lf 14161584277) (lf 14161584277)) (node (lf 14020088513050675347548) (lf 76972793921548) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14161436819) (lf 981891933365026870) (lf 14161436819) (lf 14161436819)) (node (lf 64324987412501) (lf 8855419032465845207080) (lf 64324987412501) (lf 64324987412501)) (node (lf 942183) (lf 1004410481391730744) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 11006705700) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 774698303832293392) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32439015923739) (lf 131948912230446) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906726091) (lf 1062972120894373958) (lf 15906726091) (lf 15906726091)) (node (lf 3391821) (lf 11946033202) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 774708755769425936) (lf 1098986069003403332) (lf 10000375941)) (node (lf 1035920284480454790) (lf 1080958476085461016) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7315628045) (lf 1004418174752014344) (lf 7315628045) (lf 7315628045)) (node (lf 139104664576181) (lf 134149546344456) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 702640716170477700) (lf 94568939110444) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154468903) (lf 981870487116922908) (lf 3154468903) (lf 3154468903)) (node (lf 51133398278219) (lf 891817740586237988) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 801722102901522452) (lf 1007735) (lf 1007735))) (node (node (lf 1237015) (lf 119859854393430) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 1080958476085477420) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1990819) (lf 14966898758) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 1062939679261327396) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 79171280027664) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 1080962874132316212) (lf 565315) (lf 565315)) (node (lf 132507057873069) (lf 122609640030288) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490135) (lf 111063023042616) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208351879) (lf 89620666875928) (lf 129749620686928) (lf 11208351879)) (node (lf 7046766629) (lf 1080963973643681816) (lf 7046766629) (lf 7046766629)) (node (lf 1071978770998050958) (lf 9396019212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926621122665) (lf 738667310071709708) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706443) (lf 94568939716652) (lf 13892706443) (lf 13892706443)) (node (lf 7583670289) (lf 774711502937882664) (lf 7583670289) (lf 7583670289)) (node (lf 1810525) (lf 12819152934) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 134150351650836) (lf 2023647) (lf 2023647))) (node (node (lf 10330428900450345582600) (lf 702640708586242064) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 135802102669479) (lf 8855364991469339918380) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443547845) (lf 16376127604) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 111061815083046) (lf 3457327) (lf 3457327))) (node (node (lf 270365) (lf 819734305072136208) (lf 270365) (lf 270365)) (node (lf 12027664488512300269574) (lf 1135007169977778230) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584210991) (lf 120959097700444) (lf 7584210991) (lf 7584210991)) (node (lf 3309923) (lf 990893079265935416) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 129755660517446) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 1080943083460100112) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 58829979607051) (lf 1135026961187274842) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175186156) (lf 6125057697579801018376) (lf 16175186156) (lf 16175186156))) (node (node (lf 1138699) (lf 756694358065217564) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 756690505747988508) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16309248211) (lf 1004393986301149204) (lf 16309248211) (lf 16309248211)) (node (lf 16846250171) (lf 129751768203276) (lf 16846250171) (lf 16846250171))) (node (node (lf 1812111379) (lf 837768497676632116) (lf 1812111379) (lf 1812111379)) (node (lf 133603213598867) (lf 8855256902879259574312) (lf 133603213598867) (lf 133603213598867)) (node (lf 778319) (lf 1004413779524010034) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 101166076067876) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 8855139796094808195088) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825541145) (lf 1080963973643681838) (lf 3825541145) (lf 3825541145)) (node (lf 108807751488355205487820840) (lf 909835989198389318) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522881) (lf 111062083518506) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 107212047671312) (lf 16375513192) (lf 1409359877)) (node (lf 1368103) (lf 92365419511832) (lf 1368103) (lf 1368103)) (node (lf 7315628107) (lf 860288693024784392) (lf 7315628107) (lf 7315628107)) (node (lf 16846315699) (lf 101164197019656) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946296333) (lf 89620667629596) (lf 1946296333) (lf 1946296333)) (node (lf 3020201997) (lf 1134992876326207516) (lf 3020201997) (lf 3020201997)) (node (lf 1810581) (lf 990873288258060308) (lf 1810581) (lf 1810581)) (node (lf 141304224719085) (lf 8707854071681992327180) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15944596496389) (lf 1135014320695902262) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 92367030583336) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925349) (lf 945860937456959544) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 882795692287361060) (lf 3326229) (lf 3326229))) (node (node (lf 990878240020267148) (lf 7600833256674315042832) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 138001260109995) (lf 131948912312366) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846250187) (lf 1004418179181199434) (lf 16846250187) (lf 16846250187)) (node (lf 3457359) (lf 134152364916786) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221666949) (lf 878300893047848976) (lf 108858631127110) (lf 13221666949)) (node (lf 2751782949) (lf 102258474074136) (lf 2751782949) (lf 2751782949)) (node (lf 44535523139655) (lf 1062954524547579912) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549813) (lf 74773770665992) (lf 16980549813) (lf 16980549813))) (node (node (lf 774704907479523460) (lf 819749701120606252) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026049777679) (lf 1080949679992864796) (lf 61026049777679) (lf 61026049777679)) (node (lf 104576584825608357357961242) (lf 1004413778584485924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974943) (lf 7453313349478921994260) (lf 974943) (lf 974943))) (node (node (lf 5838921751) (lf 13087211606) (lf 5838921751) (lf 5838921751)) (node (lf 1098977826827436180) (lf 810742496698466348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7852597349) (lf 1826896) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 1062939679261524004) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 6715425569931664982032) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 9298140896832749518900) (lf 1614019) (lf 1614019)) (node (lf 139104396091565) (lf 129755190755408) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490139) (lf 129754720993336) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13356032135) (lf 107213926793240) (lf 1099008059235991656) (lf 13356032135)) (node (lf 3825541129) (lf 113256140750872) (lf 3825541129) (lf 3825541129)) (node (lf 7583965263) (lf 909804096918732812) (lf 7583965263) (lf 7583965263)) (node (lf 13872528070710259417144) (lf 747674510937079820) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1140973581) (lf 107214463729710) (lf 1140973581) (lf 1140973581)) (node (lf 11216124825265393434640) (lf 837761893560336424) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8389369947) (lf 860288695306485802) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 990873288056635412) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 810727101253746704) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651925158) (lf 1080958476085805100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892455) (lf 909834889686761540) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 129753513033766) (lf 3326259) (lf 3326259))) (node (node (lf 6509830169) (lf 8855274904083629555728) (lf 6509830169) (lf 6509830169)) (node (lf 13893165191) (lf 102262635233338) (lf 13893165191) (lf 13893165191)) (node (lf 110620845065368920025317422) (lf 1062970465587028060) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3260777) (lf 990893080071340088) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 13556842570) (lf 1138823)) (node (lf 99517413531813) (lf 774704900767711256) (lf 99517413531813) (lf 99517413531813)) (node (lf 1053962173398212802) (lf 1135039055815180400) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 7231862342004387381256) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 107212853067804) (lf 5033517067) (lf 5033517067)) (node (lf 129205167022219) (lf 6641602571436743295004) (lf 129205167022219) (lf 129205167022219)) (node (lf 1810643) (lf 1004403881905946644) (lf 1810643) (lf 1810643)) (node (lf 68727732084845) (lf 8117450174931155845132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10134659219) (lf 981891933230809140) (lf 10134659219) (lf 10134659219)) (node (lf 8929061900174174208146) (lf 8855274917277769089064) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12986944728738600452128) (lf 105015306682418) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326211) (lf 828752498369429540) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875817996) (lf 756683905322778640) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 101717107974313) (lf 1080966172666970158) (lf 101717107974313) (lf 101717107974313)) (node (lf 13282196226605860028456) (lf 945864786217418822) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3260741) (lf 129753781469226) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 13086933027) (lf 8117477227315245695044) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 94561087356952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315529797) (lf 882810539452432392) (lf 7315529797) (lf 7315529797)) (node (lf 68727597867123) (lf 828737105206640648) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321394720907) (lf 92369915854888) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125925) (lf 810733702887145500) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832672917) (lf 1062972117538930708) (lf 14832672917) (lf 14832672917)) (node (lf 1153060609606975724) (lf 90169885884436) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99516339626131) (lf 102265521111098) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025331) (lf 1134999473396580392) (lf 134702591025331) (lf 134702591025331)) (node (lf 1925351) (lf 1062954527768805432) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 9002893903664964468772) (lf 3375389) (lf 3375389))) (node (node (lf 778273) (lf 8855211853688846254096) (lf 778273) (lf 778273)) (node (lf 1126004372998078634) (lf 1135039055815114798) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1941613) (lf 111057654505546) (lf 1941613) (lf 1941613)) (node (lf 3244369) (lf 9002893911361545863218) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617319431) (lf 981891930814890000) (lf 111057654382666) (lf 2617319431)) (node (lf 3825541159) (lf 131948911902744) (lf 3825541159) (lf 3825541159)) (node (lf 61028197523471) (lf 1099000913752653832) (lf 61028197523471) (lf 61028197523471)) (node (lf 8121147495) (lf 6789068428839538032652) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154239499) (lf 981879287706239020) (lf 3154239499) (lf 3154239499)) (node (lf 7583686701) (lf 9298239962830412316700) (lf 7583686701) (lf 7583686701)) (node (lf 138003542139083) (lf 945846088077295652) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 8707691946493453205524) (lf 2105583) (lf 2105583))) (node (node (lf 13745439023113) (lf 1135026965952036954) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 810742498980167724) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315693637) (lf 14765514844) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 7231925408891845099558) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 8855247882485865283600) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 1080962874669400116) (lf 1613893) (lf 1613893)) (node (lf 1080994218402152620) (lf 990907379560972370) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3440993) (lf 882806687403638840) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13745036271621) (lf 107214597963800) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168335525) (lf 131948912230424) (lf 101716168335525) (lf 101716168335525)) (node (lf 7584096337) (lf 945832893937762316) (lf 7584096337) (lf 7584096337)) (node (lf 8389615707) (lf 7231952416195958210572) (lf 8389615707) (lf 8389615707))) (node (node (lf 5435957257) (lf 13086933038) (lf 5435957257) (lf 5435957257)) (node (lf 63225878437907) (lf 92367030173736) (lf 63225878437907) (lf 63225878437907)) (node (lf 6510321693) (lf 891817740988891178) (lf 6510321693) (lf 6510321693)) (node (lf 1056893) (lf 6789149506826970382372) (lf 1056893) (lf 1056893))) (node (node (lf 6107127819) (lf 981863889643962384) (lf 6107127819) (lf 6107127819)) (node (lf 1515577) (lf 9298140892434703007788) (lf 1515577) (lf 1515577)) (node (lf 7449927751) (lf 122608700489796) (lf 7449927751) (lf 7449927751)) (node (lf 3473719) (lf 891803991053746214) (lf 3473719) (lf 3473719))) (node (node (lf 10805813393) (lf 927820696129224720) (lf 10805813393) (lf 10805813393)) (node (lf 1630405) (lf 113257751511118) (lf 1630405) (lf 1630405)) (node (lf 16040943823) (lf 129757338239080) (lf 16040943823) (lf 16040943823)) (node (lf 3211631) (lf 108864805060676) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 852048) (lf 1204363)) (node (lf 125906229469349) (lf 85768349646872) (lf 125906229469349) (lf 125906229469349)) (node (lf 8634058124478159274122) (lf 630578720997998600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896947) (lf 9002749773083725561864) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624254603) (lf 878301993364799516) (lf 13624254603) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 8855211860285916020764) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832787653) (lf 1004410478975811604) (lf 14832787653) (lf 14832787653)) (node (lf 114852675792889672658419804) (lf 909804095912099852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013723795) (lf 1135006073083625524) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 927833890268758056) (lf 31339638579221) (lf 31339638579221)) (node (lf 843877) (lf 12819300408) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 111061680865316) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 756683908678221840) (lf 121506572230797) (lf 121506572230797)) (node (lf 101717040857256) (lf 1080977167783411758) (lf 101717040857256) (lf 101717040857256)) (node (lf 7315742763) (lf 108864469794886) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 101167015591986) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 89619861536784) (lf 1062957271447371844) (lf 4630814725)) (node (lf 127004935774343) (lf 927836086473162776) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315529741) (lf 1004413776705437704) (lf 7315529741) (lf 7315529741)) (node (lf 13724918087124272316468) (lf 115457848393736) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 95117487743109) (lf 107213658783784) (lf 95117487743109) (lf 95117487743109)) (node (lf 129753983303844) (lf 927827291588378652) (lf 129753983303844) (lf 129753983303844)) (node (lf 47834326425623) (lf 860288694903832612) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609204256988) (lf 91269397528596) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10537312389) (lf 981897981551394894) (lf 10537312389) (lf 10537312389)) (node (lf 101716973625493) (lf 927836086473179180) (lf 101716973625493) (lf 101716973625493)) (node (lf 1990891) (lf 13154115652) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 8707773020082839044132) (lf 3522845) (lf 3522845))) (node (node (lf 188431) (lf 819734300642885648) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 837768494790950964) (lf 1564859) (lf 1564859)) (node (lf 8389501029) (lf 1062972121162809418) (lf 8389501029) (lf 8389501029)) (node (lf 3342675) (lf 8707809056576439468082) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597689991) (lf 1080971122617221136) (lf 990907372917112912) (lf 9597689991)) (node (lf 57728185999399) (lf 98962489376792) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 738667311078342668) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 6789140486433576091660) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 107213927219244) (lf 5301985295) (lf 5301985295)) (node (lf 7583686673) (lf 7600833269868454576168) (lf 7583686673) (lf 7583686673)) (node (lf 8191345281055680184474) (lf 90166933577764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 9932767252) (lf 2056431) (lf 2056431))) (node (node (lf 10330320810210796666888) (lf 138551552344160) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101717107957927) (lf 819749698234925100) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778560549) (lf 852063) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 8117396146029278461990) (lf 3326247) (lf 3326247))) (node (node (lf 8191210140627507527822) (lf 7600878292670588829712) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 1080963973643943990) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1062964968028889170) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 891813886658396216) (lf 3539297) (lf 3539297)))) (node (node (node (lf 92918464454791) (lf 10939449368) (lf 92918464454791) (lf 92918464454791)) (node (lf 828755251310133384) (lf 8053850136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12396716473473078771728) (lf 76972794044428) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8255135803) (lf 828739304229896204) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 10939531310) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 100617462112403) (lf 7600869298665473605672) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832853149) (lf 1062972119015325738) (lf 14832853149) (lf 14832853149)) (node (lf 8657969249) (lf 747687703466000420) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550643867) (lf 1134986279256260624) (lf 12550643867) (lf 12550643867)) (node (lf 3825655849) (lf 1080958476622889004) (lf 3825655849) (lf 3825655849)) (node (lf 16577781959) (lf 107764958167108) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 97867943788586) (lf 3391803) (lf 3391803))) (node (node (lf 352291) (lf 1134986279256768528) (lf 352291) (lf 352291)) (node (lf 13289160840) (lf 131948912312406) (lf 13289160840) (lf 13289160840)) (node (lf 62129856946281) (lf 76974940848136) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195253) (lf 13154189380) (lf 3195253) (lf 3195253)))))))
set_option maxRecDepth 524288 in
private def p32116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d48a95149877e4522856c511215944e613c9138a27b081c89e5131877e44c2116c20304594436101910ca227168488950f387a643ca87ac3d321e943f631890fca1cf0f4c87350ef87a643ba872c51121c942a61df90a8a137140484d5077809a41da115c2030455089e101822688d7144c2354299840e0a6214ec20705390a6e103829a89bb144426e441f87a6107a20cc3d30831105e1e98416a12f082484b44658a261192231c51308c511a6289846886df0f041b7437387820dca1bac3c106e90ef61df83bc876f0efc1db43b5877e0ed2124c20504910916102824484970814125429f840e0a7a188c20906210c561048314892b0f5424a4243840a090a1b6c3c106d90dc61e083708633082418c431384120c4a18bc209062d0a8610382a087eb0f441fa441b87a6106a20ec3d30839139628884e489c3144427044df8a22137a271c51109c542261e99088a2af0f448ab513b8aca44ea893c207224d44461019110836308240d8510382220be48818134a2b7456c083517182c245be3eb8733901e1cca3a1c743038545b601e83d8a2d704d488583d8a2d3044c58847c78fba1f1a3bac80f0ee9459e0bf81a6a2cb090c122800d0a5a08aa8b1c63f07b245863cc8802a2bf0444588515d8e5a200a8adc067048d45660c490aca2af01bc2c183f4a2ab0824343868106310f661e383d8a2a714243818518a2a31a1428086b8a29f14b4067514d83ce452e0b781948e7f1e4439f51498d0e0eda28ec5090a39451e2f985f10a9145163eb880d901e2032515c39107260e0c515486b87220e4c43551439c1237fc0c78e40a21315ac8844b11878e00f4099910b07b129a65888a68a28305f405d81a691831c142e786b680f32304443807910c544fe460838f110d44f61e985b30a9144ee02482bb019d0ee61df83b8a2730114031808c96230e3c1c08b1094d329a41bf8a32a26f005400e808ca26b061c1dd51338b0215f437642f984020be2898c6870771436638290d8a25f080c2b280cf0b921522896c57300b2164c03e912b8fe21c7e3e8871e87770efc1dd5129877e1a1c1dd51278b6602a414f51258de218f4351512383ee030408251219ce20aa4747511b8aa2164a147c1ff01220a3a88cd11922363a5c2158eaea237446488d84291d35447e2a883d8a23b080c13b83710495446e21791199d463a842208e929bfb10f421c8427206d2ef607a80f71bf929768488a5d07020e4c5de4a5da122298c1c18a5ca22f01340a25115886210b4821511383fe025c14747998fa21e62888c56b00a208aa887c5690ca51cb63e8872ca21b0124113422d809208b2885c79b0e5f1e14397510980a2033a84cc5832131441e37b83c2a20b030405d86bf00ce00a2881c1090e4d44061e8851307e91dae04b828c821320543b541038212072408150ff84060cfc026822aa1fb049c24a50fb805242741868370a1f30ad487bc049019d43d604f8418a1e706040be84188ecb20943b250f18faa1ce640e873884531a0c3408548819f080c11440cb8196003c0674247840a091a877c09f0835426610290989d533aa481f90e920693aa6877842d08563aa2877d059088a3a7a876c6850a021aea875c17109a143a6219842b1d29439e04f841ca1cb1a2424784e0a1c7438c81f84431d51438e22084471d2943867529063088a40ea86fc78d0fb71f743ed50dd808e429401450db8cfe05e41d450d98be21bb286bc511077e1a4437641b18c62049c18a41af835e07140d850d5864e044409a50d38aa6084a868c253219f0844866c07b21971d3438ec8170e39432634386eca18f1f044128730a18b09b410850c384ce0a9410850c18d3a190285fc0c5033a06840ef47118e22200432050bd822604d285dc1e9038614643a088250fa542e609a90b78ea21cae3fc872aa16b059433790b38e6a1f7440850b18b521524011829ea15f052c32d835d0cde1dcc4128808a15b1a1427050ab87a642aa30ad0a50289183e30786d70c2942ae2d980a908351c567e782771edd1c3e2a7871d0e3e1c3c38a87ff0fe218fc2938592a1531a3c1db50a58232045c0ef507784060cfc13b82268ebf1dac40a87fc8eaf42943ab46bf833a068405d81df022e1d7a35ec6bd0da61afa3afc205018e00a40ce81a120ed119e28984668e331c643af47a38eba1e763e887a28e171c2c3ce50a78f3a429640a87ea8ec320543b047bd8e221ef2851c57307d11fb62c9879f8e1e1fb23b1c70f0f3d1d663ac88170ec5428640a8756a13f080c11647238fb217763fd87228bb3177429785d8a13b054c0a88028a1371a140c084e0a13301bc12448198efa209440c5097866a046c18a509580fe0214014509387160de41c38b10a1230e2c1bc838914d1423e15982a71f2d423673e80f31c693fd630486071fe9422e0e381cf035942260be81810839421e1e983cf210e40642228ff8a10f10cc2169000a10b081400e853b0495420e0e481d1035942061af839c842307ec108507d840a14e4185824a90bf217c83e507f9f923e9c18e8f2090bf217c7958905863a3eba42fc32106563c1a425c84b120a0b6c42f49c185ba0bb44e0507d9e1e3e7c1928fd0a0f7181c304902c9f83181c3048fc0a0f30e241c5888690970b74176884aa0ef01ac0ef507585ba0bb44e5507384ee0b12838c1f50785) (ReplayFast.packedGroup 6 0x434c8e9d1d324522dec1698bb0a45311b45d082d316d1489e14e80a1013a0412912c77d0755474e5df91d302b92fe62368bf882bb05745058477141d1cee0bf913082bb11e423d8c1081e3053c32e81c30ef20d6a077c16f03ca03c40c880ef01e61d04399815c81e31cec39b87330e2e03c40ae52238ac2194a11cc057047148860ca81b902b9487e33b86a4a43b059439a8778a43713d427d8ad0a43311643d7c7af0fb1485e08d8310a42b45cc88e86a28da31dec368520381aa034c5d0519b8dea466a8f5c6dd09c146a61ea83d309bd469e0bf81aaa34b19741ad4bdb803205125ebc18503bd2f4e2718bcd83a2119a5e4d1a5032d2f160b78679234e065a062c04701892e2e3be87170752051c178837096af1e143c14b0983a2138a55bc79f0fc5298e03991f69237246c5e949d98116041a48dd1eb13b2480c5eb891b156e07dc5848b8b179a2d5a48dd20317ae246c5318bdb0e0a11b48698bc494c7480c5eb8703123613e458481c914c611b45e291530bea11a43eb87d507be1f144008bc9029a130c36391a90c1d2c268f589d903ea1c0c48d846d178a454c07287df020e1e3c58483c296af0b4c5ab4101835e420c0d68101008602048fc468f8d1e0a541dd405f8086017c01451fb80be02328f6d11d22e545ee0e881069613022c8fd491d8b66119a48dd1ed12362c24060891c961345ec58491a323d9246e48e891b24062efc5eb521383160ee25dfc5cf0c1d246e48d891d96ae0b4c5c5491b97a62adc5ed920317ae1bdc27d901d03ce146c28287d50fbe1ce4400878f0786246c056819723ba05a45df869107760ae4307491b8dee47b448e891b0206484c35286730cf22efc8bd8b09237a01fc52e818b07760ee4902c2932409484e2db860ea423159484f520f8f8a1f5a906c3ef08d1482e3e687d4a4131cf43c651c1a3820f62903c7c10fa61472902c3090051480e16e8b8aa40304ac0b051ff8512475a8fec07302c947ee584838f14c547e60bd817d005147de11782848f5b1f343d651f582fe44a28f9c17b027206aa8f8c51d22de059a8f7c6d50dba1aea8f6c9d923d70b6c5c54bcd89ea13a45ed8bcd0e0a173c87651e98806479e2f684588c5b18b437651e5809a427a8f1c79f0e9947862d882a0a3bf1a3c1dd51dd82de065a8edc5dd0fb2145a8ecc4f90dea146a8ebc16f0cf20eaa8eac5a90535474e06091a2a3a30abc73951cf8d4a47364008788a39714748b78164a39301cc1178282a38f05bc8e2c1970e721f5428b51c3842647063aa879aa37f19fc20184d0a37b021405f8102a3770f0c8be8164a37342741b951b78d2213928dac08b234146ce2e68548a36302fc05c8028a35f05bc27c81e90faa1ce40578196a35b011c06351ab81c6041a8d4c5b70d49469e35291a58e7e20828d1c08b020546860728106a15f42bc0cb519f82f213428cec063048d466e88f851aa333060427151978bca11628cac1d10201464e0b884f3232319dc268518f87f6041a8c6c785103d462e0c5869109c546263c687db0a391c96392878ca30f01141155185a1e2065a8c1d0df0a35460604f80cca2ff1a14271517d8e6a1e328bdc2d9171545e63978748a2ef1ef43cb44cf8cee133a8bac42d1e5d44fe8b9911f8d4a447640087d4a22b1e643a351058fca1f4a87dc3f507fd017e02f806103bd43ae3898746a1d3070c3f450e38bea11a2870c017011943662ad9162a1ab19dc40350d38bea184a868c045044d430e37a90c189f245ca85fc7830dea13e43ed9172a177049c3188316a163200435450af815a040a851c6a30aaa1a92534c047220928ae02390be90d74474123482d878243ea415c509217520a601890d08a331bec28c4827840e42c2412c5552181208e1c290ae903b438c870481b8866445240bc033223d1a0e34190d8902b21ac89f480f945629a23b5c5a10ed5201e28590ea8ff70f2485147dd83f6434a3e8c42521d11f3e01e90d48f23154c861420d83f60832148c1ff05210a360ff828c8a37142428d43e587920f921f5c3c907d508e60fe8238846f07f411b423583fa08d2109c1fb0425083e0fd820e842b07ec10a42fb84020bea245c3cd09150f9e1e483e687d30f241f44489879a1222266c50b0999134628584d088b3143c22c44cb8a16132a3a2c7910e891e3e3c8878e8ef71e443bd41c38fba070a39ec7dd0e791ec63ee87b08f0b1f743e747258fba1c9239ac7dd0e69002e3c2800a8eab1e143aa47218f0a1c823b7c7850edd1c4e3e887128f5f1fec3d747678ff61d9a3b8c80f0ee11f1640787c49003207440d47cd903a1f323d3c81d0f4d1dfe40e877e8fcb20943f24717904a1c5a3e5c8250f951f0641287c08f5720943d5477d904a1df23b9c8250ee51fe63fc88008f6f201c3db4769900e1da22f7c8170bdd1ed640b87b48fc320543f04709902a1c223dcc8150f711b4641686d08fef209c36847e990561b423f3c8290da11f9641186d08bdf1fdc2f7452b8fca14aa3f1c7e30a551f863f0852a8e931fa429547478fce14aa0e1c74703851d163a481c28e831d140e147178e82070a005c71700151c4e389800a8e1b1c3400547098e12002a269c50b09a5133e28584ce8983143426044c38a1a130a22dc50f08b512361e6848ca2e7142428c45158a12145228bc5090a2d45662889158a2a7)) (q (ReplayFast.packedGroup 6 0xefc00b8063054230ac676826d1b8a0ab41084dd3807e0efc1e082450496093400b8dc504220a8c1568de69b9f0efc1e08313062214e46e5c019049536d61df83c11b164a2c6844d93877e0f04685928b1b51187e30f8c411afd35e604e82a0988714dc2b790ef089a0fa2620cdf3086e372a30fc61f1ba64a1c6208d8b186e3614939827b049a34941588605063a083c3a5874d02121e7c2c7849b096a35e464e8625022a00ec6da838505f13106943803f1882313c939827b049a34dc18e87dd0e9a1e7c2c886091b9d310601f9287085630f46d88c430b3e0ac4614927304f633bc302831d049a310410a4c43885630f461d8625188530f601f9287187a0ac4939824d1b2531263cf859098870f0495c824d0486091493980170a6e310c20e84d50882312295cc03f250e0ac46c94c3b885600fc1e3928704021f8c3a487630eaa30ec12692b78562084261dccad0782090c122927300a6005c29b8c3b187a106c22687faa50f32b41e0856f0ae6092c0318c3a9ba7187c6568cc5184a331c6728ce124e615cc12686050b221fac6e9842b1995374e1e382011b6232ec2cf92870fc1187e1008cad077e0f0430f824d04da090c1228cc5198e33946708053002e14dc2b783c7054232ec2cf842b1996106c22687fb0ec64a1c3f1461f995a187c6e98d6d198e368c6c7d2b70856363a95bc03f195a36c467b82ad256b47041084dd39ba63314670842b199615cc1e482011b6232ec2cf8ded0e8e4a1e3128cd50882128466c50ff8a6e092a6f6c0330f320f626e9cdd31a7935d623a8d749ba700c46e4c57300b20f2440b879b0f2a1c843aa879f00f6084417385909b8b15cc6534db1877e36ae2d980a90541364e1088ca78e9a30763cf86238c0a164230fc3bf1b1636a460e8ce51bf20f1c01f861f1a0211142158c891b82027c943461f8ae60164100859f055a08443a587530e9a1c2c3f0871f0f3e1fec1f586250c46187c03e85910b26179492e86f90f8e1fa2639c57307921c2c3f087fb0b42167c226841b1b7531068f1859093b3167c3f048f984ee43fa3dfc5390631101e67389d91bda0ff420344c78f7a1e82203c3c1080e203c1d08d2c880f32b46c98c4100b20f240ed86eb08d231cc1268499096612ac2588db11b9637146538dc91ba643d42b981130c3200bc2a78dab098e12343df87bb0e421d8c3cf807b0ff61644203800b05be23e26f6cce713b237b2958c50f01be070a85bc38312e137b665686eb03b612ac6d884691b924ad42188daa9bcf0a646764dd7853633b26dac111064642da4ecd2b113b24ad46d8c6e303a6126425584e093b312cc95884ab13b2108c1fe8c3d1b6a1bac0ed86db0396184c08380f70c1234ce5048d1588da27d2656c3c118f3160c037824a93b336c46568425084e37b463c92b719b2276408981111bae4a7c68a49d98782379c4ec9273189209b495c83a11a6527660ed81cb13b24ac495d83fd18914aee6f381d30dc6138c36d86eb0c2603dc30489f514120d7450152b980760ca40ad90b6a56f32b437581db0db6072c89d827904ee379c6248d330c26041c0ad80f70c1225ea95ac3c1082e1064959c537002e092a958c6eb03b60f0423483ed07de092a957c5a721cd4ab600b80c6a557470410a43e58ae60f92954c4d521cd4a9e10a82e104254a962b987e0a5471de439a8160a5430f041d0529f877e0f0494ec1270c620c6294dc5a70ba54a661c08a49252f0b4c52c5283877e4a0a94ac3c116bf0e045af476d877e4752099c61b02224a4c17c876d02121cb43fe8133072618fa949c38307024a46099915d0c7d4a3e55782d915254a3616d8b88a51718ac18952898aca0aec11652878b660a82942c3c107394a0e04e8298a16f04cc85b87dca50301641f5527f8ae6446a93ec3c114b949ee1df83c106260c442988011045549e630d863e86ff0dfc1c08a28a4ef011493ac569045549ce1e0927180c6090a937c6790fc949b63b987868c5b18bc31646a58cf21a928f3c0df23cd14ae3de852aa4d71b54372860ca4d319640a684c2a43307cc06a92190a39432e03e90cb0425499e32c814d03de058439887c109860f7c1ff526583161a4427052158dea4852931c0e101c600a2930c16f0cf20ea292fc66106e90d76274840308da41520a7c65d029e0d720cbc4f9032d49760a684c18cb2130292dc4fb1789496617892578c6a0d3a92ace5504ca3d3a929c4f917894946928827304ca3c5a928ce3704ce384a8cdc67923351dee28e8b770ef61f7a927d09d00520bfc1b8524d86060ee286ec09d040e4372925c09d019948960f4817109da46168c29172a06f0e1481b4b77870a052c32d835c954705bc33c922495372a6c5bb84ed15452a6e27584f91535288e2758a22a49319dc8cd524783de059282ec6590cd52d6e0a5814d16b540de0a59240824b446440d9037088a4172090c1250242077a922c14d24812b3627a84f709d22b32921c4f509ee288a920c6fb239707bc8e5523f801a005c066523d83da1bdc1c483c2a47748e4505846d13ed48e623c847117ed48de1df817f03bd483607485f5241948d60bf83baa4531b4c309491d853a17dc48e51d3a452474a5fccbf9182146960a791a4a4670ce48f252318636485c42f522f8efe1e22914d22902ba48b60fb91b4a45716a414e52298e0a) (ReplayFast.packedGroup 6 0x90c00b856f0a7200640298cad186e36a46f18cd999ca1b8c0e983e9089a106c66c4cf784020f1c1e082450a6e090c00b856f00a632b41ec87930e161f8467a8c371acd33d61df82a11a5233bc1f485a1089a106c695479d8f3a1d1a676cced07820e8431a834a99db0cfc68f4ce58e1633863c983d8890f1c443d043eb806632b41e383bf0782091429b8243002e0a842b785390032014c6e288050dc6074c6858ced03fe0f643c9870b07d20fac226841b1a1a168404b87e10e12121c6898cd9892a125c2714c9d8782203c62e821724f931ce1e0880e98bb35744028d3d193a09dc68f8cad18ba327466c8033049a350c02c8c7300f60b8c1c99294994f34a46318059194d32761e08243001a327266cc799186133464d482db167132761e0914f0489317639087f30f3231740158033007a4a1c6109077185e332c64e82712235332e2b48345213d331e2cc85d6997b34dc69485730c4532ee29b85da991701ec62ec7210f360f6261ec3bf07820a6c95982988edb0adc3b64c37840a0f0413b834122c920166ae85511a791e6613c9272841f101c107876b8ed6154c2a88cc48ed735fc2af8cdc841f083c6ae471f8eea1d0230fc2db15b10c7637586db0c250ab629b85d2841f339c2038799055a0c7430f820f063a1e6460e824d04da49cc618420f99ce101c107464386a2310c1a4420f995a35b42b9820f186e00c402c826d04261d2c3a9874d0e161c7c3cf83e900f635d42c8420f995a35b42b983c124e6018c61e824d0496349429685370cd21dac34a8643100a1ffc3aa879f041e163c1518c4b8bfa175a3b5ccad1ada15cc62585d30e9a17f43cf858e8c3f339c20387990c3e0ab418e83c10ed600fc1ec879b0eaa084c10a824d04da0a8c12292730a5a14dc62a864f0bb51dae2038ce71b161584327876b049a09b49398c368ed7339c65684071ada15cc0fd83c118961d2c3a9874d0ec21c7c3cf85910bfa174c2ec85370b4e16a4151824b1ade33d402980630ed630dc01882df00f5312e1e08213041e00c41518c370bb6018c87f4c43877e0f04620c11b063130960a6905d15f742cc0b047998c3e0ab4662879919b91fc62d390ee8f3332b46638573078e0f0457d824d188230940318c3d049632fc296853718961fac3f8870b0f320f64000803918ba310c665842919b232ec01e8c8a99770f04031824b0a72421410283bf008604ec0148319197a080404e8cbb0b421f8430d84b919c9312e2b9927f0b2219a42fe8ce50c9e174a620c57300b20f1c40b87930e160fa43ca879f0f361c84019807b0b2211d46684afb8782203c1d08cbe8c3f187c620437f86fe2bea620c3c114ba0e7465f461f863a32b430f8c411b3e36a465683c1123619a41ce8d28988331046ae9285189531ce02c807c989715cc01f83c9123631cc6258c9d98aa19a46174c73807e49cc12682130e9a1e7c2c8927d0c1234b2627c6691235187e6208c4f063a187c64e4c4b84da084c3a98799102d187e1e08c730c3e3074126826b24e60e6c617461f8076312c30f927298e701646c98c73250a34d2639c03b02b609a48654c4f863a313c6398c9d1b263572653c0f300f532766568d4298e731cc25a8cb298e7313c60e824d04d649cc9428c2e989f12d464e4c41878229741ce8d24987714fc329431d99820c6c61d831d250a347a61ec27b24e530ee6e78d04985700fc95a475187820e6a156c2ad0ea20c6c6e78c3b185633741928d1698570c6c6e78cad1856331c6708cbd0c3631ca615c31b1b9e32b41e08325007e342c68c8c2b048609346f392b6987733141928d088ea30ab465687511ada35fc6628d850ae630ec61b826d0062329c1094c3b995a35b42b9927304f6093469282b10c0a19a4614c20f23c6163a3a8c2ad195a1d4430d8c411852331c6d18c3b04da363a61dccad1b4610ac61d8c3d0b3e36c467b4c29988230a4670803f1b26313c939827b049a34dc10986690e9a1e7c93f4d93807e09b46e44c299882186c6148c7398e630942b98201078e10ac6658db11976167c6f6874698e71bac36d927304f6183465f86050cd22ed404582db141d30a630d83bf07823074126826d048609149398c3b002e14dc2cf82a118511d46156875119ba345c01f8dc50c3f093430f4751878e32b46398cc71a16368c0fd803f253e37146cb824d0c32084c3a587530ea21e643fc88170c824a1c66ac5bb0fc131ce6c98dc5049a31cc60e8ce098e73714126929f0ae60f1c1df83c1183a335430c8c73049614dc29c8319003e046c1508c8b197600f40ff859f222a0f62639c3c7077e0f0402980170032018c18c8c250a7e205c1508793197607fc6394dc5877e0f043dfc243048a00643df4c1d807e187e8e08212855b32b41df83c10c3e3574156831b1b26307400c8063063214e431582451b1636a462a8ce51bf209340198dc4983b0ab418d8d93183a34f26ebc05902b601f260ec3c10486093418d8cad1be630746eb8cc69be733846ebc03f1ba747043ee4c1d877e0f0412585390632046c2b78243049a0c6c6e98c8b007a0f6460e87949ba700fc6e2cdc50fb9364e65683c11a12342c65e8d19007e30ac121824d1bce1f72156ccad077e0f046c98db51b9e32f468c803f1ba614dc6158243049a379c10882a3055a375a6f3c24d1b8930ae6e98537007e))) (q (q (ReplayFast.packedGroup 6 0x18962228c9e87c70a3c25784b316e50a3e6408cb7051e15442598d88851f32046508cb707c6338c6e78de11b8a33fc67585110a26105c2cc852f0966362401c8ce1079a07fc14787e1054618949198d1a9b3b0b1c3ad4ceb8a2615d42b98cea991f007c0a2428f879a1d843f0828f0c4a18641d28d1b067a37ea414c05710510f8e6508d6d190238143a6879f04ce154c65083e3191e188c65b43e38dd21b643068c81095e0f8a5b9c445088e35f21f1cdc5041602b41608e050e960abc01b81fb0a22144c6e78419082e023c00b85990a6e44046d3860516de2dcc5b388e5088e376c1f18d9c9b4f1d542a981fb1be237846d38443079a15cc6c48749097618646fd4e1182360512702c0370aa60abc13382109b67113c6c54ca1994212bc6d94df98aea015c13082369b9b154c8624ceb9b4e455c6754db3994a109c6544ca19b663732647c5130aea15cc6479157194136ce2598db3088637e2700c7b108b10f8e24283e30e1137e62188d729bef0cfc8f24deb82360c5a6d9cdb3096610b46be4dcd996210c4652433d8c56046c19e83169b8309f48c342158abe08526dcc5110a2643d26c5c05d0af20fa26c1c6191b2642f2640cc811b06362c6dc84211b9932066e68deb1902109c21f8dc09bd7144428990f51b72108c2558dea9be745143374dc19b8236e26f6c14d03de1bd48b891729bcf01948804de380ae1c22388c7110f2d32ee2968cba9ba7156c5884dcf8a22144c20c8417003e14fc24a4dc985ba2eb26e2c5110a2602a42d9841e9b8335b46fb4a71895a1ada06ec47714e1036606c80dd0e1136d6406866e9b5320043504da38ad208b26cfc5111afd365e32786b89b2745743204a7b86e20dcc180823d0a91287650e8d9314f213e453d4d9389da13cc5404d8f9afe12f2665c04d1995362e288851321ea35b464084451bed1fbe3fc87ee9b0b046c88b4d7f87aa43f26bac565230d35be2b291e49adb14442898d518b4e105a6a1c6f50d5134e6348818b077534d627a866b228a45ca511c20504060a0250eca1d1446287a697c705219134ae13986229a4b07148ca4d1d80ba08da68ccd19064a0c9c7014d199c0a0cbc7084d1786be0ee2689c68509b934362d485d69a17169c20d4d098b661072681c18109c934062b9805907d109261af824899ef15d411c47198e321d222c9c5730b2533d61af831499db1674875464d8c9a1ada64cc0a701520eea10ac03f0429324e01b80311c01322e149818707691d6e11b82ef0ed21d6a3a9c01f01990456660876b1a7a324c68281150646326208acd050abe00fc64c8c8b02221d2c3a987b90e5a04d424d84ad1aa204546ab4c938abe00fc64991c119150456278811499cf1bf41e18cb9972219aa649ccb919260cbc68e4ce5803e032266ec01f0541320e2158c8299730c941918cb8822b0454312848c99b34ac43f44cad8b4e176a645cc8b041d2e463c788128feb1fe43fa476f85f61dbc3a44b8582120be259dc37706911e4638c879a8ed71dac3c88cc095db1c24393479199b2359c6568aed07820efc189853f0622007c1508b3b1932185c085879119e2083c69e82c7007a0cb41e0929317092cee1df83c115da0c44189853f003e0a8430b927b17221e4469e83c7041e07f468f8cf104fa167c6188d5d102e15d488a4aed8666347c66e8b91195a1e4494f8d3d193235446328cc519e2044c30c803d0636083c12b82a9058e4a4c1e08aed042e2cea66eccd91acd2e4666c8b911acd33661df83c10c560cec1894b9197223582662c2b525052e465c88c64997b428411b4cad877e0f0419c921697231db4944833319e2347c15d820f058e0f046ae866925322e42653c15b16211e463c8855b1a791e463b587911ace15441df83c10c560c4c19d8cdc8f230bc46628db50676362a3b5c20b0ed61e4264ec01701913256008801f018d1e463c88d5c9917093c1094791841e0efc1e082551a7a00fc3c892170636374a62ec07b18ba08da644c6690c7d1e4669e8c89007e0efc1e08c8b06360c44189801f0a7e0a8464883d90f361d543c84c899a7a3224645c03f041e09546e94c899a7a00fc1078575253e0efc1e0831b065e0c44189810b003e185c29f862b054232246808de30f220f1c10781fd0e961ee43f0848d0b3e16842628df9255e370262ec2df0b21315629c824a88eb15cc02c859100f611d41f44c378ae62012617c07b22561642402c6090b211e662b98590880f14fc15043eb8066322a17bc2c5057a16a4150420f880e339c656820f0f3220146ae8c5d054632741f5824d04ee085c6928c2f1a52373c1e385731a06080462a82f70b321f8430d86251a72126c69742f7995a34a461780590402349401983c7186e34e417b808f0e12045469784a90222325217bcd290e160fa4226876104020efc1508cf5083633bc3f08d2b012e444c17b8708986f32b46948c2f00b21c2c1008d2500660f1c30d8c37192a1f8467a8201185e32b469480591a4a00cc1e3808f0e12045424e8d2e98ab00cc38d87eb194e0aec65e4c378c3608041e3811107b21e4c38587e10e12023c67a43eb993a1e6410283c122ca37141f58c2f186e33b462a43eb9a7a0f0412285370486005c2b785390032014c6e2820522ca32744028cad00660fac6768cf70c4a33946948cd91a5d33961e082450a6e) (ReplayFast.packedGroup 6 0xacc1548e8d1ffe3e54886829f06664aec2159016956f05fc1dc46398c720bac2de8ae88fa3089c81646258c4a18e657282d9168d189617582dd15b1089e29782270c4a1f441548ab70ad218e255bc625044e1f44154852f0dbe1b5c35b86390c0a2adc10f82d31a41449e1c98a609a432ed45db88e117112ade3028ab704e23266599839314612ade15486051f064ae47ac825b256d1f4630287d10ad23c3c5bf8393148d24764db88e585b62d1a3e8c6050dae1b7c2ef86b717022dfc30287d115ca23845aa821f1e5619a478748e18c7a0e2c7e847d18dee18141388d211fa2199434b87e5148e1e1c0f691068c4b4b6c312822720623f3c33482e50e2b0b4c5da4625844e3ca42b490311f9e19a45bf846185ba2d22113c52f044e1c5423082a90c4a18e69618c0d1e05189638a822708c214bc36f856b044218e431247199d0e10ac741463985664b3c95e84371d05189615482b30a5e189421b92d88c4b3e2c14f8e8288c3181423092cd0dbe1b5c35b856d17023cac34e84ab1e49118630288e111ca0934297854b0dbe1b5c2b5856904ee09f410f86b716aa2e042dd8625156e18e464c841b0e32118448e46398c0a1b7c36b86b70fa22e02312d0031ec618e431e85750c492ade2dd842b1ece38ec80d85750c722adc69547d18a5e152c38c829f224e1f4475484371ff11c662dd860511c2239438c8437258e38e47c5857500ae03dc6ce47199c7a3da48118f9100ae15d431c82c70e32470a96dc5691e5109261249000a5b34a7c14f92bc8e2b1c5411352d7813a03226e5c35f1b960c5238ac7151e514b5616e8a94a5a72bb409a52d18a5e1b7c967cc0d18930eec91a818701991c5613e856b049a0ddc2a590010e2a391402b8ceb20410926747842d2031089e1138c490c0a092412d82730a5a3be48ce8e1484931b7c36b82490d6e4b362b38f1b086e3c82965c03300ae37e4658807a9893089c79442f983ee069a113c6df0dae15ac2b486b705f21824113824904b609cc29684371c7246747b14249a56e2b92113c2f90c12089c2b5854b20023b9401e824907b23dbc3ca857504b6312217cd0210c0a1b7c36b85690d6e0be495b825b1ed24ae494f52b78b822cd217cc60515ca096c1398f690a5a467471e42498ad640041138ee5007a152c2b4903107b21e5c3fc87930212358c2ef822f256e09247d6861b064e044417c52c9829a472a963cf710ccf18f45bf42f9a1b20bec17c86410cce196c67086790da14b1630d811105f54ade298852f0dbe4ae495b83bb06be0ccc0918314a58739841598f28a57314bc29692b8844f013419f8226a58307dc07f52bf822241da62ec0570f261e6c3ca90a10e421e7c62e52bd9d120acc81052bb8dbe326414e83b6a573091c00b829ca56f1b7c95ac3b70772029414e42498a6214b41af82492567006418c529fa0420aa47c84a69840a29a2653c551194d04ce196813281e3143407851f183de47c2914c6df245120b62a2882c9913153c6444587807e161a695c54d1a5549262759248a43311cc90c419783d2065a440c1e9110133fe2a98cfea53315448b64d2f877e34ba8f4c0df23d146fe0bc91be8a33142428c521782a6485a3a8c33f0ea137360188dcc99ef098467b4c93807e324a8ecc1e923b1205e1e38816a0e31c0c838428f82560a3a94ac0e521c5426e288909aa52707140e881049eef15cc2ba8f76a5170a947c8472588e203540f891070e4a03e2943c2d305b222d293fc04b23014946928826304e23872080c1f702010d6e32d835aa4fb146c3d7845aa4f7060427052738dca1b7c3199146a42f08ec1b9520784de49428f2c1f701c6077a8e1c575046d46568ca8323065e3ef28cacef5064a3b1a8bec51301ca077a8b2c1ed02c12206276917290ff21fc4408548a2c7079c0f881ed12cd453e8a7915d888210ac80a514f9ffa10bc7fc511b8c260a0c2f9824aa2274a2430751018bee152214fc09d053d2f5e2888bd6a1fb07a40ca50cb83ce4772864c383070229fa862c6fb20b942e61e4870b0fc2101468050778c360be26fdc6fb03de481c92e4df1857203226f3c62b0ca5376e01d90b90425375e82e87c11011373e2b4834104ee08aa58dc46f163537260178dd6873709dc199835f0735351e6f38d469b4f09ec8ce4d898aa6099c3f791e3042535f62b98575196f32dc6a34d1b84ee444267fc26d042533ae07b83ea99c300f41ec87930212044417c8b771621161e28f852722c60f642c391c2996f144c8ab8ce89963428438d4ca58a7e14c42ed4ca18b1e330a63ec5a90572303604e829c93b312d464d47ef8aa6099c402463f956e16422c7c28f193512ee31f87ef0b1d0a3e257828e868b07fc2a689d8851f1b8436c83450d760a3c1a284bb096a35ac6ad869d1ac912ee1a28c810dd21b643068c0d0976356a606c5111b92303225dc4bb0c0a359262dc389181f05845b9d17d078512ee2748c12851f32c41a28cb7051e316c288851321ea10bc6524345851e0d1425d8c9a8c4b2adc2c744bb8c4a4a2463a43e389d2303a1a2c28f0dc21b646b68b73097631c494483450d720f8a25dc6e10db2108c2108c7d1afa0f8c25d86b896e732c42118ca48c4b1b8436c83450d7231a41f1c6e90db20aec30985d8851f32846b6828f07c62dcc255862496e70a3c1f184471961)) (q (ReplayFast.packedGroup 6 0x4dfc9c4c00d002e07dc0665383967e4d7411085f527064e1c30785650ac64dc29c3c2d305c22bca9c1cb3f26ba08849c1860f0ac615942fa9370a70b455c1ff5383a6ee07bc37a84f522e61f7c3c793818726441a8f6d1ed0d494dfe08380e322354df6406880126794d9e31e9366a6f70b4c52a5323816a4c8a99ec63d26794de617082d3144d4dde17082d315ed4dd657382d916914db6133824f1c492cfe9ae82210bea183c2b2856326e2088430785630aca4db42fa852d267e2cfc7be8ae6a6e71bc491e863d21614d961c9838b1471376e0898dda829f19dc0a74f7da6ca3df29b6d35d044217d430785650ac64db49b8c08b26df0ffc8ab8282a6db08842fa936d167e4d6c9b4cae305b22d1259fd36905b22cfa9b6ca2505b228da9b5c6f109ea07bc90a86c71a693df67a2824f1ef94d9e3789366a6d32b8c2368adea2b746748ad536789ea07bc6a14b3f967e11b45a2536584ce096c77f536384e609641328f008e4b02bc392535da6ba4d8c9b089b4a6c708849ae93630bea07bc9b382d326924d944e5536783de17d49a389b926cb0e4c8825363a6be25aa9b0c2d3138d4d7e169896ca3071c0c0f684f5230648f29aec2e3269e4d649a6847926b70e4c963535985b62d229abc18109fe138a9a9d1db0fbe1e3c9a953558a0246629a9c1f307854d4616d8b3ea69f0b6c51b534d85b62d129a5c9d308da27529a4c9c308da271a4c5c98d08da262a9a3c9af08da26d257dcafb0cd54d1623c84711739476e37d851c932b476c07c461f8c3e265417082d9134d265630f899505a6265a30fc2e905c6187a9a1c4e32683125c272533fa33a4bdc1ff4d43a3da350a8e4d1c9206d46560398282a1e307bc0f5899e9e1743c48b94e1fa32a3d2475d83271e1506ce0d98e1ea67b1a84363866aa65f2d4c31e8b7c8da31cd44088666829f1974368814e844318949978220923b177407c422787260e045f44221844e0884045891ca18f431c0b2533b89f2437a99cc5030d714cde1cb8350844f089c31253358cd24902999c39705014cc609584bc844f089c997d32f25dd089e113932f81160882996c2fd22614c9e993827304ce3862995c14b06b51c3603d871d0e194ca627386b8a64f3d141328e4ea64b13dc5b752f18e062dbe8c1907096831bec3bdc1ef0ef5238637f851c84431894910852f0a5a17ec07282210ac61594143828306ee2d0498483ff020e0fbc0fb824b072e0b9497992f105a62ed455588e1174d2d061bb80e5020e07dc5a08a4716f22a7c1ff83ef04962dbc1cb8b7f11c22d525a0c377262e0ffc1f7824b072e118496882dd152a2ce44708b40a64704c40cc5319946e0b74523530985ca0b4c52b422184421894910808b26320a94158852f2612040a990c05915ca1e6298fd0a502a94c7632d83850cdd4c66910862501164c64110820b050e022c5bc83770a5e14b436f86d70bf6437c07284e7020e1aec0fb8b8109f22a7a98dc3db0ca215b298cc2dd168a088491086250416022c143837720f646225b9c1ed02622dcc0b150b1a1621e22859d0b302c94c5e16e8b44a62b0e4c51b53138062373402c90cca6230594859866aa61f1fac8508d1ca61b14bc29685fa997b32f43a5530b85620a947cb5309981a3e5a981c6df0dae1aea910d2ef1c5b089c48e47238e4603e268ec5791a390d6617883589c1b079c8834d198f9a1e22326c1711792487a312d2f90c4906ce1058d191c1a0c8c7164199833206cc0cd41b5807608420b3c6df0dae19320b1c167036a058a0f2c1e509f2476498187d70faa03cc399873924414c1e0dc8194a60b1dd41ad530389f24764878819aa603060c84a52ff8dfa052c8dd425784e2095c78049cf8dfa46ea4b8d2ff139e25bc1be8970939f0e141c689cea5ff279c48d837b12f94bbe17292ee9feb3fd47f586051fd12c7658e846d16594bf697e8e3704b6388297ec27304b23d82587ca3107022c3a8ddc1ed23754bee04f80c8a1a309f486852f985ca0b841698af4a5ef01bc12352f59c1e096c70e47578aea37e43ab85909c3f346470f526d8dfa07b493652f385a62eba978c2d317114bb60f792eca5df0b8c16989c8a5db196c0a586fb0a3a1f5c975c7330eea20341ad8161064e19aa974c71b00f54b9e378863d0cd54b961fd8464a5c7196c0a590e8a5c3018c0308374a5bf1bec0f7851ca5bb11b496352db8cee1f923acc759046d4b6696d860725b14b6e7a786091e8d4b663028f44a5a30b7451b526d96ee49b41e152cf870628ea70bc02f1c2d4b3606c87fc9b6b0f0c6da878aa58f07b488252bd826245c68b8851ca577058495cc1b903214ade2ba8590a31307d4882516582360c52895c1d701fd437e8a990df20e14416381918920e12b96895807a95b345cc33f910491c304c493347d19bf62d3a31cc14b22c9089e16e82ed134d088611387d104420aa4159852f1d1a30347ca4221844e1f441108f270dae1b7c2b486b70c722e045bf85691f9a23841c88b55043e2b9231cc5bd0c71088611085691e4d199e32d866e8c730b745a542219e4e1b7c36b86b70c72088433382a91f2a0acc56c8e8c8ccf1b7c36b86b70ccd34868a2851c8ccf40bc31c821f1a422e043338b549a4315ac31c827d04ee09341768e431eda015c2a583eb1ffd2b6629792d1053d18e62b5852f0c72) (q (ReplayFast.packedGroup 6 0x1ce499190cb123611845cc46c3a60e088436f86d71e1623d447f89010d862aa247acf0b04420e4c2fa86df21be4b7427488f3154e23d45cd8a37228d1b0e36191469e1705ac11081e30dfa0e4c1e1878d0e7a08cc47f8901228e17c42fa86df016a3c2c99190cb170e11845ca4f0b89ce13c45d4848f22b23c2a119c39304654ca60e3935ca60f17c4110936aa42705ac90992eb85c64d7a40cc8190d49484e0b582e3242605ac8e992ef0bea270c1c992dd26c14ac61c992dca4270b4c0b551d385a60b8c4e551218c8a18ca847c63d0df64dc2415c4ed02e220aa785c41b09b9065e27c8f0b032d37ce172816a96eb08849d64ab79f060aa47e74a4385523c0a520d08f224128ee1828ab6946f13fc9d349838296196c97548e9a3b619646f948df89ce12f2437c1e707851f3635a85da8f8707cc239851c8e8714e429f85fa866304c419846758a1e46fc33f93b48663078c19883c289834f344c144618be21b7c18293d686631e2c3c687330e7a4c1a0b5c46104421b7c36b816b148e28dc436886f149229142f891470662285c361936a866317d451f81f50df621b443791470dbe0cc45218a4a866307d437d886d10de451c37284f9267645cc1bb936507061f5c3248a3b0f8a0c049ca9273028e290424084c082d71184110816b16fe0cc49ba44cd8712246a198c331154217d45b48b7b0e0607bc5a486df27b2474c28e87d30f56479c8f4840127410cc65a485f516d2037c5bd870303de239c47491470dbe0cc45c184f708da45cc3e987ab23ce47a420093a316e90cc65bd870303de142447388e9228e1b9427c917326761f7c1bb8b5f0712246c9ca83010c92051c9398745091e05c45ba416b88c2088436f86d702d60cc45bc8b4511b6237c9b49147099a1b0c54e44d3880605e433f90db2426134a266c5f516ca037c46d88df228e07b41c986fd0dbe1b5c33a8b530c8e1f0c5ae814b0d7217d45b2850f11be236c27384fd16e205c420187430e821f343ba84cd06b6484e24082f124e51f0e46d88df228e191c2fa8b650dca0e5c180939524e6073c5b68481091e44c492e8b7116c21f0c27887cd237d19d62fa8b6503da04c41e1878d0e7a1ec433a816902e22dc487bc4fd21c919d60ca8191087a10c48f3433182d61b7c36b83310cea237632793388ceb05ac198936511ba17cc2fa85f1044219d428188e58dbe1b5c35c48dd84421b7c36b93ad0edf140c35d433182d62394198876f16be193c36f86d72652437a46cc30524251dc627b91728edf088436f86d70dca1dbc3278771060218cc35c84a306960d3c1cb88d5a1ee033c02281028ee317cc2fa85f10726235423691888edf08849d74331a6ca05ac2308221066217cc2fa85f10dbe1b5c86f84e70d7219d632292dd11a90cc654f823389ee437a0b5c4610442177c9ee8b7911b6237c9b48b7d0be217d437e839303da451c5b2850f02d608cc9e58b6107861e1c937865916d908ce5be8b53247a1e2c406932f07261bf482e8b6c82d7143c30b81ed07261bf45be8b4511b2237436f85df153a0f0c3c5878d0f0e1dd4406876506620c6c3b88b5d0296196c936835b256249bc3f2823302d619d43b7863b0cd51dc606f86df0bbe1b941cb8301272a0dbc0a381cf045e4ac4168816f05120ef45b043318dfa0e4c0f68b7d153a0f0c3c6873d0f161dc45a9932f02620cc417893df256a2d829efc4fb22994f761c9846104424f645c093db89ea437a9ecc5f126d54f2e0bf93caa7af4f2c1db93d5830e0a72521c4f708da146c3e987ab23d2479c5218401274713f49d153c58dea04c49e25305a60a1d029e9c1d7020d4dae2ed860ea6bb075c08253518c7a4daa472c461269a4d649e788e526b932e61c9923d0c7a32e2472d359279e4d3423088e50bea4d449e8c47326b54f3e9a7896aa6bb26dc2fa935d26b51b0e28186c2a79b0b6c54a4a638df6298a9e5c5f10dbe0ee41dd8209060a0a740119146a76f1bc49db52d184960a12230c46125a14f260958192a76f07a49db53c78a8217ea8b7d16f22e5118623093c7262d1b460f7814b0df24bb409886090da205829e3c47726b54f1627c93b8a787011c0a245d58b4617529e0c17f277f0bf41dc53af8c9e4eba9dec08b05094eee102820906dd4ebe36f86d7275d4ee60f191730fae1f543998739260f4c1c0b053b789f218f49b8d37122e54ed63e687f6a767022c14353b1806243346e64b3985ba2ce29d7c6b7275b168c2eb51018bf244029d5c30507714ea61c48c0ea74f123c93d4c0f83da303a9d2c3410d6d4af60a581ef06f64af2607c131181d4e8e24784dca7434d545ba539f8dbe1b5c35b4b5f87262d7a9cec20907aa18c42a44a638ef6298c81b539b90da21bc2a4539991ce23a42a448d591a623542a4539791b6237c2a4539586020dc2361c6450d7119c618583b88cdb19c4361866ca72719643375251a40e49429acd35913714d369a689b4a7071bd49c1538f81d6077a992c1f526494e0e27a8514a6e31f5c3ea880d100219ac3639124a6bb11e49a34b3f81420a72110cb3f26ba08842fa860f0aca158c2e5937116972d2c16982e115f12d2e5a582d915d11eb68df87ad23d12cfe59f82210bea4e0c9bd938f27230b4c2368a50a71f088459f938326f2183c2b2937b26ba022c143938d86ee46229c5c1032236) (ReplayFast.packedGroup 6 0xbb45d353d9a7b22822a0cc2dd13f9505e16d8a5497630b6c5d8541585b62962a07c2db175d41d6a07907505b62ed2a07d075141d500e5418a5905be25f29f8d3f105da0b744b653f990de263a9f8c97b05b6295a9ecc2dd138d4f5e64a92ad018e055494b53cd80260084063482d840a1b940238145003e009c00c9147105a2e6a956c00d25594e465058a1309f226420a7c08b029d4dfe0d684af034d4dd609b81a698533ddc2a98c28a6e317343074877870621da9aec38112554cce10b93328eb701743ad51ed89f247b299cc2fd19154cbe2b085d2a64b191c1808348a647085c1625301830e4c02968c27b073a42741ba4aa395461e1a8dec27d04f20dca890c37104f60dd288dc0a527d141b65c587869ca3181c83643e387c644826cbc6fd07852fbe1e89338829f39442d185b7010a0a8c36f8d970bea173c2e6810322f6030463e82bb21de0eec141822f040a0a1c1bb8103015a45ec2fa80ed049a1b7c36b85df22ae0ffc1e784b109561264271927321020d7c88d937f00a607849688bef237a287437e926d029e13c45f04bef982a2fbc56891210dee2f12968c6df09c62b348ded0271e4a4ec47205121a43630521f1d21b07c5365e72885a3010a040c15d93750bf646d40f0917b0dbe39440818085057602e406080ad274646f42d18d97264a0f441f7845d050e0a0c1bb8205210200a496885d322424402968c5610ba24f649ae932f0c124c8c23b92d1281a18f4817532388ee4c8a997d32f025204ac9b8939125a2503431e9022a7234e449d3cf211f4e0c94811539191c21f5c39993cd02c206e49eb532f893a4cba9aed3f927e14cbe70f910525a14c9699c828705060ffc1ce82052102158c258823b26ba4402842c49b09c1365e7288103010a365c1f793e09b2f03942d18465255e365c2e9856307fd365e36f86d709fa365a728c60f010a1b7c7288103237a4e8c8bd80b9265e0a1c511828527a6086c15a83bb1f923f3c84293252805421637280e5210a485c41683712202009c18b50858bee42145cd910107de0ffc23284ab21ca439a997c377010a040c05c80c10c1e45ec9d193fd1ca21b7c372839d281e505410d827727220eec9d390bb264a4cbc27293f98dfa4fe456490dea82b040c8bd80b9073a504ea0782bea8230ffc2bd83f4a7fb41ec8108605203d4e9e2fc85f701ca4ff40389339274d503e15a93ff06be0a0aa06c2dd176550168508cf6a7b312442725371a646246c9ec937102624ee627b93b89cab1b7c36b93070d6d39463078085042e4f84141801700de45ec1ff86d70dd61ba436f9133010a501415f4e4f9c9e18243028e509c9f393c3038e54a80b0f6ca02540ba7d20afaa04c62b06294ce61e99339280f03942325405840a16b49f493ff0bf60bf418290852201500e2128fc6a65f2fe49974abf88de2afa6dac6fd1b6950060b78196a2431b7c372849322414ffe36f83b927d14ff62bd83d10bee0fbc9d353e38ae634aa9e9d3d327c54fee02c90cf8062433a9fcd2d1278e2ffc9d08ace844f089c9ec838314cd4fde01890cd04194fd60358b9aa7e70e349db4ac989ee13a45644bdf8cb2196c5ef53f1a6464dc499d8c1697c749b45f153ef82221c229f6d217249d4fae7e38fcf08563f0a9f4c5ad05414f9e00f8316a7731bfc9dc512b838e44aa9f2c0e302a601c29f1c91b07124f669ec8a828037006c00b800d0476427403853e1842e0a0c143839717354f7e7e88ec9064e3e7a9eec86b05094f6616e8a58a7af462499192d1278e4da437e813126bd4f4e1c9838b279b298416e8a4ca7973bb4779842b1dd14f1e53e82dd14a94ed632388c0a75f485c4165079a0f2246c1c98874a74f08242a4830d23614e8e0e393d2a74305346075391873a09dc1ba538b840e080c160537b8576040a904c86f033748240cd53758afa0a0a5eec65917b94dc655682dd15a94da69b48acea6d71bdc60a536985ba2aa29b0cf59058e3e0a0a7cac3158e2aec569850d029d4d7e0f3886f24120642979cbfd180613bc979535d8dbe1b942a28633092600a299cc53b278d2e6e37586df0dd21b5c5cd532fa3123042992c5ab08354c8e60882dd17614b465e882dd170d237646e92d0a21f18ac8875307895a1aea979cbfd17e62f745f586fd0cb619d294bc6eb0dd2489e04d809903bd267623c846d1339484e05281de973744cc12548dd8afa0a12230c19d019902160b58461261211840b59379010a484c11085f10c1e176c36f86d711ba2e6a88dc287072e446a042c16b08c24a5c2f885f5242608849bd939125e607dc042922711e94bce0b585f527221bec1698a4d14320e2c992517b838a45ea945c1cf06e13c2e91f824a9be7124c094446182d60b4c2304b9b8dae022c0818b9b043a033400b864f0be617d436f86d707ea0ffc5d5c4ab0d712e6e1438397271523d69458f208d873b742118ee0810b427c11680850205134e256849724e511866f9822108c2134c55593ad0d861dbe36f86d70edd1b0e2308df3176a05ac5db81ed27021e343ed92f30de213d48b944d39be611845da816b04664bca230c16b04424c1c3618bb108c22ab40f685f5174211b4381851d0fa61f2c3be8909120e451c36b91890712246c9e58647173245442698baa88c317d45d0846d0e0607b44848907228e13dc05a851b0faa))))) (q (q (q (ReplayFast.packedGroup 6 0x26344ea91631b2e1e2c3c687330e7a4aea8edc28706ca0a0a8e4c14f01f2282a2eec217057e02742ee93e897eb053c5fa80f9015a472246ec39d11b947264bc898d13aa28348b1819ba47a04c427d819a97eb021407c814f141625e450691630726365c3c6873d131a02b42ee89ed09f6432a411c47117e9199e0a588230cce08bc40891fd0505177695686df27c20104063809d0bb937ce31e86f103e20e2c8838b9120b92ede1ce92b893f30e3437e92388d7f085c1cb9333047a152418086be93eb202497347d985b62eda3d7c14f01f24f622eec09b077514762d185d286b311b44fc40f9810a27d42fa835908f237cc0f987af0df602b428e87d90bba03e40398287042e20b6a1b8f9e81f307cc07c882d01aa034c1c98a50a20b1bac36f86e90302138c0d181de9f3f07cc8824df38f5e0d641bb81f30df64d4a48ec7df0f1e50c2416c1f301f2247406a80d314a10d664fa85f50f5e053c04286e506b2288c307937105720aec2e7828705024ae4020882d01764ebc8a388412562214a416c1f50be617c405686df03f2031c94b802301360da42a483bb0d7e25bc416940110ab3b247cf83231e1d1afe32483488d3307d428e4359829e27d42fa938d010a17c430785cf057616dc9b885f30f5e1b948e480c301760d646f980830d32210441f91da8d3309ec039839d06ee273c0a3814d06ea082442a91da86b307d41bb8d970f1620343ba878721be1bec28485df072e480c32d83590fca19ac039869925fe25fa1acc0c305761bac37493e1050600740378067045e1afc1ff84b106b20d3a901c46d13bd47260fa83770df602b40fc91c91b2e437c3c5878d0f12490c399880d0e7a20049a5933d2576264a8e4d2ad072e47249f051db873a4b44014830d0a9137ce1ce8085017627d42fa85f30be2053c141908106ca08ec07591db0b9a37cc1e883cf07fd37ce10280bb01861bac37480290d7e15240bd8df2a3b702ec8ed817f2815476e05d9412a39301049eb4c0f8dbe1b5c15d86b6923b1bec28e92410fb206fc48e49f58f5e053c04293f103de27d460791c9251a0e3423c9104a393288c9f881ef10961bac37486e5042e0a1c14092b900e601049f680bb0136026423c81f923b6077c3eb814706d21ccc0af812b068d303e4fa8a23029e212c9f887af010a1b9460780c30176471ca1191c924064ebc84e8373047a1dbc9afc5a3258f17442a45203810a053c3d7884b018602ec8e3942323924ae415d876ea38f288c372821727da4ae2607c9f5029e4fc40f787af0df602b404281f9238e508c4b78c0ea38f1b9490192171446212c9f08c9500e601040149297028e1bec1c991c72481480e0f786fb015a0e4c95c821724054ae6143828100c62e6a4fac14f27e207bc4fa847906ee44124fac14f27e21ebc4fa86df06ee0e5ca1191c903de1bec36b8d9721be1e2c273880d0d7218d482e89c4a3931bec4e69439197127d604291c906ee053c9f881ef0f5e212c37d85090dbe1b5c2ef839d13ca085c32d877b283e217416e921b08da27d42fb85f925720ae42e892350a9227bc32386b922a22b662738ad914054ae636f81672841486e9ed89cca3930ddc3d7814f27e21bec05691c924360e5c946923985da0b6ca0c8aaaa4374724042814f0f5e4fc41ce8217171e11e43bd4b8f85da2e3a8e4c14f015a1ebc1bb93f103de1bec8e483972407508c607d41b05ba4fe44c7878d0262303c39e92b8a39302140a787af06ee4fc437d839d13ca085c0a5877b238f07bc956941f27c20b74039898f248e13dc8b7477b8df647243bd50eda476462272aca13272207d438191070f1a1f6c91d851a96df50bc43147af829e471c5b7891b029e02143d7907508f2460c5dc85cf1ca92ab616d8aac8f5f07bc5b7891b029e021436f86d71396480c83a85f50e0627dc91d91831426173c87686bb140a139c8f487af0a35480e0a7899116de246c09880ad029e25bc381935e96df053c5b791c7a82a25f25b7c14f010a41d42fa85f3042e02b437281ef16de50b4a179203276a2ee437a91c7050e0a04039804100c6092c9f692390176486c39151c796de053c83a85f506ee48e496347238e46146a5dcc2db17712dbe0f7814f010a41d42fa85f3042e02b4372886310c24ed45098b6f050e0a040208063049650d49f689f1247602ec27a91c713212dbe042886310c24ed450985f50e0607bc1bb923b09ea2dbaa21c78f07854ed636f93b50b9e059c8a35441858e3d72a00c6fb130e2744a0089daa87f0e349f848e98df623a2a1ecc95278550ee16e8984a87319644e2543787260b6c1c58a4c92df25bc1c4838b12f925be48d839312dd50d636f86e525170bf494583b8a867196c1c18db4a3fb1cd48fe542585b64d149ad49e5a84a279285bd433072642daa19c97d0702279a93ec6f524f950c60f88d96a85f0b6c484542d85b6241aa15c85910b6451aa14d39121be282aa13c2db10e54af637f815d2579217616e885c971f0b6c5c7542585ba26faa11d42313794a36176928ca8470b744eb52bb83c604c495d54219af20afaa0fc477139127364e682dd142135e61038d7914761522a0ec8d91409506e4e48985137a1c04a0cc13126bf303c0dc935e8da327244c289bf0da226f2a07cba7138b50644e253d9a81e4f625d3c2db174d503e176940e974f) (ReplayFast.packedGroup 6 0xb6c5d946d1842e1bec0fa84790da2490c48e851a8da31dec36882db26762a92368c2db17251afe16480ef0bea053c2ef86e50da21afc4bc89c7141a26344f689f322c60e4c3b7816f0cf2143c06f9107072e41b235fc6d1059203bc2fa814f0dca1bec0fa884b12ce25b44b9897f12ea037c33c816f09f2142435f933a9097212c1c9935b2676262a430cdab0581212e1ac935a8da30b24042821701de17d42f985f1003a053c36f82c5057a173410387af216e212c4f186d112f1212e425884112ea490c2a4846d203a2364282484b90964cec4c5877b1311212e1ac877b13d11ebe1cb9434859303bc0a791c905922ab45dc87af109611e48ec484b85b646bc5cc47af829e47245568bb909f250b45b78085042e17cc2f8801d0dbe0b142e684790a9202bc46c85051d490b260a791c903ea2dbc042821701de17d42f985f1003a1b7c37289cb142627dc06f82c913e2284c33c899102de1c0c9c881f50a1250a435fd17306ee42dc5c587d28593218416285b70b9a48ec2a49249283903be00e80ef05921b7c36b85030d7212d40d74667829a42cc82e42c9829e4fc4164907527b20bb43ec8667251a4f4c9a84667829e021400e82c927b20bb43338217057a36ac99185a30542028400b851d010a4c3497293e08ccf02140778217029e4fc483a82c903d61b7c0bf93c1077203e411382f102961dec99580f724390b260a793d901de199c0a782c912de4fc400e81ef0dae41d437e86df0a0606bc35c812b0c6a30944e242c9829e021407793f1109641d400e821726460af410386670ba21afc07c93d903de142437e884b0dbe1b5c2ef865b05921ebc3238a3b22a21ae456c89ee8f5f440468a877a8ccf053c9f890750cce4f623b3c141035d199e1c9921a859311dc3bd40ef8f5e053c9f890750592021400e8667109603bc3b3928d071a1bf416d8aab16e603cc4fc47af85da0b22077c14f27e20b2483a866701de4a3417687d90de20e3416d8aab27422e9a077c14f20ea007404282ed01de1f621a6c6f1218103be1cb943503d6212c372839305b62aac5cb91070f0e1df4930834d05e204ac1b8940f028e143407742c9829e212c333801d010a0b243b387af131e053c83a93f10dfa25bca1193a113891ebe0a7866727e20b24042801d10961d9c4b7943b284604c49dc93d88ecf1b9410b8397058a4eec35fc5a30ba21afa164c14f27e241d433389cd0592508c3d7898f27e64f62164c14f03da41d437e8397286a1d9c4c789c913de0e4c883922f05911d9e0a7907528760e4c0a78085072e50d410b9075003a1b943b342c982de19e42ef86e524c2475c17882c906e2503c0a3850d0cb243a21a6c6e5072e4eec10b926123ae0bc4144836f069a0b0411e86510c92168c2a44767938219e40f686fd220e1d9c3c587870f120a24399877d10020b0493085b705e21a841b88635028e48041a648198efa47fa3d7c5bd05ba4dcc27d89848eef20648eb476785ba441c4e08aa313091b460a58385139e49b4039822f0ecd199e0428667042e29740a793d9029e4fc43bb86d1010a199c10b814f01f24a3423c92ec8eef053c83a46d1829e4f640a780850cce085c4b887770df64fc40fa80f928461b444c1878b05ba4fe23bbc0850cce085c0a7891b2806283c50589e7257a2642333d2b906ee053c83a93d927e207d407c86fb0ef6199c304847927b208cc4c746758c8e0d3a07ccb8f13c9008e16d8a5a803b03e40a7801d282e25e200ec0850f5e00742e78674803b053c07c8085004601dc00e80bb01861ddc8e48df301f20214011814f23921bf406180bb00ee00743bb87af141a27544b7923d0f161e24307880d100216dc99e485991ba21626f9cb8705b62ecc6f98ba49af3271c4f98a0d13aa48f43c687b123d24d5c5004777872e471a00ec14f01f20214011807723921ebc2fa80bb01861b7c2ef801d0cea0ae415d85cf0b9a48d45db92b906ee1dbc04188dd005204dc3bb48dd85b623fa3bbd14700521924183834e8edf1bf44f98a0d13c627b40f6850f0cb649bc3c38d968ceb183c3d7407790b60b6c480401d829e03e4042802323921ebc2f885f521de06342fe824d0dbe177c3b3822f17364fd40339105003a0ae415d85cf246a2edc14386fd06360ddc33a81eb0eee196c0a58b770ef21dcc3e38735101205940b0866f0cd64bcc03b854f098649743cc90bd0e5e1fca33ac6fd13e628344f18a010cea27b200ec0230ede00723b3c283050a085c1ce401d829e1ebc2fa8085004603e48e485f121de17cc36f85df0ece1ddc1c28d79073a2edc46e8a23050a086c15a801d0032019c11793f5246a0c448828b770ef21dcc3e388090dfa480c9794b8785b62e1a901d25d20ba120431a92729af31b7c10b93e1057e007498d8d78a3fb03540698b9c8eef0b6c5c64767938e27cc4f190b701be1d9c1ce8285045e49b23b3c21705060afc117828916ee0b443b38776a3932ec45054bf58082031a2eec09d057d008e3d78085177e008a0cdc1312411008e07c85dd004602b40f882db170e2954554819b1765008e0a785dd0f5e03e40428bf500460b6c1c98a5480474f3495693e10082031c01193b500e617d439246758cb613bc33a472585b62aa45d9872517392fd62ee80f9176117760a7808517ea1ebc2e785dd12de03e405691c912f2)) (q (ReplayFast.packedGroup 6 0x29944b847af84be1eba528c443086a39ea507c045019d097e0a7825d155a2d7c36f86e5010a173c4608a0f057e0b14528809d039e097a5b7cb6f084e10e481c4b6f9d3610847514b5f80c6270258ec4291d3d2c6e21c8e6095e3399c2108e6495b300fc9554aad8c9e0ddc0a789718dbe1b5c35c84e712e2437c53d40cf8aca033a553cb1d08ee2c6a552c2d9173d2a8e1c88a7e94a329441d0457d8afa091253dc2d905d62eba532c6e5101e20549ca83730afa44ba513ca3105ba289a529c55300b2084a528c33706e928ee512839315cd283e36f86d7274927e62378bf693df4564685425d84ba040a4f4c05d21d5279e1038203057d09760428bbf04b92796163898884bb193c12e49d3a6c64db497a425d84ba4e7a3d7c6df0dae1eba135c57d0bf5085610a855f007e4702129c253074109a62ad8f5084bb097432786df0dae2eaa12ec14f13a6193c12e8b7484bf0d0419b93ff057d09765f786df0dae1ae460786b7017202fc0a784af06a20d3c1d0820905fe427418091b124c64d7c2bd807084ab0d44129c35f069d094612982511c3a383c12f8e1284a3095413582511c49095612a8e3684a7094c13a825d04d23c024e9c57d267d094e1298ef704c23c5a129c26d04a63d824e5c5570aa23d3a4e2c5530ab2157c82249c18afa091a4c6cf4708563cea12ac2551c41262e30c90d893130984965475380221d4a4bbc6190c8125d61698af092e707a48e24971a1be25b659682dd15e5259e04d80cc923b0dd41d041678dbe1b5c35b81670c8e451a46ec5f721ce501a109c031219a084a46cc03d21b121de01d8e0a90df080c10e802890b32d7c9678a489037004c01080cc8da34324368839314c9116e40d845a909705c427690fc905b085c10f85d690370e4c43b47d98c9e1ebe35c84af06a11dee1cb93bb14f51dbe8a493d522611da63b4843508463fe23b4d01508423ff23b2c1f503da079c50f402389de008a3adc08b04fd1c963c790708da343245f246bf8af21d6a2f8c47717f1116e9ae8886880b1afc43743a98ac2379a1acc42d1fc10b4622d910685931bec69090c483f727544ed933b130d07ae37586e90b5a0a8488d80a103bd07961ad81b90751066e17687d8824b50ec4c740efa232049440d8447088640e2011c6f7237e4634352401d810a066c07785f50be617c436885cf0b9a07ec00e8023080a0354a0a86f1284e1b7c2ef82db03e221c452a93450a9213d428d87d30f5611642018a3714a500760fd81eb010a03bc36885cd0b9e16dc0cd85f50be617c400e814f0dbe177c16d934503ca472403b88590ef61bf41c9854905922e1c168884a8593085c51d82bd172a42ac8098e891b2e10c43c488010d4907960fd808501de1b442fa82db268a173c39281fb010a03bc36885f505b64d140f585cd0b9e16dc0cd85f30be200740a786df05de50945b781e50a9213d451d919b173107ee04280ef0da217342e7819b0bea17cc2f8814f0dbe07ec4bf8979108225b44be8975107e13d437881f508da152428d87d30f5647a451b897683f7021407786d10b9a173c2db819b0bea053c36f81fb12de1da41648a0d13aa50ac9b984ef146e2802164c2c9029e03bc2fa808503f61b442e7896f0ed21bf40f685b706b21ebc883863d19721e243638da885a3021407785cd033617cc2f8801d0dbe05fc91a83b905de0adc2a4830b176d0b260a780ef0bea02140cd81fb0da2173c41641fb810a03bc36885cd0b9e066c2fa801d029e1b7c2ef8217057a42ac0fd923b07260b24a158a3b0ede0e5c7e384271ce90b261c993db06b107ee042801d042e07b407786d10b9e053c12682c926b607b42fa8a0d03f627ca164c085063617d42ef91c903ca0b244e586f501be13d493e851b07be1f4c3b282d0909718f48fe82db247a2e545ce878d0f1219e43d88801224a1a8421784588e4b1c941c98f9e8e4b053c392482d92de1ebc36f85df231228344e389f31af248f406f84011c021e323d7c9d525ba274a3b4d0ed23911c968e4847903ca460c48d46d18c1e03ba0cdc08503362efc07746bf89f642c222dcb9125cd101616d8a50869b2ef473d80f31c650bbe1038203057907ee2fa85fd0546177c16282bd0b9a081c80f8e891e4242ac2a981fb1c0a404c3a5874f07961da41778405085a037c1c991071ff61e341e787b1228e116c30b92a485a317f415185df057a0a2480f8f2105a208bc61442c993ee0b6c5d041e59772284a0cdc14f01de17d4164834d033637cc5d8419b829e03bc2fa82c9069a066c23c882c833707d448d9415155a2ee427c86f502620e240cd80f503c90d364b7834d141625e437e89d5131a4e844fd434d92de07d41a6896712fe25d4883878d0fb611b48ec434d8e060f0c3c687db1caa4d6c1ac834d13150b2635f8725282e1afc392877b01de17d41648085029e007436886e503d647f41c982db15522e545ce816f0cf2143c883878d0f0e070c0a58b8d072e2e2a392c085029e007407782c90d7e1b442fa86fb03ea1c9401182db1432293c52884f9235e11cc28d4725859203bc35f85f50e491c8e05787228e4b0e4c16d872526764f445534725a7a22e8a368c2170bea17cc2f886df0f5e0b1415e85b70b9a081c95c83770da21bf403b854911b2505c3bd81eb05b61c945548ba901e6193627d864c8ef7) (ReplayFast.packedGroup 6 0x11741f284a50d111176284850d036e182c3658bff0b7a1b1434a89491296142c5fe80010a0e104422e932f0b0e306c2b38bb70a911b2e284850d17fe11ec4fd80e50b7a1a542858bfd0002501c23484110dbe4cbc2c38def094a13ec93d8ac28d8b142428685f908f627ec1f683e68c1706dc284850d1292252c2858bfd000217d430586c5158628dc0c086cb161205040d585f503921222584c5f50c1628dc34a86528d9713542a4841109c51b160db81bd89f635620dbd0d30a1a14242858bfd09fe2b0c27e8c030002139c31a86cb0d8a2ffc2de847b0d3e27ec40f873d036e0bac59041b7837a06dc04590ae95b3062c34883b88c1715843054a75838e069a2c3cad90b0d1eee4cf847b1659161e2c38d7a8d13119c3448a750bea14743dd4ad9886a10ec6c3456d87a615842b64a75800215842b386890f7736f42108d868d13109421b8d70830b0614014450fa39e0f0a251c46308ca1b7c58443e589ba137c36f8bcc8383062c8db400180020f942518d690a1e142c286850912962ff45f9894903821b7c880848f0f7613940e88464838314342848c0114ea143c5f9800107ca119c0e481c089ab1a243468548898f17d4233400189b2142c284850d17fa10444a4800107a60f942518a75180207040e281c921ca44042a4848987da11a20e0c50d0a120e4c0e0807301ee46844fd43e781ca11a2000c3e51ad2306426a87bb0a1e14346d08ddd098e0ff46c0855b1b6e122400083e6898f37743dd8da10a1e1434626805909120f9e26383e68f770fdc1fd8c4d1b02377401987b58ab636da367c0a70839070636781b703821b1485a43e587ca180c2db850d0a12183c5ff447f8096027c06343e588fe0f943da474f8b4a169c26e456d8b4e15221f2cd690ada0fdc25584991b3637641f284c7091115b66b4850b0a1a142427383f707fa12cc24c8bfd087a49945f5856d09121eec3b183e51a8915b62868509174a1d3c6cc8c7719560f9463e87a519f61d54145856d16da0aec66b47b588fe1ed43dd876307ca2b623dacd69091212646ef447f9a7e11fc6b4854f0f6a36dc24480330f7631443b183e507f636923dac4351bbe125c6f7447f9ad2309c2108d49087210d460f82bb013e11fc6ac85a718b111fe2a7850f0a1236dc244802b007e00f43dd8cdb191a1ed40d2860908fe031a60fc54f18f6125c63b8db7091200cc3dd8c1f0ec60f92613c4a3087210846338d490b4e175c2ed8ba721dd307e63583fb183d3066285850d0a122ff223fc0ed08fd2dce29b85d68f670cb4644474f89323112251c4a30ad6357c3a78b728b1b149c2c6474f8c06143c28483fd0e9e309c07b87b308fd1d3e30182b11866143c28480f70e9e37325b9c5631ac52b661fb8da48f671ecc38583e507ee3322251c4a31a7d152e15180ca894735a463f84a30a9610d42c3c4371bdd152e2a58565086a336c01f8db71bb21274657832f0b0d15b61978b7289b3143c286850917e5128e21c84a318fe35a429a85330a5e152c283856d15b236dc244802b006600f43dd876307ca10dc2108c190aca32d46d28c1b18a236f40d28cdf09b1306629a85330a5e141c60c8c27191a33246668065034a136604f90ef0052045c26c4ad989462b642b2849719ad2b66273852f086e10846f9456d98be159421b8c84894731fc6b4852f0a96082c01f856d1b6e10e42108ad9065e128c62ccd492552354a56ccc590546152c56c4c598842152c01f8db70a5e31642ec8c6f1bd2032c0d28ca3065e00fc2c3c5871b1137a62a5803f1b6e125c63b4c6f8bfa152c01f850f0a1203b46374c59884200fc2a5850f0a123164076860918df11fc3da879507b1316662c8c6f0a06032a62cc52f18ce4aa4873909b0195128e63b84a318b1328e65192a9195531fe63f8d6899bf143c286805300ca0f9c6d24c7f8a9610e421a842119be31fc6dbc3d922ee122263fc52f18fe37a46db92a91bb937ce6f78c851b7a4aa46ef4cdf807e337c2b284371be9136602090e708be027c26c81df01fa031a244c6190a1614342444da9813e00a26c2c099013e119a1f2c50f0a1a0f926bcc11d00511ede3aa8dcc8e9f11fc3db874e9a6b006411d83109a430adc9154d1580a215ac84f4d0991c2483c2614cffa30e14b48ce4ce583ea4bc2086c10f021a04449824c298b8e46ca607c5a90bb52fde0548d0897df08843094be5802233925decbbd065e0c947624bbd9d720c9c7844bb98c5a0c4a5dbc6290c4e1bb23e1c78b0f1a1f143ed92690f861e6485387fa9763085c1a84bab8b924b1a5d4c217050d2e9e2fa8af58e0a184a4cbc99715ea0b6c4d04ba38afe1bb25d0d28d2845265e17682dd132d2e7612782631ec104f60e481d101820be49ba813d24c52e662d78416972f140c35e4b958dbe1b4c3064b9389ce14620ddc1bb08b12a1e54382dd15212e460548dab249a00a253dcc07182613cc567496d94f625b25c7c293226909ae2d6826a9397157c4e54b8d8676443a5c5c3391b092e1e32f939496eb0e149954b73806233fa51bc689146d2dbe3429354955b160c97b4a658ae642e24b8c6f11a691ebe35a835084bf3aa45b78437087e1094749425d84ba097c21b843f1ced097e73d84451fad09767f58fdd08723a020a7c64f0dbe1b5c35b864f010a1ebc0a7913b0b9e097412f80872652))) (q (q (ReplayFast.packedGroup 6 0xbc2a78d8281bf0f4c1ea80df02e205bc4ab81c11275037e44581ef12ca1bec06b84e722e61f4c06dc88b1d5e07bc284890d0e2e034c06f886481af222c75789650df607bc41e84ed0a120f141e783d5097a04ac0a088b30ee21f5c3ea87330f8a1ce475486a3032625140b0815f072a00b448689511056497406b80d301b612143864eaf829a25424a2cea907a20f4c1ea8957235213740e886730dbe11ac4a889451d622432754c16902e246a44ab46a389ee22ca276c4ed12ca222c31a86a28ee31bec0f787708d471bec0f783930d4639ee86289508d47510c40944ed8d4612b431a83d307aa3abc26e84ed03ea454c3ea87df10021e3c75491071cf60e4c4414eaf8c6a19cc75791a909da3a72762c3930cd53ace32c88a49d5f1b7c33986f50a120f441e9816903a211ac75784f910d222c444b88a5114607bc758c14d0cb23362757c6730c6a3a7266cc5ed19b11a8e31a84ad09ea454c6f786f50faa1f7c400878f0d4607bc9c08ea99cf62552351cdef110619dc3514ea3a84e210274fc3931b2d309661289469d3b122490a81ef10d121964328e5f12893a6e231887c9d33240416e895a9d03039423545e78bce240273fc40321a906560f38171032939ee33b86f70d4539e60ea86ec9cdf05fc1da499592be13bc4a9491188f207cc4ca48ef922223ba735c6f51055244606980df109e397c48844a5806e12920cbc6f5032d317e17e836f06da1b7462f4e6588da24423d6c4e90f59397e1e883d3280d344e27e8d129cbb0f441e98df289db382c27688b2995732ac6514e55831a1412712c14d129538861c692669c3b418c81d842b20a913b64af84ed12ad383e7a68f0d06423c52689c3d307aa344a705ce0b09e613e44a94e0b915213ac4534e05815e4772700c141097937d60e781c7035537ce2fa84629bdf06048d44de982f604dc0d54aa197064cec5504dbb8d661ab43764d79933e0b6c5794d4385fa0e8a5cec445085a36ea12bcb9d04ae350a5decd811af610b4127cbbd049e35e25dece6f04ce397226dc4db09792db65de8b6c9bbf2c1c16e8aea9bbb168c2d286ec9bb3052c1c29246916f4cec4c04845908a0b6c45b4dbda44e4e3a6dbc99905b62baa156c52d055930ae2af8c2a9b530e8c19f82bc9b4b3fec2218e889b431bd427c87769b372b8c542933b15d130ee61d8f3508423cfa61dc437084a3cb2533c52f187529864c782db15550de6533838106f1272e4b482ed146110560738414938b27144e58f350a9a3cca4ebcbd108f2275a1bcc37914c12eee59a933b150d299e5dd838914cd00161548004851b1fbc8f18e04800b0b1c2cf91c3000a0a326ccc34104fa49da5fecbfd1d622ff46cc8ea686f70dec9f84d9997fa10dc74c4d87a2fa0fd26c0cd811df6096c7994d8184ce093c7ba4d7b9af6099c1278f789af73cf412d8efc9af3096c7354d7185d60b6417489c89ad3011410b808c94af0b6452b4d5f81ca038420d42fb8c360bea6a4cfe9087239fa6a2ce5f08723c4a6a1cb9d1dee096c78b4d3f8c1e33ee0428af50bb52e761338b9c99bf04dc06345dd8bba0b1266dc2b51819335e36a86e50c2533562e782be882b10542334ccd84c630762af8c1c9993042483b4cbd8d6a4cba65ac14d218e49a2658c0e5098d2db65b68f36995f155430c8cd512ed32ae192832f1d85328e77383231f5d206634893be8e3f052c38f8b748e6f13ec5e291dd0b6e1cdc40c82be991b09b49894c85858e37e263fccc5022931ee29885d298ef15842eb4c6f8c32044c9484c6b83ee06aa11cc05904b215e403d8cb10471319e0218d788e8b052c3a24a6f81ba29f42378a6e81bb11b406e4c5f839e0ee2268c4e90806134262cc65f06e60dd418083a289a3146c90584d098a31a2c9d54c4da226040a622c057184f15441f5457d8afa184a60fc2990142484a600cc011d663a7421b8eaa983710f421d8e9a983330648ba8f3a9833109c21c8f2c9803300421c844520d53006824843f20812ff65fe8439088a419a5fed045087e40f25f9c6e516be0dca5e9c5a708392f3698f81de9793150c29a85da86b30d6473b8e7b084239e21acc3591fae109c7ea435988720d624a4c43712912e964fa938a96db082c5de8fb706463baa584c55f0aa63f6a561c5570aa2156c83742698aa209a24fdc38f150527d62a185350ba527a617f836c92930f5c40e8439086a3aba3e1c1ed03e225e23acc78b101a1f14399839305da1bec934814d2726431417492470a9e01643e146cb856e033a362c1ff01221c221bdc37b01f11a260fe89e88c1711dc5b245938dee0e2c883878b26fa1e222c3c6f51a85159e30c848c8a43158c94d44a581221294290851f0a4b1d6414644a5842212943a585250ec20a3226cc55304da37348f18592894b32f410842f394622a440988b0683cb0df4179865b0cf227d43b9877d03c9122627c81e9242911768a38612831307a48c2413d827a448a0c2c189030906f60208da88003000426c41b797921a8a000c001036e306436984b1093612b493d85870d5e14242868ac3037a300a1f2c6a3239a365a0dbc0010a1614342848bfd129625240db83e518061914342864b22022f4c208854909121424286800107ca300c2858bfd036e1a140e8908487cb1434284860b17fe1a540db850b17fa000423d89fb01ca) (ReplayFast.packedGroup 6 0xc01390790a8a14cc32986f70029035e01380d710e60e3448440d781ae24220a4c0af12aa257427590de81af035c013410f8c7a1bc41e783d5197200540f686c71d660f9405784e7097a04ac2778c2481af18f4439890111ee07bc32c8970804f000c43a8003123620cc1c989192676009c44d87d70fb602bc39987c5101a245c33b84eb1226142437883c50cb205348628ded24ba4e4c3f492470c7618dc0ba4027a2a613ac99d8917015e226a00ac027079e00541ea818d0662051446f40b38a8a14cc2a0853b0cb221fa03ace5d114500261c8933a8007000c00488a900ea254c057c4ff1bdd01d60048003115205044af895d110a1314059895b132a035c454888507a601d46588941080602bc060929305f102be4af85450a66150429d83d3272e176c2e0901880eb07b431a84c5132a0e4c285895f1c4a20ec18d83c510b602bc0a482e9117e085c1a7933705e224a45ba871f0ef205cc0bb87350f0a05940b0802f00ea2bb4087414990b6151429985410a760b8c9cb40d7872619dc28581490de219ac404880b0fca200434f85bf0b7607b40a4866b10221f1c712883b06364c4457d802f12960f1492e84c3090a120c2bb82fa8167000c4ae814912be1bc42fe80b309ce035a0a4c6591295035e33b850b0bce1fa406b89411cbe240416f885a81af1ec43c2846f080606ec8c840b380060024454814112b6179c4af895d0de222141e783d51bde12f44a98635129602cc33b86590fce203476240b38a1a142c4a34009800600244af40af81a62402004c0030dee079c27d818d110a25741c983c30f1a1e2439e8801001205244994009879e0f4c1ea81c10a0a254c8a7921e80070f3c1e983d509da035c001818d001202cc0e08505097a04ac057823312a902ce00480d7000613e437a81e922e61f5440087390fa61df40c6933b046624e433c91dd24c2453474e90a3016604ca0a4d1dd0d4a16dc84340df81a6215a057c4f90dea07a48b987d50e72212a004c0d7000613b427c86f503d245cc3ea8739031a0f3c1e983d50012210470280af10f60704441850502e24f2425e40098012036e72f887c801313e437a81e922e61f5440087390fa61f2c3d583d307aa11b473f8883038221ec8ee86a50866479c439400381ae1bd427683cf07aa000c4348141097a139c27f88830cee002443e846d0a2a1f4c3d58079a3d221ca004c8870a12151429985410a760f441e98e5f10fe210432c81f322e6036c3e9400381ae13b41e783d5000622c40a084bd09ce13fc4aa894f03de1bd48b987d30f561f5c3998677029a0024366865d125601e44a1846d09a2100c0dd407983de142472f890910c6034c38b817912720bf41a58377072e01e492340098dea45cc33b87d30a120f441e980091286036e3f285df08c5002637a91730fa61eac23691e91211000e0f780d70dea13b428483cf07a20f4c1ea80030e621ccc3e087d725be45cc27384bd02823acc70581c109462284451926f08a249a4452400383de035c37a84ed06360f141e783d107a60f5406d839301be050425e84e709fe45cc3eb87d3101a1f2c00186550cae196441b8947001219b431d8149248e0584017810f0e4e1cac38587e10f2e10241ec92812065043e09a90bd02e6133a004c659106e195c32a86c703de1bd48b987d510021f4c3e583c50cca1a7c2a685bb02921f8492387eb1a55000e0f786f522e61f5c40687c5079e0f4c337810f000600240fe8201107220dc0a68ded24d2491c09a87270e561c2c3cb8d01102e100c7d88f7306be3f52087c6f503de45cc3eb880d0cd618ec31b866f0fa61f2c3e283c502be1b242b88149248e0584017817524ba251c26784cb021e102417dd179026905d60178571022642f4393870b0f721f8424585e91a0249a20a4c3c5037205340a48947099e464424584090a55057e37a81ef22e61f5c406866b0fa61f143ed850902be0e540ba8165029a0bea1cac1ef0dea45cc3e985091bda0bee96d894682bf49740af894682eb00bc3ed8113217a1c9c3dc856702bf19dc3f440df879e0f44452814d248e01cc1ff40db88b607bc37a83cf07aa037c25e84e722e61f5c40680db1bb205940a6892481bf04ac0a081610296227a06dc1ef0dea142418d83c5079e0f543ba80db02ea037c0a5865b16ea4c745bb81610cd60804088854f04c215d402b812b005e42f425e872709ce428408487e122e6470c0af87d30bd649ba06fc6f501b605d43e281ef06360f141e783d5113e20d40a084bd09ce45cc3ea87a701be044c01781350e4e1cac396870b0f721e5c401848b24d243149c98573253218ec6808caf14ca11b422441758c3a18dc33540df9bda249206dc7750f8a07bc18d925d01b605840a5892481b707bc37a8509079e0f54095802f097a139c8b987d30fbe036c08781350e4e042406f894702f224940afc65b16ea0bec33540df878a0f4c1ea81c109fe2284418889f02ea378c5bb40db8f96139c01783d307aa133c4a381c109fe2284759889f24de19bc5ba874516ee0b3c2b8811100aa098411b81350e5a1d7206bc4ed111625940f786fb01ae139c8b987d70fa61ccc3e2880d01be22cc27f895701b622cc0a08eaf0df60c6c0bc893b12a249740af892f05fa0d2c1bb8397248e4e4c13988c482bf3abc37d81ef070a376498e8e7b02c2)) (q (ReplayFast.packedGroup 6 0x6dc273819109ea13a448588fb0e0a173c34286ba836f128c47881910406081c243884903e223fc38184790a361f5440082bf0b6e173c352890a832306442428894832b40ac79283251f5106460ca840911e206dc48187010412080c0f3816f08a20d3c1a4812b06ee0f0c3c6873d032111464768451026221c2228c195081223c447681e712061c0426583c30f1a1cf48a684f711fd06560db890b08ae22540ca88ed09921e343c3873d0efa120c47d81f311e24984276812b064e1142241c4c90f1220042798677224a241a0cac90b08ae22540f381b70412080c24191070f1a1cf41a7812b09da23c40f988fb09e60652276c1e702de06460c880ad05dd120e0db820904062cea22bc1b70412080c241837708ae132e1c488708907242c481848311da080c103850d0b7a128c47886790e021e2440086a10c7a241a241c1b70412080c0a0834e836f240c24184cb121618d43808203040e06dc44a84a311e216f433c86a110421e3c276850da20e07c442480c1057913b6104820306ee05041a341b79206120c48586350e02079c27688fb02e213cc33b81b689db079c4818483121618d438081f311e205bc33c84fb036f06dc0568ba48997151c29a8652899348f443844a38412081c7374483890a22541048207229223c40b789030e02080c15e80ad10e2079c24181910e721e241e18393120d12164818485090f0304177448585da2122241c1310c9e23b222dc203040e335222bc34911d9114e1938f0688a308241018ca31e5507ce0c581f288130824103914887cb1aa436086a687c3078c85f9260877b0c241de43d58006349405e91f8827b000c09e43d38cb6052c3998775101a05845ba866b025649621e8c3b9076a16c460643cf834a0f1604f91ac872b01642bc82591b390e0e1548d9c86b707240e881aa85f715e4344427f9d1240740c78ede83e708241038691077906fe0f484f708f21c8a0ddd3cd05dd05de6b8899682eb022c5d441738ab60f620afc1f726fd052627a80d6825b085c13f410f8dea45ca06fc65b070619aa06dc6dd0d71035e352911d22a503568a79019200210a4814401588da1eb2001c0151212005400182db10c5000e00a895d00062422059c3e1090a43aa001c0150006344c4aa83d101661c0c34c87d30f560b744b0929523d2250a059c01507a20f4ca03846d128502be2a7875680ef07bc8b84015879e0f441ff8073002a02bc4a680770a8214ec299854510fe000c689894707a20f4c059893d280e118c00e9136816711dc96f87d30f560d742019197095a415c0df933520b502be03b85410a760054299854510fe07bc0018d13128e20dc37d83c5079e0f441e98e5d127a13a41ae846d080645cc281904b206a1f4c45284af0f96201c82b8eed0cfa19ec03cc551253215cc88a4077802a252a03ac01d08c5009e28184bc802b000c68983d107a601d4059801510ea220c43480270f562214751814f015e01e4740887c804f000c68988830fa6221437d8880802b02cc0018d13079e0f540a680d70c9e005445381e3004e1cc43e98077097a04ac08740779a26139c28c8952804f000c68980b3002a229c0f180d7029a14343b987c1004e1c5c0b4816f12624cb4898892705e20e141ad4027a4d249740018d13002a20e405988a7029a01d432c850d0d2a0f3c4a986fb00ee4b7c3eb87db0e66036c49f845701aa1fa442b862107260524933812b025a009a06dce5f01be23f203bc0d107a20f4c2298465127d005600a8077002a000c06b864f029a02cc32c86fd03da22a40b88e5f128214342a285330a8214ec4808cd90ce63a6416988c1272d00560a680b3079e0f4400a8e5f01b60ffc0a4c0730116205492340db83de1bec0a6850d0e621ccc3e087d724ba49a428c92df1102132445184530e81005606b80b300ea000c0f786fb029a036c0958015072645c200ac149002a210a0a4c1ef0df6053444087d70e66043e1c9816081b707bc37d864f029a14341e783d5097a139c28c87d70f8a49a408780db10560f441e980d108a6119423c8852821f1f5c3ba87d31086043c38b80d3112d043e0b48179114244c499682f116ea227a06dc1ef079e193c1ea84bd09ce14643eb87c524ba121424186fb029a20ac0f783cf0c9e0f5425e84e70a321f5c3e292690d2a043c4178393004f016c0f7814d0cb20f1401382c911d204bc2a780db259a1902087c1ef0a321f5c3e2926900b61a5406a8393059223a406dc54f090e1fea06bc14d016601d40018d131136245c48c86fb11de20aa059c075000602cc43a907901ae246406d8479109d036e48c83d107a6501c73240d7800602cc2818919029a0f3c1ea86fb03de0b248b88635266102ce28183cf07aa193c7004075863641e403a8885231202be23c846d01b6210203ac14d071a196400186fd274207b437e838d079e0f541e18c5b0f161e34095880d0fb619ac31a84bd09ce140c8a988a8804f0f3c1ea86fb03de2bec0b086350e6612f43eb8b92802b11f423980751159000e001801512422594445838d1d5e15142998653079e0f5437e81ed0786316c3c6812b0fb612f4273915312bd005606b8027000641e400a8887110a02cc97388090de20f441e98509276e21a405788830cee1f942ef85ed1d35005600a8003004e41e42a285330ca6043c0a488b0802b) (q (ReplayFast.packedGroup 6 0x175a0c7c6a90b1e0a3c2b5868900e6139c0ee81cd03aa175c15d8c7101fe06a4079818f131d1aa637486d90c251a9e02b8059196d1a8e598863d165d1a7e0068c9c8d334284642468d89ea2eb2344c689087610bc6d646899b7e108c6e844db8a22144c87a84db0876111c63a44db990e10f46e844d789ae136a33fc021029608bc8ca81908cfb01048fd467ba2b64e24123466f85b60ba4579466d865a056c63746658226122a32bc4f509de2f2a32ac4ff0839133e27984ce8317062c40c463b815216cc14e445388a63caa31cc0e90051133e0b884cf1a32383231bc09d1be1188613385530062187602c80f715ca30da2f6d0ef21ea1a3404f804b24fe032487984ff18d6129c93d45978ac6169c2ed8ba70bad0fa63ce83e8891b044c2464595872e1852230c09b08c1043e33b84eb0fca1f4c087451f8b2e147c2ca457b8af62e8a2f5c7a31a390b461c582d08007000c5c845e980062eaa2f3c00318cd06f600181bc89ab000c26a41858006061222ec00308b9177e00191f88b7f000c8dc45bb800630a20b3c00302cd15fe001877a8aef000c4374549800648122a3c0032601006e001801a8a8b000c9f6454180064402269c00309a514f600192728203000c080453b8006498a299c003249d14ae00190dc80bf000c02f451b800646c2286c003228d13b60018a688453000c11444d180064272265c003212900a600180288993000c2a444a389460a948e844a39e0a0a9c7334487a52602aa242c1bb07e9074e0e98e7888b71bdc06b437d83d20df20cbc1e9032d1146039920685df1bf41774415813a4ffa145c54705150ef60c183bc880b15fc1fa42698abe09a20fac1f50f85100e13c8cfe87a705444f443a78bee10521c0c39317c50df637a91ec86af0df44c1433191ba0f9a177c39327410a2e32f93ae83e71bdc65c41f187120cc20ccc26d276106461c989ce804b09b45294021870249b2009c19105a600940cc8ba7004a0664101820719aa066400985430042106c5b78191040a081c46988d708063e3c1638f66804b07cc0128013090e07c447141f3840e0644242828b04063c0c0128013090e14d42a185d703e507c616e8190837703942334189a5be0e141e987d6804b064416d885c802700940c8801303e20d5a009c189004a004c22883a7099106260128199080a173c22d802503761c0c17780ad031106ee0dd819088b700940cc84050b9e064427b81ba880b279c01241f188b60662012c013004a0a9420240259126236c2a385350a8614f443682332731004e0098191250e06641018207057e173c17780ad090a00944b6801383e206640c88203040e004c46d82bf0b9e0d5e16e8958802712140cc8203040e004c17782bf0b9e02b401241bb85ba22aa012c70303220b74455816f09ee0622009c1f1090a06ec2848209040e06441018205112607d4381816f1ea63dfc78182cb0026070c3c683c306ee1d6a009c02500260d5c4658323028a13b20ddc19103760b6c423448583e20824103819922922344228c209040e06648a4819104060afc2e782dd12690f9621a900083e70ac47cb4199833207c61698190833307c40cc88eb090a151c29a85430a7a07cc9cd8397119e239c1bb86f7040607b41f2910683e706642a3853503e6232a0f8c19910da239c1c981f0833312140cc8a22880b06441018205040e14320f8c191040a081c9b041998a8e14d40cc81f1123e07ce22886530322081410384ca83e30bbc0f980c1031a1bdc0cc83770406081c15f85b7080a114425186790d4220843c781f1220d128e25182ee88a313240c88203040a081c28d440583220b6c42641f38dee06641bb820305de02b426881e708a2101448a81f30e6e243a202c4c90406081c15f8191040a101428dc3250a1b3c0c1638ef8880b1bdc2db840489db064410282071d820b1c75f44d1833222640c885470a6a0814103865309a222ba0ccc377072e0662251c1910946030416d88508333080c0cc892d1112258c0f686fd1b2e0f961e9878a8333080c10382bf0b6e0bbc37b819903e2441c3c5878909da20041f286a089db082410182070ce619e41db887912460f4c49b43e585de06641f281f183e207b441f80c110cd0f9610482030c6a0d3c0cc83e5028222721f2d1070f161ccc10482030c6a0d3c09581410c72219a0ccc203040e0afc2db82ef015a38343c687890e7a200427d8209040606641f2812b24ad134631e84cb9ee20b1c7cc44c98322082410282071efe0b1c7aa400180023532242c191250e12140c882d9108a0bbc060888e890b132426584850322080c10386f703ce0b6417782bf117222f405685b724a5132e26581908993064426484cb85b2230a264c4850992082410383b502fe07cc45d888f0dee079c22844c985b20642242d2870321120e32786bc86af0824102814706ae233c1cb836c836f19e42778403233d06460c888c7040e120c0db930b0406081c5218f288907080c10384571cc20a9c7814457854a0abc73841b7832214d42a185d7032208240108543036e22545e4876f174e23c447f88f308361c0c0fa846d16de23ec0bc867f09a106de0c8818d103506461018207036e22540f3819112161bdc15e8451015a23ec0f9873711e1064622d819088a3080c10382bf057a16dc056864c88130fec94a41b791fe) (ReplayFast.packedGroup 6 0x1c5c94e4749823e05523a3c329065a3d2239bc2d9138d1cae1978ede8e47128418a471f89aa138a38ed0bb0e2f462c6bf46ed830600a228fc669191209c43ff879f0a3d1ba625f923e8dcf087c10b85da82a3054409444539956114c75b46e180d6019c0b845f783a243cc84485f708d11b6615a8da28c1711bc30546c98ab645b2363c2730aea3172341c327257d19f63e7910b02e519966b383251a0918b602185a0891319e42444615865e08522a2c3970a89106620d84190b5e13821bfd09306fd016e02d867c8b2b016c2ca457b80b615ea2dcc05b1771168602d86148b2f016c6de458f80b63772295c05b1b75144e02d8bcc8a23016c60f450780b6489a276c05b176d12fe02d91e48977016c69744a180b618b2245c05b246d115602d852a8243016c090405f80b6017a147c05b145509d602d868283bf016c89941d980b613b20eac05b2149063e02d86ec82e3016c0ef4091813e165c68540799cda09e46ff405b8d8e075464085511afa01e4126803d00b610dc21c842107b21e543cf81711b7e31c489d87ef012105c60ea805b087210dc6b68db9190d01e60ea803d00f232042a883d88123016c0ea8421086e14442898ce31aa2333a03cc7950f3e016c0ea8c811afa1544402405b83aa01e4640855107f636540398091031e356c28384af195200f413a84ad092e0f646ea8dc70f261e6c3cb861902261c2c3dc872f0ff2122c2b381350f6625dc25f817103c6059439887cb0e2e464c02d84550ff501f62f889f880f330d40ec818f1ab612ac03c8091190235dc03e8cd284eb02440c78d5b22d2371c2508d9f1baa1aa468841d9831e356c25580790dd21b64289861307fe455c4e98283154d07363a6879f0f3101f61368c1c80f301e40c784971ab501e603c807d1a62063c6ad851101221c8c03c807d1a7618642558d270ab612bc38e81730f2e1fe432086950e6e325a03ec28f031e356c25581d9039a1c8c640858f04ea01f451987210cd21e6c40b8d8c883f0e444be428f83b2056c2c741d98e46315c640828f0cd21c8c62b818f1ab612ac24b871d188e186438f41cd8e4602440c78d5b1902163c0ec86690956125c0e641d98e4635ac03c858f03b2056c0178c81049a153c89691f7196d07666408d7d0b1e1c8c2d0821f042e09340488c570a9e076465b83c9083e30b4100861b0f6612ec3fe85fd0c0a1f846638c52883f32043918c570a9e35f42c7824d05e2107c30c87b30fda1ffa0eccc810e46315c2a78d7d0b1e1b9c03c85a1043e085c126809103b208bc0fe837310b2199420f83cd0c321ecc25d87fd0fc216642dc8c4b18a5199630d8355257e1d7c3d945a1831e356c24b84ab0e46024448d8c810b1e19a40e6cc571b1a37940898ca680f3063c6ad84ad039a163c13b8ce903aa32042a8803d1afa168462b81d5039a32042a8827719d209342c7803d1afa16841bb818f1ab6125c62386190226154401e8d7d0b4202441ec8079162223643c9879b0f721cbc33290bd03c632d20eecc51099107360e681d5831e356c2558d40839b07742c78c810122063c6ad86e10db21444289803d039a01240ea86b7092e43d4282818d0d9204d43958797102e314c2158c3e8d93044408986c90856378239ec2b522191cde089879b0e5e395409a41dd831e356c28885131aa244ec2558c690eb635020eac34124e907361d181cd051e07540d3834103ba03fc39b46a98ab61aa239bc18f1ab61b84288861f02ee2304282471f812230e486c8c568e2718141c145a184b61682380c2730c39107e2888c2d1afe311a03cc05d03fa044c6be83c90a22144c94c80790f2631742cc87b90e121234047840f083e30fa048c7231ad60244661832f0d8f1cf464d46a780720f622d0cc5d102d024639b809118d21a9c67981ff0b411a9e024831b056a427c2978cda8b4314443808d7f0b1e02446348d55022618641e68c810a9e35f42d087490d8e30d401786a70016025c6dc8d4a8d8f144438f87011afe163c6aa8619079a320418d827d2222461c6a0852d00f2351a048c5110e3e1c046bf858f1aaa044c30c83cd1902153c6be831b006a1d7467981ff012216843a387130d4e30d413e91111aea35042228d648b431444289859f0b421b1c6b2475d8a221c7c3808d7f0b1e00d46aa81130c320f34640854f1afa0c6c6e28d4b01261d746a08d152222346c15b827d19d2359461a81fd00ae33b23aecdc50eb51c063808d068eb710b46a5471f8e3e348a380c701064e1cda380c2f10e011d060068bda8e7b063c2578d5a8e0327643808ca08e3f1c7c2c7832d0e6f1c8c6b5471f8e461c7a396c0431c211c8e0c784ad1ab51c7e661832b1ad51aa6193915e80fb09d4017807d1b921aa238ec71d007a00cc611471d993e00bc61c470d84b233aa0a2c04302891c066b583251a0d1b3683a93f127b2499ca0746c98a22343c6bf8dae8d8f35446a546a980ae32da344c14d00ed136e0f7838d059111d629f85310bad063e23a818f0846353a23acd6d09b5063e0c78d73086a36b20c7c3fd0d1236b40c785a919f207fc2cc8c811afa30fc1fb84b1096612646c88dc3193636bc1e4854f0c3200bc3f187630f3e1c741398474831f32040c786091b59063e0c783fd187d063e6408d7d0d52063c667855304da16443f987551b9a0a8c34486c18ac6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15949108d3f074e09e49c24719948218ec124c24905661c623d1ce75054e3e0a38ac50509aa4d022f6c01f02a915fe713815b1d81088600382a30afe022c11081028aff442446a8aad0a5a46741ff4221800e0124117820f0546022c13b93a322f61c5430782210dd21e8c042929f156e4c2483d857f24fe48b42f6457f83760e4c5fc4221800e022c02482a307fe088404f87c30199088600382a301160ffc63c93a30f66455c6c283a70dca08842bf822c8f67022c1ff8c79000e09dc024828b0e2a0a8c03787a30b06004c3d9822d04421e123d9c21f0a8a132436e86e50b691c5615187c101220a8c117820f01164e8c8bd8013000e012494486e90f8209dc042831b18fa093405681bb0e2a17f43b886130e0a092c3d986ef0daa21ac299833b067202dc3e687ed1c8638f47238e3b0a3e108c30c8e41093e38fa3f6c7650b6e1f9c1698a5514b62864527924317891f367e48e2f1f9a3f44764854f005e18741fb8fc48e2b0a8c2ec93090c9e1f343f38e431c7a391c30486690e291f9e0ad84ab09661f763618ede8f9b3f247e6860905a62ed45d792b1173d1f0600980072512159413b808b27460ffc63c8583170e13242d187c0855f1da41578ffa8f8f00cc33e47c383ee46d48ab41dd8026087c0ee47c18b4e1e160dd91568e5707240d546218346067c0b8428f813a0a3c06245eb8e8e3aea129c2530745115e181802888ab07e40b842e7854a0b9c4c4428f813a0a3c0d0806b08a9113e2b087cc87f30cbc60e430f9fa20cbc76442af8ed20aba170c30f09910ac63959022855f407421490128427012c0644007800e084c1518f291e420aa4781842505c1098e3078097a5de022c97c400787f231f447a8457055e084c13182a31e4e385478181ff0bd60ac40038f1b0ac634fc2d38f1f0796025c1fb8f1d089e126425980591a023c8c75b87a5022600bc005400785063c9c70a827301da15443e18c7906a60d7c78386210fe2169c8da8d3f03ee15848c08f2b008e205c1f58eb70f26001c1938cc88c4332c48ab42b18bd6084c79384571c2a0fe463e88f5055e0a8c3108f1b0ac634fc2d38cb1270e11b4158462198fa3c0c07689e50f862ab477c45eb87f231f447a82131e4e182415782a30bb217ac78d85630bae4eb42d381bb05a62e7c2368bae8bd7108421a8f1f1e4a13f4957445787f231f4157808b01f60fec47a821325f2438c3f882b1089f3c7c2278f1c87f30abc081808b07f64be494a82b104260a8c7908e611e3a0a9c2278f0305c318ec78f42b185c225d2152c0570aea09cc019855105490abe151861f04260ac463e8f031982098c79083f91c2a0a0c07b84571e36012c97d80cb01923c7c04c8423055e3c9463c81a306ca141a22bc2131e420a8c15884211e3e4abc065843509fe3c921fcc24d008209ec97d8ef91e3e0b1c2108f1b07f23c742f58db285634bbc15182131cc20a9c78185a9053648ac05280a10546187c10982a71e0618ec1318f2101ea0abc158828318f248a468b42b187f210e478d42af84263c8478f8f1d08ca113c16989c2854b1d5c2c882d515c9084e15882a504c60a8c15784570f0a0a0c3e380ed22f6084c7cb8e45204240b404e86210532403c1e8852786be31e2109c283049a0a941318c7d11ea3e547138553006218847c68c7906a60d7c7bf87c10fba3624109874b0a4e001c5c247c788ae0abc3c28283049a0a9413182a32442183c63e88f51f2a389c3108f8d18f20d7c7bf87c707ee3e2a3e3cc1d0f830c941918f99096a3b023c2c2a50546187c97c80ed0bfa183c63e88f51f2a389c1338553006218847c68aad1ea61dbe02b8575185d115e15782a504c60a8c0208457049a022c13d92210bfa183c63e92fb11ea3e547a98f8f0aa615d42c887eb0e1636cc7c683f908423e2a22bc2a50546187c97c83fb0c1e4a5463e87f111ea3e547c68f8f04ce1fea157c2af0562098c15184571d1e3a24746922b0b52005c052829b0ede040c6ff861f2442188414186711d0a184c63c86d31a2d1dbe15782a308ae18ec743855304ce18243f3861f04f639b42ba85910fd61c2c6d98e8507f21f1a131c263050e1e12131c2a30f8218ec3f68f1f0ede098c04592f907f632c478e8f210ff7113c4ba47ed8ede1f0413187e7050e1fb23f7c42120011fb613187c10ede1f9c97c81030fd331f430747e7855e0ac4151863b01164be41fd8cb112ea1f9c63e9019201e113c81047e79d0e3a142278e888edf1e343b782868f9f0cb4795476f85461f043e7878d0112020c14087a3258616a4793876f2442474c3348f2b0ac234fa3e7c78d050e1e3404180890f820a8c14087a30f9d1f8e3348e908f47303404e85370f460a623e7c2a30f820abc31d8e8707fa3a243e3c4211d051f0e94a84210fe23c7a3e0c78527661f0478182a71cc21e14151828700824bec78f83fd1e36108479047c18f0a0a1c04588f5054a0a8c22b804125f63e3c21083fd1f151ece91483ba8f0b1e143b747b183be092a3d6c507019119c600986df044214343388b9a8f47004c014824b03060c241e8479d82b64baa3c6c2a30c3d1e169bb839326f11dee08d80288ee314b429b8d3e84c71dbc13182711e4d1dbe78782a505620abc7c18fcf18fa39d23b1cb3916a91d7e0c284e08ebb072c0ed81048eb714ec05580288e2f) (ReplayFast.packedGroup 6 0x3aa04bccf113ca3572049cd93026901e60098547077500ae2ed86810991001e003802b05464be430f80af11a900ae015809300f2001c1518285008a025c84f80af8aca183a015c09300f20a1404592ef0c1e00ac0498079050a022c1518007043a02d497780130106177c042861307f61b542c282f51a4202bc8ea41478a06176205ac09300f20a1404582a3000e087406492fb25de02148e986130db60ff403c8093050a022c01592eb00e60abc0d18507028e0642049c079000e0a8c13e81551a2a024c05a8565213e003c69081dc81270a8c00381551a2a09f411692890a5e30340494155800e09f4015818d067e0d04199817f02aa06bc2558079032e0a920aac2a3000e0874015829902aa05f4064415580f20a8c0bf829925de001c1998341067e087410f831b04fa0ddc015824d25f60554109808f059612ac69f81ab0b32078417d82d5011e4bbc2fe82a3010a361469f80010b320b8c11a93491c79055603c82a30532001c1998341067e0e5c10e827d0056063415280c917ca005c159829702aa141a159c02b000e0a8c10e829925f6068c15742a98d721b74153c58504510a967118f631eaa3afc3e38f708533001c199833f043a09f40158013054607dc8da8299274645ec083877118d6038c29d8129093e09f487d4299805605fc003833f04fa0a6404984ab053745ec6354299854600ac003833f04fa17648bd850318d50a5e69e8c31054a3572148c6630a5505fe151800706660cfc10f827d005605fc11b92ef0afe183a11bcd2505f105fe04e829102fe0a620eec237032f12ec16982a71f2a0a947c540b580f202d414d82d3056640b41529000815f0a5c0ee409380f211540578093054a3e54154902c821b05bc0cb40af9c8a0aa471340939f160aa4800402b800e0a8c0498d15015e00ac022909f0aca0432015c0af0546001c0498d15049a00ac08640b59c8a0acc6ff40b1a156097a015c2a3000e345403c85652512427c007802b1a4212ec11b80b501620b4e74682a51d0502d602b807b0e36428416989851bf202d474642638ce23a22057c2a3000e024c68a808b015e098c38c42a585ce0b5c152426381da0a8c0038d1500f20124116852f181a033404f852308a902be045800701264a24081409380f2024c0578263050904360658718815f024c30792ef0546001c13e833306820cfc049821d049a04341e580af253d148e3e1902d1c8a40044f28f96815f01e422a907b015e3e5c7138ec11f2a3e642aa802f054a18747c583f71f1902be15482c7205a3914057903088ab3d4c1548f6e87970a8c1488102853739b41598f6e852302741e88298812701e4049828501160a4414d82f58f464bac1c991d2853701e404982850106022c003821f05461db42d48d2105362cfc0528c5f0afe1d2422a429180f2024c142808b0a9509260538d0a83fb452485486e6821b259c69240938546001c03c821f04920ccc2bf827d06820cfc1bb824d03fa474c97581ed019608dc2fe82a31a7e169c25d800107960a44017805700f61c6c8508093054e0b1c8e18e8c812739c47c7809302190a4633887ec846f3d4c1538e6c83fb0a8c0038079043e092419980850afe09f41a0833f06ee17f410e831b049a03b4081861323021c1465887650002033491f86e71976023c2cc90fb059607f411a8e471c52390c31f8e3a846b07f402b83cb005e01ec38d87612142148c16391c3052208dc11a8fab05ea14a4384452380ae00bc03d8f991f2a043438743cb9dc63b0477382c7015d0b2e7118f691eda3afc7b8802f0a9e18741fb8f64821b07f402b802f00f61c6c39087f3021a3e6c7c083cb27dd0436850802f00ae07f42ba91c319ee16441658523021a1c2231fc5750c36153c1e5863e8aff16a469091d5014a44c42ed424980f2092404b828484934bbc124800704fa040a25dce27054e37fa124d2ef000e0ccc151807918fa087413e80ed23020d0419f824d04920334416808f0b320bee25583f709761f742bf82fb1c7a38ec2118e4085f7015c01782fb25d115fe1e483cb20090bee850802f00ae07f417d8709058e04446fc8faa85f73b047bf8f8d1f323e5401781110c36153c17d44bb9ed23d9c2118f6a84930a8c0428007043a46040dd827d07fe48fc416853707e90886331858e80f30884151861f04421f3403c80070aca09dc13c87b304420a8c3ce8d6f213e0a9c0078d210afe1e8a03cc2490f660a8c00382770442488413c84bb0f4601e4153857f8afe4baa03cc0070f66088403c42498282092225dc565097519c607a80f31c790926110878d05461ecc3f18a410c76001c3388d1504911f8e33882210fc61e7611087b30546001c6b78565213e003c69082770f4601e6117879d00f11fb607b8e888ce3088433887cc82cf004c38281670c1919c611086710fc702c405a82d3130919c63d9822f000e01e41518221244209dc10f84bb0f461f8c8e944bb9a4216a414d8017014a176c33885c51a420a6c00b80a509764cb42c0824a8fc71f8c665879d8f3a39623f3c0f71ce51f8e3f18e8c8f670884151861f0f6608843e6c2a30c1e48823e1c2a91f1610ac7c747c1845e083c250836b0b1e13223d9c2a3000e088494480cb00924bec13c8277049a474c3d9814125d612c43e687e71c8619a472347b38546001c02482210192)) (q (ReplayFast.packedGroup 6 0x151c1a74747a2f6002415d80c1050648a463c92950fe217542718acd21bd1afe6d58c5122791aee31985ba8cf71d6c081464d814a0a821cad00b1c823dac1ca8f928bab4d0428243bd89ea13dc94741b78dea447c9c1416b907e37f42ea4149a6ca1334524400980120436003816a817b0b1c35f4009836e183c2db8cd7029208bc1078205017a001c004808b047a08ec9d18287020645ec3a38565015a4a2402482ff24660bf42ed87a30a8a10242d3850703c2217408683bd0e2a1c7c3268acd097739340ad8eee877b0e4c4318b7a821b043452240098012183a0dbc1490c1e08bc10781b701164e8c081917b19761ba412541b7997609120a4c60f017a4ef4004d2290b6e00240038a2515d22b9c0f683930b262b6c6cd81f70282052491a8c7d22cd02f600380bd02d71c140b540bd817a0ddc0db83a304f609dc30781030b6e420425d867b000e0ef233dc60f000e1e8c0238ca50cf6488c22944bb8c1e16dc00381f7236a0ef635d83bd16a607b441343bd877a4d6c42990de877b218c8c441b7836e02f413d93a322f6040c3078397045e083c63c83ff095632ec37488511e1506de1bb8009000e366c0fb80bd22b632ec30740bd8fa202f425d8857074502f642487d1017a0ef40db8849017a0e8c1dec3770012001c1cb8d9a817b21243e8885b017a06de6268282817b00240038ae90012001c0fb91a115be22d408193a30c1e48a466b8107017a31f43f883750a760bc41de812715ba340c57081b716ae436a42dc7d1109200240038397116a07dc08193a319ae041c05e837505fe14ea424c7d11092215c25d839890af0a0c081860f09764a22424c7d106ee0024003810322f6183c91480ad18fa16dc42481e103ee004c1dd885b05061594024918119622172326cb7d153a2dc442b864c90bb183c2db8007194a1aec22e86ef10ba2df454e925b16c12176550885d25622daa42ed33b25622a6242dcae915c62a1456e86f724a5212630787d1020602d49d1917b2342041c28380e307420a0c94483330aee0cfc094860f020645ec0248cbb019a31ac24f90fa904f2dec2c98b7c8fa31f4425d808b07451f463ad808b074600240038ae90c1e16dc914837715c64cec0a493c115091d6e04583a08d77216c522467b90922d4a118c7050d750026118824d0fa2040c57a85f30cf6002411887d127461d6c57a47d1849a08c43e8814f16be09341d1885c8fa32bd4118475b8dca09343fd89d28afb125c2578150881302dc05e8028849f2d4c48d87d11471090e89d8102846308c400483c1049a183c081917b274644ec4e98cbb0dd2091a118c60f1976004c126919d049a183c507840910ba0e8c7be80870102335c0048231049e1fc41fe8242849f4ca49498c590fda0dd4264882705fe169c3ad4231849a183c5078f7d0ac608c43f882439af610846c042318c1e158c1268a0f1efa093c21c8d80821b292c51e810d142d002612683a100121c14126857d10b900261188243049a001c16c8b4b1692002454a4243849a0e84121885d849a183c12b86718aca2352121c1f70ce2090a0b5c16b0c2508c60038a4516f62d7401082311689216e42d885d19c9219655683fe90c711b45b4485d88da28fa42dc4f51495215e37e86f71705214e23684f516d521460fb814107a9213e8108e89088a3fea426c4b309620952425c437087e3a0a424cb5926762a5a423c391071e29220a4cae315ba1bd40a44845a4e20fec2c24843841e077a420c54f0edd20fe81d8dfd1d2d20f671c82611ec520ee24b81289073061426f48379e4a39041369026906b073c05584d0906713a427b8a8c87ab004c1ea81aa90632a24514891b04662c12403c4f5100d20be7e28e2f1e1e00947e644d789ae4aba391c3bb03061c8c1db482b87821344014817102460dd2410c4db02e1206e0c286ce900b30644028e629033109c80b48158dea44fa408c43d084610d4749480b964a13c45474809802e0fd2403c4fb151d1ece57e8aff160a2bac00a8b02870f0e1c3d9435d963e0d74594480598322bc2401ca511fce10e473e47ff877e05c21bfd09306fd1fee1b9837506660e8a3f6c3731a860dd23f1c4d107411dbe130876e8cdb00bc33647dd886e10947fc47cd802600a23e3ca29071628ca3e1cb0b146a0e3459b437f86fe1ece1c8891a8f4746d465881f7230113b627684a1069d1e7629d92c08f1b335c1b84747a7ba0a1a265c0fd099517ae2f5874706563bd23a9c75306420cb476347539dea0c7c7de4721846a0dc238cc14b25462dda2a5c54b17a11c3e11a83748d03123c2824671810246aa31fcb150cf22cc2265c0fb03aa132a30ec58f0bad118602384608bdb04ec01445b58dba16d22eac4211d41048609084948b6b16d411a454b94fa04c45674547a53a12f2294c7050c19148e28380cc89b7005c2f640ff8396076c07f44bb8e0a053c30944558c7a136a1e5cacd14f50bee5668aa909f62eca17ac01f01d50b9e20c80ee85c708d40c742d385a6141216bc75327850b567338c1d1d290b4e24b81c085972a4c51a8b3704662cc2159c1f907420d940b842a5825200a214cc04925ad0a5e2b28d0c846b198432f84c8843f11dc10f422d8b5e063a10fc4791a650776297829e832f16a4264417f9426282c9e2899082ab053c2ea40b58396076c08340af8142) (ReplayFast.packedGroup 6 0x14ce04480830f990f0e117884284c309843ab41e584121522080c0130201077e9dd853280b7016c068c0090c3d019600381de80c326746bc405b80120344020808d00c6183c15d837f018e01840328cd705f631641d08257057248a491a920d0032173c02d81e50622267483f8db685f7173400985bb0a1a161202dc00907fa0104046806306fe031c15d80130b7e016c32485cd0026211202dc0ad06a20d240d0819d0ed6016a068c00901a2335c17d83a106fe004c02291390fc61fea17dc0d107420e8c004922907fa183c2e385cf06fe0f0c20d82f72782062c28282fa878703441d083a300120fec307837f0bea118c5e9818b05ed03461fe860f0b8e00241bf801319ae03440228d75227235a42df920d0836203c1ac40d181a200249148cd70c1e173c1bf8359101e145417b928b070e25bc3e1847909ea1a6425684af0bd636da068c0d105790a366a48fda837f490c27b84f5071e2a4a068c00906fe183c68585f5241a023402183fb21c607240e885cf0b9a069c9148dab0772184c37781d701a22f4c66b81bf06e6203c1468fcd0aea3d620dfc08d008601cc938919d20fa062c2b78653051a14541c3896f08f206fc2f58a8886ff003c87042e181d605c20efc847147506de0c182e0832316cc40d800281af06dc431407f9a7235fa004c07f03220024307837f017e02e400984d101ae171c2e6823506ea2ab40ef83a322760f0c42683fe8e430dc49dd84d08a2b145444043c386fe0f040c880fb01fa002405f80b9002613440b880c101ae183c2e785c70b9a08d49708185103614141fe82ae8323064408141df8e4208141b6419181ae01fc1bf83c100120f0c101860f25264ca466b8bbf245235d41b88375027a369c0ef86ef06ee01cc1fe83b90b6e06446d28747887a10d474143c381ae01fc1bf80090102021c949932919ae2efc914837106ea08141d1813d07851b2e014853b090d0f0e10283fd0786175427182fb8d320bec16c885287870e8c00182bc83231d9486f87d1078606443c4814d1002300c3528bea8d3305ac82a8ea5085a40ea0b5c81102d5170e3fa85c28a631754077435d867237ac298822a836f21a421a843b1fb9035e30780090b9a0dfc10485c7046a035c05c80bf09a201fc0db9295155a0dcc62c83a30b760bfc1f9851a836f035c004837f041217342e38235036e0bfc180851b0b76143412083f10b0906de004837f0782035c05c8209017e13442e685c7046a01fc1d18373036e45ec15c80c10b9e1fc489d85b724521d1c92890bb09ca0d720dbc20901fa03ec031887102e1035e06b88752529035e104800906fe1a6418085bb0ade0bf417f88790b9a171c11a85cf0b6e01fc9948103027a11741b986ef00c6021c299853b01ae1b2c2438401036e20c44418102836f06dc441cfc91cea10e41fe8fc281af002403f86ef24524a4c2e785b7057a42ac06b828d10631454441846d04e2407a06bc28d0596201c06b85d520390a367e48f0f1f9a0a3473a469990f200242e6837f0412171c11a807f2652040c1b9918700c60af40438549233a0a8429c93e686bb141434c82cb106222043e3936706b922161c8838f14b1220e1c8838f14e514561c78aa2836f0b2c440880701ae14540db87d30cf21eac58991e715dd035e440846d01ae2c4a440cb2f072628ba43fcd451e2121f67898c2b1fad1a663b282cb0d3220c243dce4104e6409a43cc37f06be0d8400485cd0412171c11a807f18b216ec286858510eb0fec081407f86fe00248d180bf0172004c26888750116183c8bd922919ae01fc1ba823d047616ec28d849302a212d4319407f801217342e38235057602e405f839721020a0c07e80fb00fe20aa43ac37f0012183c2e385cd234602fc05c828b002616ec11a823d0b7d21ce9dd85be90e3048c28d486f89ca127c38f48699fd63f5c2208fe68cf7200c3be843d1ced0dfe307800906fe19ec43482bb276506468dd819126d521b678a8c1d1fb121a68d1837e90cf3f3c7e484371f850b8600982e10775218e7f88fd9086e3f9a42ec12302e1216e18283b690af39d421c8fc290a72b344054747a4521d1a424ce3504e63fba422c5bb0a1a211234cc80721be164c597437f8cf6001c076884910a61a641bf913b0c1d0dfe1bf8f0f1f9a38bc2a98c8d1f8a42644148f588d331a64307482f9f9a09cc71746998636214c00488490cf6001c07682bb0572203c7878fcd1f0620bc7178dcd18f21d2c34c8f5890a70024424867b000e17f4076860f05760ae49388257101e3e0c7ac80bd07f63f121c1c0570aea0e0a424c60f0206002442482b724e219ec00385fd01da203c1fd88511eb23e0c05e8fc490a33d6412d8fcc9093040c004867b07fa0fec407929506b21e8e85582bc8efb200c7ec467b80122efc33d860e83cb2c345988b05165e079458a4747a2f60eea33dd2290742002433d82b9057616dc060874706ee022c141917b045e31e41dd929507fe1fc425984b109321d941ce834f09ca007417886130dde0f0c3c587870f121dd43be88010f4621245f38a8116ee3052424c4fb24c2487c5f647a38f46287a41fc5d505a64782413ca5f17aa07b428747d1950229ac33c850f8dee143a3d1cabb0cfe2b423adc4d50c651d1e0048bbf0e8e183a170c29505c20ee23a3c75b0cf60e841bb87468a8f))) (q (q (ReplayFast.packedGroup 6 0xe2c450884518560f6470986c71ded229671b8f611fd23c5c07b8b091051228e4cf8981134a0df44cd438b87163d7c1638f888f6f1edc3cc48a1834a46b244fc99f116e269244ecfd701ee38c241ac1d71069226e4dc839312d5015e71880571eb52266051817087173f647f78e3507163d7a449cfe91fae3d74719838b8aa209821c4c89307120e2a44bd2351a722e6244ac373039e0dcc0e3937e9127246c1c98a5e87170e2c53f488f892249ea442c2d91109222e25784ad06a1115e5c78457076d192e322864b09911ede3db87f29113030c05d8872910f07e428380c6883f0e3c20f487f869231041a84137826e0762386c2db15ed11ce42a84730e1a2c7a067c04d019d1a4e2d8869290eb047c18a486998563f0a42ec23506e521564b48393134521460c7857b0cc52116019803d1c0d17b60a185ec906315040dd430f861e3c3a401c11f062d19ee33d88031fad208e23d847713a920762a084628243141409084bc8ddb10e480043b5a6721bb41da481986463e8a408cfbb06463d12158c2b11e4105ae40e894902d51cf623d882282d7306c821843f1d2d05a60b5869902d220c233ac47708de2f02316c8191d19109e72c84271db9133e5598bcb099e2f522f5c5eb1e4d16d67fc8ffb084e3a0a1cfc3010ce90dfe35786ab05c5095e383858e82d3110c58e40bd839e29d2001c3fd0005020637285b4800721d4040800301da05a41bf839f070e001c1fd80131022146c42282570e7a02f212bc003001202b412b83bf022a0a3425a923084af095c00180c101f603f4004862d023e214415c8ff510aa2c1a428c3fb000e03b405e484586fe49c2226c44d1b150dfe0b4884506fe020400180b901f603f41e080410746004c28d84d1023e0db4434837086ff05a41d1837e908b2114312837e908b0e8c0b4c00310ea02040b48811002604ec28d4169800621d407d80fd010202b40b488450c4a004c407851b10a2035c42e876b023d2176256834a90a302b489d8115023e0d1a422c169000621d404080410c4a02e40ef80130cc2146c8ce83d282d305a41d047d1807a45aa0b4c8750006204405c80c101f603f404080410782004c3f1851b02e22f5c00487cd07f60cc40b480ad12da13dc3e847ff944e0bac52b47d18f9a25b443c89728f8f11b45b346258012189208fc11f10b9187630e85d886ff000c020808d00c6187c1bf85bf02ed1df657e8845160916ae17b83ad05790a361468dde820b001c08242f3a81218ac116c123023e1ffc189405b845a1072001c3fd00060e1c02d80031aea0e8c12e428d85d61df202dc003070e016c00183a3000e3fa47eb8f13020b099c615405b87fa04141fd887526521f1c001805b051a0f9c4b68bf308ee0de2146c10500b62142082c8750f8e1f44001805b00e619ec12e84e71aea169c43f8d5f020a07dc146860904ce28c459682f30e06058a116c5ab04592206533932e908b2c2c1be8a8890633a5421890348f771eec23c847713411f46001838707fa0d643e3c0030745058e0b181ef22dd1df616c8b88899b2f442368bc2870f0e1c3e3839309991b2e23284630392075c0f5400387fa000a33ecc63088a34da243c2dd15dd02c640382ca810f163c2e94003890e21d404083fb0162021c022820300b64a4c31280030585121e058825e85c70f0417140b180b6021c0bb80810162016c2b28a0f056e05dc101813d0f9a20c41fd83e70eba011424385a7253635444b6887909ee19f4407823510e2407233ec4fd0ef9121e1ac86cb090e203c1e9886903bd021e02d867d00260fec12f8177010e0204949862500060b0233ec8751022004c1fd8081010e4a4c33e82bd000742ac1f386df0005161e28a876504e20b2c2c386a50cd22c6233ec0b106b2016c0098875102204f49498081010e203c15e85a90cfa21141a846bf8b660a8456c8bf68163016c3e883a102ee0cfc1fd92931102097c31282c30d7e02c42fc83e691030fec02d801302ee4a4c507856510620f9c4b682f90f9a13dc1e0887911024074441c5c9046a21c23e6c7cd05d62a1a440c5d325360ef429b87150d3121e64b68aa705d611b455247d190220b1402d8013102221d409e92930102021c3e88da9108b001c18d813b095e127401480a912da201434c816b09be085443c88328fa3016c009881110ea021c1fd800707420ddc03982bd0b5219f41a7825506c60bfc3e8853b015211944028bbd154e211481186151ff521e6133903c90eb016c0bb4871829e14aa33ec3c10ac219f435786ab046a053c0c74407875a101c18c48698cc24672431c0a90585216e64c839113f5214e19d87208d7f089435f485194de0e3c553484797ee2b646d5484592da1c0c8f88a2690870b7457c4831829e1472093c207024e4a7414980289023016c31247f595222cd4596837d162d1fb62a08468817b3f147e68fc91eb23e0c428860901791f460408087265200a417f83748f9b2a1c16c8aaa8f870bf41dc86dd0fd918762b086af0c391d5e2968b728e1b0e4c516468b846a21ca33ec5d9265e16a415e465f8a7e31ea2f5cfab06463b8a2dfc01310e6197c33085bb24d50a3e61e828e894b015c386448781c2121a155c2ab0949055600481548adf00f433e40df8dfa037a1aec04d06b91526345885a85330ad414c440583d2430a036c06d0809) (ReplayFast.packedGroup 6 0x104c34382930a6606dc0c1858507721984181839c91af004c64a81bc91a305a45fb82bc8117022c00148c7a55e206c856457b8d5e15ea462d07527e24f64922940e915b0fec0924883a0ea2e8431e819a8fc722f43e1419b833627323e1c21705051e762788c0a86fb27544ed898706fa2742075cdab0d9501a603480ea8e974f6438186be8e5734f46158cc08d8f11a42fb872a88270af417b8dab08251afe9ec907527e2062407c46a786360e72209c0a108d50e2e1c5841282ff05fc4be46919dbe408c1938fa68c8f151c8c588a0832b09cc1338e1a831307bc0c44105832a16ac07981048b57392c10a8e1a820b39a475681051d2d104e4ed89d5130e36844e8437f8d8e205a182c033007a380a17cc9d30d4d0b4e692879d05f1049616981250572040a169c177003a0c1409283ff0e0e0b4c6d580a91b62197c5fb86bf0d22435c1b1885085a70c141ff812505720adc0bb828322ae119c0e881c901424dfc17b82d302d10c1609282b707fe0c1445e88ca860b174409285a9056e081c1ce83a3046a0a0c11e90810c9622fc24e88c483d7081c2a093f5060a07aa0c8c22f041e081c5fb8413032216ac3704125915a0c6c092801305760a8c2db837f11a202e405f80c1118e0a0c4e983a10fc645ec3e187f5110a18243a543f18176030c014437f915a049400982bb015a17442e488d1029e220c08a83ff07e21aac357864706fe21421f8c125115a231c15d828311a2220c1ff834f0742004c15d839f05fe17a41f8851a910722b446881250576231c141801306860cd49d1888301b62472468c1250576231c4654137845e083c09b48c7915a0ffc45ec8bd155922b609288ad118e0aec14180c102ed232e1418176918f049445680c10576234446382ad0cbe22046e588ca91a3049445680c30176004c46883ff0b0601bc63c85270bd2234e2ef802909260542468c125115a231e117820f02720762456c1250576233c09282a30576231c32f8881115a2344117820f11020e741b38707074600740c784d70f0a0ffa468cc9519ea232e2298ba0915b011c2578e11115a20dc465874b0c122f445ec84f91569232e21a8892918f049446382bb1196233e14183a2919717242e88013073a08d41af83a3047a08ec28d85e90c96124c45f48c78b92174409282bb287a231600983ff174205dc141852718f2114c00e837e9107220c1d048c39d823b647718e0913ca3afa092c10302492306a068c1281d3119423180e9138111be9ec93f120ea2d0407c436598f20ffa170c6e106ca0b8210fc21f08dd22fe2f482290c65049615e8125042e05da45ec39718f122ee6458874824b04942db88b7117606bc273837721be4f6245dc37727b24fc483a86cd174204c48c4847926ce264a092c013024a1abc1ce83ff078215ea092c5c90ba2004c1bb88b711722e849ec817727e20e7400e90750d9a0f0411a940f0a5604c425e84811bf611e409248b98a0606ba45bc12b06ee1b3245acb8b222e045c1ba43a987521c3a459d3d927e21a24a07470f94ce1c3c1ce41a783a207240d3479d827204fc3ce408786ce021a458cf6b1c823ff47c989e5204d074e1b083630762074c0b8479196363c6a3a5cf27042a3ffa353c8a70e963c9c77c8f1b1c2a33dc3c886a68e97324c42a874a915f386410a8e48915b4e9c3a3473d9dd230ac75d446f8e7a27cc2378d328c73283423d8c1281cf039c31c474b842230ac3a58fff1ec6501471c48ab856237ac9d348a99856224a405c8331015229e7308c2b1d05229624e83350c6522866c7834e913b1b5c2c240db8daa036a32ecbdf17d21974602489593de3542402c3c30bd119963328cc08b6b201461585b491070f042e8888291273c6c7d1832520050a9e00985d1054d22167fd8c2b1e410ec60b883b1100521d62688374854f1ae436f82a690ab09a42ae8553208d1d1e79082151ff5110e2df874708863fea41bc837108b3c946158ffc8e87195c5ea47238302137a1ddc3bb06261d0c2dc43bb87761c8c0e8874310e91a9e13486a68af71914355857b0bd101fe1a784bd00fe151a367c5a70d9d08b61168314907f15ec26448239046275a404cd0b02d11fa605483af0541165e0d087ac833f068c0cf859689cb1354272470d814205c2349c2db15f119b66a881688b7f3a0c74484351d1503462e780d08643104411a431f863e0cb41908ec2863f3b9c18f8fae8b0f1c344d1426384c614c607a80f71bfd11ce334854f0cd9107e1d3880886bb107c42a4167800e4d3a090c3af0d2501967fd90130856408202bc0090026015c0328285070e203c09085c70b9a173c11a836f06020bec2dd850d07da184c3778167112a0e1c40782fd0a2a1d940df91730faa20042db888508e6161c80f4167a27643bc44582ae8243015c1428065070e203c090926b06e60dbc17e81cf172a059c16188951b5614c2090c05700ca0a14407838724d622241b981d706de0bf418081c7039e0a145ca83c102ce1fa415f822306ba2e342df8121013e4d0a3f4c09d1b5620fc06a4065850a019402b438b858e26f202bc05725fa0a14004834d0cf6267c0ccc4e721bd015e3f482850c1e44ec2fe80d105462294422838b1c62015c788889d033121167c3944111250e2e142860f22764bf43f480d1054617f445285510012018421a85f51b0a)) (q (ReplayFast.packedGroup 6 0xe0a1eac1f707a9178e10487c08b2b0f042ca45e18bc2178c3f044f396fa2dc42798a9c91332074232830701cd220e1878e1110bd20d641a885c90d30fec89c85848fd30fec3f4482b87fe160c141482386ca0a0a368c263114511f60128e4080733cbc7a28f490cd200e2113c6d1216e11f4113480787f60a1a0d6c5df03591fa613d8584801f003c64747db827e04e401447cf9e4230747fd479d9f9203d473a46cf875a1b82366c83506e119862788a9c88f7092c1414315830e136c5e94313862a0c4c091912883b3001c0a441878d9e22645e94137826e11dc23c89b6826f26d423d8b78804f48840c380268073399c7a08039131504b609b80bb0cc204b20d8c6d108f242da013c02703b205040d8442da07a30ac7a243299d56416c216904083b3009c5d88176804f061c0d881d9004e0aec1948ba10d9a1d2c9ec819b110613d47f946cd8256139c3a593d927e2066c6f6940e865316dc0d78ba109ce4fc40cd937320e907665d08329004e197c0d8885f1bd6046c8b28c4303b20a4c0bb8533050d076615e923503b21b7444446918d22246a194cba1061f0c3c19487cf1d6d009e0c381b1004e0aec3ce821f0fb222e425981390d99009e0d8879d0fb2208c42f80270236087c25986cd82ee00740958013027e1b341fd84128fb30e2423c896e804f1f643ce81b11046217c45c82b923ea42ec013479d97421e740d882bb117204ac83a874b0dfa22ca3ecc64302ed1e765d087359f92408c1958f208e1b2194128463995a213c46044357800649420d8c1b102ed0b2e16588071f9506c60c380130c7206c41e0835704360aec10c82df003a1fa42e482350a5619ec1fe83f709320a147e4823d043e22fc2f4830d08250d5e0c383570e1a1cd41874779846a13242a0823d07da161239ac63905bd1c361ab818710be18e439682868dff21a478746bf89ee13a456543578c722e820d8c639030e1d9452e81b105762e849ec907501f24fc437e8a6306ae1f5c28c843d1ce906c631c8a5d0eca061c5d0885f27b241d407c93f105e206c45ba814b0ef21f6c39a86430a32058427393308c870ff4143432986520cac7734639830e085c5d883490c72197c32186bf05fa050c0fc882b110e0af417b85a90c9a1c3235fc217030e18e45d886ff069118e610b8187002618e4992879d0bd118e60c38bb1042e0d2408d812b22aa1f640a186db10aa0af435f86390106237462a828090ab4ab43a4888690570da414046ff8cbe046c10b83190dfe0a1c2f382bc8dff0ab4956824b050118e6096822f0c711afe10b86d1216e089c23c86ff0d7d0c7e18f93de8fd3220c7e8479d847a0a0216fc96f05be1d2ea1f907485bf246c89382df0d230e4c52645f98726286a261ced11fda3c4c30a8fd688df13ec3ce43b59f4a406c1928f1e8717264c4bf82ef142505f61f685f908c502ae0be80aa854f0f041b1858e847f13a427b8ab08473007c0948491083908862a483b504821322074caad01d107ae073854108cd0646231846500ce2e6a0c3c17710aa004c09285630b6e0ddc0c8822107820e5c11f805105760adc13e82390a42174c41a84ab07ee06bc0c3826903d60d8c7b482630d220e2a0c3d1df215207140e8818706c601c441542578cb205346eb84c284730d4c00985630b9208d425583f709322394153874b0b0a1bbc2f4830d0826087c46288b3005e3da41318239200d08fe0c888e3024908860c8812511be0e720c8c22f041e004c092856303220d7c1b3823d03d6126445f41eb84ae174a0c8c12507ba08bc107827710aa158c1ce8191095612640f585d3055a197c383822083d731e411780130b9223940f5846308d2019c463419187ba08bc25581af03f206440f5c21f08dd06462b182bd18f216a41a781eb08c61fa40c84127824e08fc9ce48e387fa0a0a46fc3fd0f8500de01b80350076399a01bcebb006e396a456c0db117d215625981248e97036c2c288be8c734fc407c907503da1c62134c0130cbe4a6c40e821e836f21541348f370a9e3cca092c1b70249140609d81170272140226bc63908ee11e4508441381ce11a20c1c8a70f2210e476c832f2005049609281830cbe000c209874b11be488c13e808b115a0e741e0836311c60af45d087070562063c10f84d708c5238e2098125073a060c32f80030e960224041827d0572079418b801f05ed237e044808304fa425c396811b1bd614cc0f280bb05791d2e0c1865f0826488c092800304fa1d2c229808b17411d2e0c1865f0826488c092800304fa022c456874b057a50f405d81390a651d2e001827d0116211c2318ba1043e4e9a209c125000609f40c1865f055a022c00988ad05460c6c20985610ada207410f874688270494001839704fa022c0398413069e0bc43a548dd8b52179c66e83188e974fc407c907516ea1de439a8dd927b1104e0928003072e0224041827d115a0cd40458013027617b43a58c8b043e0ee420948db82964c422d0d3d920ea4fc481b80f889cb061427242f583f2051417a85a08cc3022466f85328bcf0a4c18185328a030e747089120830706dc0c143b981ce06f423241b7824a00740014183824a22b400181830116087c03983771189060e04180890116004c2e485d108c611a40c1881b0392028c0738c95255e426c28085e70355060e13d827d057a) (q (ReplayFast.packedGroup 6 0x12ac3df8056813700b40118223056e009c2e385cd002608d404d82fd044222ea053c4e10ebe1374053920d0835026e2db80270b8e00b401186e72276026c0df8143047e0ef41748736847f21ec0a1c0b1028506fe01385c7005a008c04d86e7227606fc273823f21be19bc39b423f85d20d720dfc5b70da1050e45f88a2813700b401380130b9a171c11a80230dce44ec0a08767017a12ac43287fa8047008c016809b069e0d4401385c70b9a0a8c00983a1046a095418089d305f616ec1fb83ed1165008e016809b069e009c2e380130f864cdc117820f028612ac1ee83f7093248a401181f910aa0af40788303171e0eb4370802881e30a8432680a11041008e91487c3045e0d4499b834f05e20ddc18d85c70b6e06340d7927b0572439c91a819101e2093411f923b03ea0df40bc8a0113e6283401189ec82f306fc4f5845b13fd03c6120829301e20acc605817917e103c6120829323fa07d41598c0301e22f9a159c4ef14f230240108be085270b6c274868c8483235c50084ef141908fe8308eef20be3d0c832854f1bb506fe28c87d70eea46944ef89bf13ba00544f04143805a026c99b8822820b281450989f1004627da04dc4b3005a0a8c0a08143020a12bc8d6809b093a0f1426f8099255a07e40df823f07420f0415989d3101620da11fc24d0b2a1cac28941bf850e06fa082c02d02821d940fc849d028612bc01384b30b8e173400982bd047e0efc14992650bda483408282cb066a0e8411a88bb05c209041d986ba85970efc1a486cf00ad0416029812b06360a8c12687c3050e08ec1178377066a04142378a1d159a0f8c38c8aba820b06dc2d5810507d64fdc798423f857a00b401385c7054607ec0df83a106a60f0417b864d01420acc17c41bfa4a20b2c28a81bf106d07ee14383971045069e27a84fb156506160c7858509a900b60168003054616dc1d18387030a07ec1a682bb287a0c3c0d384ab1129069e261847905d22c120c2c02d070e0e8c0018027030a0aec41a84b3061e494448d899914522c045858b0521e21d648834185870e0e8c0c284ab096606ba0c2c00300ae19ec25784ff155a08fa069c2e91b6d00e64cc82d9137900b6013802d19ae0fec04483fd010609342e682a30b6e004c06981fb007209f413d82fb0a72221407a88a7111e209c157403981a6009c016922907fa00e45fa888f0136175415740398b6e009c06981fb005a069c1fd808907fa020c2e385cd007212f433d8cd70fb209fc00e8185061e1d4c434939c830b17e448d4039a452004c2738505092e06142ea84010f3a1d9466b824d0bfa0a8c2db83890fb2145c3ea87a7089230ac01c827905f6185c76f901f20460cb428f4039910600e20fdc96f02fd069e91483fb0112020c2e68013095e1274007872d0ebe2f4c29e861308c61b6c17a40d3804e00b466b83fb07fa020c126801301a609f413d839d05f628dc0fd81a7017620ac1868532834f0a8c0d382bd21c642ac2da41fb84fa0ff40418013095e1f6c05d88d081a700b4013922907fa0934151844301a612f46fa81af05760ae491a90bb0f1a297437f40d3888607ec013802d07f60ff4039824d0546139c27f8329015a0aec18786ff07121a4406989108653335c2e382a3017a069c871841706b2093452e87d9237a10b419482b1189d110e013802d24520fec04483fd0106171c00984af093a1f6c3af80bb2106438c20b816886fb0b6c9a241fb802600b404183fd049a0a8c4b781fb08860df40d74443802600b404183fd12de009c0fd83fb049a0a8c27f823f06fb0aec37f423f834e0d648718d5083f712bc3ed80bb0cf500b6013823f2452335c24c83f707ba12cc25585fd0b6e00b41bb839d07820df40bf82630576476c443417f8eca07ec0bf859307170e2c4ff437d804e17f411f84ab09660f741fb849919ae48a4016839d06ee06bc15d8283210208f411d8632805b093414382bb035e0df41a68e751f9a38bc7e88fc5005a153c990437d802629744b78389242e22fc3af8acc847f16dc11f82b70576133c247837704ee098c1be844311610df627385051a720df40bf90df0d01133e11f82bb056e16fc01385b7035e139c2478377245248d4267826321be282c340c97926e62832267c2630dd1123e11f82bb118e215c7e4423f8b7e009c2e385cd0546004c143828306ee0e748408235047a08ec22985bb0c661a0425e8481091e133c11f88368d031414340875a904f14140c287148c67114c00980270b7617342e382350b6e20ac0d784e7092e18cc33990df104d20ae06180bb11a516fe41582bb095e110c2df48d789ea13a450345bfa03a16fc21c8ffc917f22fc72048c784c625ba415c49d004e004c143828319ae48a441588c70b751ba637489d4918f420431948c594ba3f2a45fc0f31d1522ce0308884912f0fb43f64895870e4944165483587fe2ab402b481b95922b3a11cc8951036150420987ed03ae08e2055c1a701551de641a87791129201632286ab0d5e201226cd04d1c9a3d0c26c90608dd3276c22d89d0870709641c1437f8dd21a7a019c03306fd001612d8004911f4ab446b446f89ee11ba437d0ab112d101e05284068ef713fc44745ad8b5a2cfa285c3970005081e104877a832f081c0cb40b3879a02ca087c50b021d0fa61e483e88f83135443743838c0a) (ReplayFast.packedGroup 6 0x390c7138e450aea1c4a174c2e920010ac685482b085d33ffc71c8f6307063e2a16ac8191e35069e0d382d485c73c141638efe8583049416042e18daa1b748f784b90d6d0b6e2ad871085b3157486742d5957213dc5ea42cb8cea1332159c66116e10ac62a484c8854b004c62891290d1e0ab426442938c161f1c5bc426982e2047c2034263953613ca12cc4f1180d0836a198bdd1b69068e59685bd1661034e03f860e8073034c01c4197809208aa07ac84b01e9060e0108b5c82ff0b6c5a140f58dda3a3a055c00726b101fe120807f004617142e58d3e80ff008c2ec802300fe067c00984ad020a02ac91480890106126c3af856107f609f4011831b066e192465d856d032e37cc1db80070e8e0df400a407f80fe0414055922904fa022404180230026329407a817f17ca06f431b8c4911560c5c1da8421112505fe03f80f5020a02ac66b922907f609f40448083049a008c0098007010a05fc257849d0a021d7c209866c82ff060c15840f5804608fa03fc105049a02ac13e831b041a0e5c91480890106008c00980f500fe12740a0875f019607e418a816880ff01fc31d864681eb041412680ab04fa0c6c106839707f60224041807300460ddc257834f0e9203d406581a30f5903d60118085000e0d3c17884e7063616dc00987cf02fe104c181825901ea229a0bfc17f247607d45ad81650e621ccc3b987d716ea14645ae40ab815609060119220841b34f460e8cc08367114c11f40ab820a02ac38290d326de06cc055870521a6172c011909f001a504405587050366172c00992290b8a0b8c1ce4015935a269c4d789b3002a26d20d9c10501561c14869936f01561c1432785cb00260ccc91486b909a6184a055c10504820ffc36d86d30daa008c652824d06ee02ac911839d04c60a0c8ed9081000e08fc13481b3047205a431d83b7115622a43c841b3800e387c5b681b3086a0832134c00709ce12bc70f81b3041b03dc1064263994a32ec2b282770bb6065c84f85a7001a00441fa84c703a2075c1ba91df062d083686f89b48157041401183970156083441140ab820a0e5c12086d31046008c6528cbb020a16dc1a085650dce0874199819703fa169c05584bd02d2032c5f29199092902ae00383ff0026139c24b825904c60fbc1d380c90155098e1fa869f04c509664dd89b508b626b2120c023194a004c5f7845c847f001c66842398196011c2cb420d8aca37da0f0c41909bd06fe2c7883e836f001c56d41b1a4521ae20cfc561194a194a0bfca4508f225aa0bcc5a510a104b601185d8820b008c30f40f1839a084204dc1050e85008e0098023013605e4078812d100a0a020bec3f708c905e609682170026008c04d82b70576086407881790806020c03985c90b9e0fec35a85610026192c25a864509361de418985a1047205f410f4179900a0a12078c0230136173c078412d8136173c0bb409b825a008c04d88808157139428280bd0156067a096c023063604b404d8561096205e410b8807054609a43a34179804612d4258831b025a026c151800302f20aec92880030f7621f4457873d02b6272a0bcc023095a12c404d8561253605a20a1c6d5113904b6011809b01e312c409240a78d26269204dc0230962026c2e380230ac20a8c009849b096a12b407892231bce18a4096824d0286020c04480a702f223440bf8df50176067e2ef82a482ff02844224179a446189c2b08de7057609e40d7836f014223120a1c09b0b6e0a1c15d81af118e0d340bf412d8136000c41a40f1804612b425a849b0136171c1518013063619242dd80f1049a085c1a38287050248a40418089047a1d7c46e82bd21ce05f444281b110da0df412040f18026008c32485bb0136000c02b858307fd00ce2a880328137008c25a80f1004615846f39223013616dc00984b1095a0e740a1812d0752073c6fa90e5014104b612683770546004c13d8277047604b40bf888501ee38e46158e14828715841268377054616dc0098143075237d40bf901d108a366415d853082870a8c13d8277106d04b641581ae820b195c2748bce81e3026c0118561002619242dd850d19ae03c43f487c281e309ec2c180368137026c1d140a59c8609647b6409b8006026a050c46f159a2b4c2778ac68137008c1a080230546004c32485bb006e160c1f689d307ee22ca01bc4b107fd00b687787a28047008c2e780268047009c0119229005a171c04d80030106022401b834906a20a041038b8f020a0af405280a1045e083c0a081f901e20da40b84105845e083c096888706d21d2201bc023005a026c00180272452335c1fd85cd0b6e09ec17d81430572335c91481430a72000c13d850b06ee0224041824d07f60ff418d85fd0546004c452834f05e2179c31883071b56151c29986cb104e1394273914103c204141be81b7006e0b542168f770b221fcc3aa820d18310416082817912f219fc4f14143800602240418013057a115c056850b07f60ff400988a5069e151c08a8749060e21541dc819e8137009c011802d0b8e1b9c0014023805a008c01385c70dce0adc04d81431a7244ec0df9229246906fe40783a10a0a06fc44f880b211906fe2828849069a09020a1c09b004e171c01680230dce44ec2db81430742203c417834d1145050e04d80270b8e00b401186e7227605043b383a10696))))) (q (q (q (ReplayFast.packedGroup 6 0x22c029822f041e0d9c43883a286cf0d9c1d043e3816a014a121c24301160e52121c3e3277a090a172c2e517f1090e1f1808b048612bc1f183df0a06022c00483870eca040c97e913b061e246c5808a29160a2c1c0a6865908ee3422121c24311150f8e00483e3029e0f94950887107ee12bc092829106c619c41a743e58116014c0e581db231d0f8e04583dd87464a1402941d38942074a1c8c5a70d81002e48d8b5300162d3a1c7c38f072229b207ac0f5109d09c6417827104de390a015c02b0d72176a015c5a500550f46001810300450f2e0038265219d09b600380f7219d07362a9826d0f6d06d62a981cd036909ce1398124878b09f4001437384fa014a1abc6250c3d0b7e13b83a2847b0704127823d0a06035a13ad09b083908f61ab8a5d06ae093c00983c10a062e5c8f7838706e608f43258275078a030416f43c5849e2e5c25a88b886e722248458372877b09e416243578a06120c127c0230116093a169c70d154d093e01180c100260b4a0e0c1c10046030412784b70201093e0e08023018222e20e0c4b1172d05b69cf852882931b1c87740b3873a006c1d1407b8502000a03bc24d06ad002e51c81ef0df623344648659029a05245aa936508ee4b7c1278d0905924b2447480770fa615cc2a7861900b2162c01781130f561f2c1da871b0e4e1ff403d90bd12ee13e40598d0107d21e943d0800b0f7a05b4246840f232102ce24085091192179490c926f08022d340e08b51081a102c05943b5822600bc2b9870b0f7217843f08d01091a102c06c8458829305248c4800908f226a21d9c6db0dc61ae2116c4fb09ee2df20e9c1d304590e0600480d286fb008c162437b89160df2049c61b0222024a1aec4c100120c0a197c5a718ed0ca68d183218006040a18cc003020d04ee09d818e860304942ec42f9824a0b12170cb9d190631b215bc57906b90ace81f9035085e40ea13dc27b00050a961bd8ba0853b063c1b185b8852f0c9c9624273801201fa12cc2b7052d08ce2e7812483131bec0c4420d80a61892052c0a504e6096c711405380a6040a09dc5b10539021e0c783670f6102061ce808106e9014e09d805300120834944808705ae11840fb93a3050645f484083bd274e0cd2043c13b041a4a240098053008e002406083b5024a0a0c3a08e11096e129c1028583049622b43838086841b04ec0098053041a0b5c23080b727460dfc3ed420d8276014c02380c10e823844102820d04ee086c15a8205008e38443a093a3002603b41ce88b506520b84190850501420fdc458420da2f60a0c15f8583082a211c242413b80a60cfc1cb84b3104501be09d806f040b12cc1ff41a7800e4c5c5bc41558bae169c418413d9de241a41978f4480a7040c09e839d02aa014c1418009018204f41af825882ab055409e82b282ab014c0aa813d050608148bd839d210208ec11e851b02a2124c2f4857d0d79055609e80530506420409e80530012069c22985d9001204941da85210a3a12ac0dd8154834f04f40298009041a096400982bf050645ec20a8847047606ec28d815122ae12641ff4155834e0552106c13d0739055600480ed05960fdc012413d80120e5c1d9813d02aa07dc11b80c10a0637a48d386bd08ea0c620aac103027a0e5c02982a502aa00243ab923f08f505563b2814f072e0c6c1bb800901da1f0c092917b045e12641fb84ab05f20f9c18090ad046611dc0aa860904190a9609e80530d7a0e5c152413d8766014c09e8009072e0c6c0768283020645ec9d188bd06fe2e6c1f3800705260be2152c4ab104504f61cb80090f861f8c081917b027a0ae432f82ad076a092c15292b2827b1f0c1178209027a0c6c07682f920f608cc00e83e6846700245378bf900420e041198abc877b001c14943b58ac604921d9c053069d0e5625583fe868f002419a42e989ce06ba159c05305060024840825988a60cd20aac6bf0c71051e40d8ac904b1014e0048203020602b402480530b6e0aec9448565066605548bd83d1028e460417481bb07ae1d5c3e08009000e0a4c15941478012051c63542e9a30206ec9d1917b00121d5c1bf90fa8067407c7fd8f69006638f2159c009000e0c0c0cc844b0f521cfc8658b3d05ba2d8a0ccc4f70565014e08180490406014c10b833322f64e8c0cc8c6b097e20ec2044199810a001c00480cd1b0a0a4c00393fd068d06163048e5080a7040c13b824d030a012484f852f0a5a3454004800719b61d8c1b793a322f6002407688c305d204c4029830307fe07dc6c34185a7fa040c024821b049a080c13b80c101720ad41d98199054645ec255800901da12641fb83950e0e00741e591eb03090ea638e84bc833303b4174805300524ff41bb80ed118600241d48199097a22c424883ca87671af425586bd09ce0ad4060827706ee03b446193fd21be0ea6004854a8607001c1814383805e21021bec80306e904862508121031d0dbe003800926310d76163805d0a490c861908080868f00245238b7926b62dfa148c4750eae0a4219ac0070ec50ca692f83f4862b2634797407d80fa2fe2183c487162d0c0e96a8a9e804b4184726904d004a3d0a037c20500de00a2180d00b204e11f479242fb88760f9217ccf21203e38f4012900685ef2afc56742f58daa1b7453891ee85d30ba417a83eb184e155c81642f59c46) (ReplayFast.packedGroup 6 0x8dc03f42b1802a01fc004828906821764158913b06e6140c1d94097812e083a158c28900e60cfc11b4289802a0a24158830282e70b6c0b942b1802a01cc1a0848300fd02d605a837285130aec1a080cb02ff00241f2401586820c8410b83b7002a0fa4065401584060ccc2b28321042e0ba414483b70562024413b8073067e12ac1ad8df507ee05f424c807107aa1c8c003934d088600540bf84e920390ede19082e9051201cc1998341067e0ddc241847d042e12ac2db8007010a48841ae86132452079c13f8705076e03dc4dd934d135a19e427c850e85d30ba4190d13b064211ea174c0730b6e0ccc1a0833f042e11642388483004e48a41db8007010a184c382934d05d203cc3f342e9935a26ec6d0845b05d20d72241c0ff06e511c622c8217068211c41f4c00907d111c60488213004e0264263800708863e4222cc2170aca0ccc2bf430380fe0024238429f8012175a015c33f053e00ac77242b1a29232ec158402b88b20f141a0833f005601fc0768373081a083c69e8c9119662794610402b88b20f141a0802b00120dcc1f480fe8057116410e82170aca0d0419f8203004e0c0c97d802b17ca32940f5800708863b7a181c303004d11f625581ae8607085c1818403084f109c76f445988b201fc23dc023221111c6092862488b344ec19041dd856a0772226c44d2155115e15a829925060dcc87c429f800e0d0419f8ee706660c6c761861b08ae116476e8ee308ba3b6414f860508c21a74237c4ab1dc111862aa85c30c810a7e2cc859f21ce3b0456c82b5053d117621b8ede88b30cfc2128ede88af0cfc22c84571db1116619f8e590956111c7704457867e111472c444b8c82458440b444989563ab421d8ea688870a4c004824e862312ac188442f818e17740654311a02e10942179060839f405c212842f20c212ac80b842b1ffd047e0e781c703ae047c1b09129062110b619990ba883b069c26542438d6a090a20dc5510f310c2e371830a815f019c0574417881a18da20acde70e1d104e104889887e74eec36643b980820ee21d8c0131175043e37a810e835b004c0d6430b8c5e0ec214ac32d1ba5006e10c821b052a0794185823500350e6635a8ee0857b0b1420682bc8037086c8de84c907e6006a17bc2f708ee11b4560405380a60e62207c8431669103663e832888170ca401144078b4617ea201c563195910062008f450aa23cba200c5530abe40f21f5c35f108d0fa615d83e5805a17621e1c08b004503c601f8553000e099c078439586360e8a1bac04125f50da62e285cb0b9e34fa181c4b1095606c638281b0805700242e780cb0a06172c2e2870515ea17cc015419983320d7211cc67709d62052015c0130c9600aa0ecc1d90195088604d901c83b3011c064809f095e12cc06a869f0342069c0ce823903ae144c0a084b50966034c013807f03b201ec1b4885f047d07668ed883481a70204065814103b2020468a80d3244107660408d15251208840d281d901ad088604080ca827342a41108c5e810304e404041d590ea0e7209cc2bb0c1d020604081770236085c5d082bb096a4fc488b8b97033641d4a07865903e502062578177042e0aec00981a7008e0e540ce81a1017602040ea8171005212d45cb815303360a941ce830281030ad405d819d02ee085c10d82bb008e0dd413b813903ae127400980e7083202021bac177042e2e8415d823d033612d41ba439582ee085ca1e43758e960c0a0d3c4af1aae1b6c25a86e30d720c741cf8375034e230406084fb26d10dd61ba831d015a0e5436d84b50dc61ae41cf80070ed613d427b83c3018205043328b5887872abc16e8ad6873f4f6427a819a872b0c7425a86e30db61ae41ca93d9033613d46ab4395998a0dd4107822f01da0e541bb93bd18e50e5669e820f19e2357468f89e50ea209f4618437586ea0c740bb837503b6072c18c4375866a0f041ce833f041e0d9e11788e2866b0ff48fb820e86073f447e5869d1f9d0a8687f82a0857321d41ba80bf225500e601c80091bbd0aa65e8800913a9095602592fa849f4d1c238847916c908a627484ef1661077e23185ad08c906ee0dd8e131e2e3c446228ef683772c246158e3110523d6a0dbc05307450556045802d0205050e28a847710b5036e029828680df3f2480f8669204500b601682430116002405a8053227601bc09285d111ca004c1d083f709660e8c12a839f0552050c2f4406f811602d4106802d848623940458009005a02d48bd93a301b60a1c03b875706fe05548be8d8503ee0334023806e82ab090c045800901da1fc455383f522fe1cd4102802518d6202a06dc02d0486022c8bd856511aa0a14944821d274602d406d801300121d5c23a837f0bae08a40aa824b10d6169c27181df246602dc003836f06060a4c0cc84bb1fcd01be1a8830f036d00b615d807701160a1c12182b9017e02e412785d10b92004c004917b274644a40dd85e900de0cd40168aa722fe1cd43d9406f80260d44037885d10fd06ee472800921ee4abc0dd8aa70e6a1ecc4058b87101e3f9a19ac0e5112d0b962ad864085230024537839305c9090e121808b06ce0a441ca8aad063f4dec14342918d660d9c121822f041e1ab41e18009095e0f949d682910bc60d2c18f833487cb15943d7830f000e002a0aac00902a90d9e121822f041e)) (q (ReplayFast.packedGroup 6 0x8c045810301fe008c0458e0901da001c15d8eb704ca03d476c81111dce0b6402c83f71db5044607f802301da022c70482bb01ea12c476c40f59d6e001c1eb855f01ea0f2c41480591d7e3b6c084c807155903fe76f80ff1dba1b0c21084ab1db103fe07f85a701223b6407a84351d923b842278109199a3adc024913b25124bec004882c82130c6c944830e81ff01440428e591dbe109c21c843d1db23b841c8840319ae14aa07ac05100fe0024092808b01ea0cbc10640f580a201fc00481250bb2022c76c8edd08520e6410640f38bba2fd416240e781e6039c0e880e501c212b4258849b08321da2079c0e7009203ec2588dcf0065036610180490a76074406c84b501ca0384004811d059612bc35e81e10441039e028801501f606da06cc05101f60c6c06c84b5036d036618d8203009214ec08d80e301f6039407080d9050a08ac1c391110a5e357c9f540d981b21c8463c820481b316041fa8204812f00541a5405d80a216b409d405180a20174107822f11c61bac0ed86db03960d5c18c817700461842028c1db0396014418c831d02ed014602e8051042e4a1419a405180ba15ac028820f045e442484f8015277a036203dc2bd06f9017602e80ad034e045403d8015250901ee03d809701b30c74910409780f6017405681a7022a1dac37586db07820aec30680f9041e347c1aa8d0480f7017405681a7022a039c6ae8d3d01da002406c82bb00f6085c001809718610366004805d01ce001c6ae820f022233bc1638d2d0c122d1a03dc3c11a3e3584302837880bb34f41df805d1b5601ec3b682e080f701ec07983c5063a03d4910812501b103d61df805d1b5634f420682e081e7083c11780ff250a005418e88ca80bb0174079837700f5017602e810919dd01760798d5d041e096c163810901ea318c65f83fb05560174694410981e60c74160875d244101ee107822f00f603d2079c0f301ea022c0844111800e0f0442c410981e603d4001831d2442085c9108d3d0782008c152867c81eb083c117828500ae03fc0bb40f39a7a0f1407f80f318c2111403f8cfc81e7083c16380f3002a34f46ae8551041e0b0c2b281251b8217f41308c3081e734f41ab8c6504fa30c4079809681cf02b40d38c7e81b334f41df886105c102d60ad8294812b001c7a4906b1ca641a48298605039902360738464808b01140464093879a044c9694035801228c2015c00706b900560158093068200548189003086e408a015c0150682024c81883f700561534817402b8682024c80880350682024c015802f205e1c048114093812a024c00a80ad01e902560498015012a12ac814843d204102562aa8093015a00ac01a802f01b20cfc18d8095095609fc11b901c812b10fc049c035002a00ac0498095205a00bc2a783f720421c048074095802a024c6b180d90c3600ac01a802f02220c6c80080b5078e40b422588170ade1aa446c86f10f2605640ab8109052e13ec1d340938126063404a84ab07ee04d40b28e8908763a2a0b2c01501b2186c0158035005e0c6c0b793fd02ca3e4480e859f056105962aa843b0e02402a09ad01f0876409a04ac55501b200d4015831b00aa3ffc04a8ffb005600d4017832080ab00bc22080551ab21ed424b8d52812b1554017800100aa02547ff40558aaa186c01781730d92236434d86970f2601543ca40959fee1c047fd4093863600ac1e280d9006a00bc04a859f012605942aa861b07ee3ffc7fd8603005600d401780d902220f1418d9103026a0d4c39482e90f3e3d8c41e92b68127155430d811104020ffc2558093026a1a74813872703864a9480541c387920f34805849f2011059606c856f0055025606c802b0ade15540158035005e0364088831b012604d434e872702120a5c1d28095038605942558e8a838712ac7c940959d0605947c54035878a005472280d9078a00ac1998341067e0c6c723861b0aaa0254720869d104a1ff40848297074a00d40b28e270b3e0b6c3028e42806b37fc8a18035012502562558341078a391c2aa80d9186600ac18d83771c721b243c987970f2a1fe404a416f80920ad492541658682077422b40d98666036400a8fad1f4e10ec7d440d981b20ccc1a08faf078a005401584ab1f6a0c0c1ff40d986660d047d7802b002a2b0c01e831b0d921e4c3cd87970f721cbc3fc80d9092e3efc21b8fb881b3044c4bb8567217a1a542628e54812b186c172869724f21bc408486830cb61aa40a5856f03c60a5c0b783c700aa390c06c816507561cc4144834480ab15bc35481e302120a5c0b786830c360444100803d078e03641d5859f0fc20154109857125c5015602a80950e11036632d814b0222080401e83c70f021e0c3bf8775101a070c3fb8ce1263a03642b885ff0b360b3c2f743a782de1a945e28777103e1b1402a81c28643180c07b876f117a3d8a181c54f1f6638ac7e0802f01ee1dbc45e8f5685d309dc84c42b18d3a0ac216dce411c521a7430d82b1800e1182144c57124dd08de34e809284271d14409931c816b15542ad9000802b08dc00a827d141d005611b83410512442405a8027046e0d041449109016a00542b2833f000e34fc1588213074e110c71e42b188fa0d74255914285130d0414480b500fd0a2611b856511aa01fa11bc21705760f4200ac33f00e6005414482b10576) (q (ReplayFast.packedGroup 6 0x7e425980bb036505461af81508397072c8ed84da81df08a40778b2a82db04740b681cd09620fdc25984ab06b6004c1d08253074601c404b82ff07e20d5a0e6c11d02da12cc2558df483833d0c7778ddb20bd06fe7778fe720be3934830847320c901860308df30f7506ee1fb849907b628dc3f681e0835b0cac4824199810204b20c4c009063e17620b8c009005a197a0b6c04b0196031c01185dc82cf15742aa8f4a82cb439c27f8a370a8205220a3d0210d3a407209fc59d056d042600393ce81ef396c77484451de502460488ed080cf019c2ec40918122001c0b28eb50abe10dc76b81471c0e03dc09f882927f63af40848ecc82cb10e472b8049086e108476b8ecf057615941364147828e02460488eca828f0f0c0458ed10872108472b83751d9d024604883fd1c0d02460488ed71da210ec2558ed28123001c76a8ed10c120fdc76681cd1d6a12ac769843d0846395c76782bb012104fe132826f1d69048e1889254824303f408fc009022b001c44d80ab0726059a083c1f723e6004c20481af027e06b207ec00902c903ee3378737133d03be27a8b2481cf0afc090809681c300541ce4001800226aa035c441086e3d0a033c081019500c6018887680bb019c035403385da50ea008c337002215a40458078802300cc19b8687067a1a14008808100120ddc9fe80f5028e437c2a54033802203b419b805d0d624204070811502061b64258803305f622c2070c08b066e01e684088ce80bb4c1c008c011066e18ac206831306be0ca407e80788023002419b862b0412004435786ab081a05b4107811f06c60d7c15381bf00ba05c419480fb00f34a24467405d86be1034004820903a2048c102805d1a4a4f9428d85d6802318ac19b801105e608141b0868702e20eb4083805d80f2000a008c3370022420407383a2802300440718337057a0b0c02e839d074608640f2405d80220b0c07084b1066e4fa48f08dab04461ac4077401183a212c402e912900220cdc85d80e501c2074425682e6802318ac19b81d100ba44a418b80110102075c0f1405d81ca03840eb800709620cdc040863b03b60e741b1805d0d62462c22181991c3905b6104854101ca074a0a5c2510375046e55680a48103046c040814b0529046e08d852902960204910411b810a020611e8503038208cc0b681890102046c15f839d07d6035208dc56904ee23e40cb81ae8043420c010835a8103052c0e08233260614a40fa93f102ee0204141807306ee05b431a90750dfa199ca0740818296004c0b681c1046647bc0c48225260614a40bb821903aa09d4161808106b615a41ce811b20e9075631581d484eb0704119816d04ea089605d886301dd046e0b681c104664c0c294814b27e206248f783770c6a004c2688875044a071413a91f5085a0a5c233821f02360aca14bc01308321fb437e83df04ae503a13ac1c1056a03bc0d785b3095209d20c4c1c104664c0c29491ef06ee05b431a814b0026005419b82c50bba030c0c4887501f205dc9ec90750cb61f0c37d81f527e201cc46d4189838208cc00a816d066e1cec1a1835b057e4c0c294814b002a05dc6d588bd27b241d49f8839708d603e410f818882db05b4281814b004e1af20b6c36902d90a561b49220851312cc03f41f387c618920a5c329029603ec0718013016e1f6c28183d481cf03ec14180e70509052e0fb808b020d037e06081ce81b33fcc78a83251f41008606c80d2800325ac00089bb010a2bd491040018cb60e1499d81f306ba26a40a08001136613ac8a987d70eea203406f4001870a0a24000865b070a052c37d81ef0ce64d6c83891bb2866339c010878b0f0e1ccc3f281610c020e0a144d33b06ba13fc0c084e1090226c492e87250f9109b62d3829f25f509a615e802284771534052862284431b74185837080d701ac11d822084c3016413641cf800e110a0c3c1cf20cd05a60b5818702d1096e0f7814d0cb21be44708d0923961f5c3e98059101a1eac0a6865903de34246fd86f920ba23a434491cb0c32162401783b525d108de14188bd050d014e29f87ec80a30144029411f80a2047a06dc05101b508ae0288372844b01441bd422380a20a720e9c05103a5021e02880868243014409041bf80a206fa0bcc05102f108860288268830f01440c3421380a215ea107c051077508360288620840b0144401405b80a2016a101c0510c39080602884ec83c7014429141df80a20dfa0eec0510b1d076e02885108397014428341c380a245f202fc05100bd063e028818e82e301440b841b78aca158c03f82868273085c40781c3042e002442d80c102721f3427d81b6827300541118203042e203c004885b01820ad4056822503b604e40e541db90b6203c17e81cb8ffe1f340db81e30b7a1bcc5e2838f060d070e11180b9042e005400182bb038612ac17a886510e5070e15d8223002a1af48f78852836f0bac42141a79fce419426c866920c105ce2d4840d0046176a0b7c41d0005037e5ba80df05e218d404b41658046183a0adc023057d055e0a68703275104ee0118090826b183c10f40a5849a000c0524125849a000a08ec0152221046e8ae90590852418a04bc097069d045600a8dc0822318ec0ef40058fd61d84850800481eb044476c80f508ba3b92088c0f51dca3b7c21d846e81ff4c3c20d40f581fe) (ReplayFast.packedGroup 6 0x39c932863f0d4218d43518b05028206a401284bc818b002420740b18162139c062880b01a2267c07582ed165903ae34283570b9e08c2073c48124ba2c82068c00912d9031627384f710661a1450a80c501b208c4548847701a20e4c06c8a15111a224412d8a8a81a308c41768a90818b034450a8a9108ee041454580ed1522223444880d90726096a05dc02507fd02de29b841e80bf051c811405189660e040d081a523e6004c0ce805103b202ec02f84b3116d01460a084b5002606940ce80c1020e02dc0b781df02a60142059d05d228a1462042d189004d00b63079289002a159404280490c261c14004860f25f6004c5f28ca503d600b40908fc8813b16a404e40af86de0422022c27d008900fe01180ca806300fc018408f83da3a7a027c01521a1006e104801a808714fc0bc4027800e4d32007c26504c1002e25a800f07860fec08885a9001612cc0139229015e0ce495a91d4801f002c14480230166013a005c02300160a2425984af03b2032433d400b8086127414484b3028a12d40078e11095e045c08c83fb0046031490880e70392001c1ae800b02d2023c856822c81cf12bc0428469101102be06e802700fe0a04057828f245602a403f80df82420d6206ec3c306ad036606c80090b0d036e3eb87d50e661ce40b081b90325036659982dd15ed033e09781328043008408140c98102047c2ec40638116223a027c0c906ae488414380730502018c37786d30e0a001c9a680ab009e04ac009814102120e4c0b1888b093a1d7c13140c9a442021430940b3a442005406780d3022a02cc1b4833903fa001c2db8109019226ec4d6867903da39d47e384310a1d032600a80d3022a02cc1ac83fd069902ce2b285a719f6488204ec5b304bd013e026804f008e0b14027804d008e09a2027c357009a010c143804f096a0f8a027c043009a0d5c1439221009e0e02047c08f01b10156193805481374d6c0c14099802a44346d1822a805706bc13f802a812b022c89c40938a8614d42eb4017851200240458329002e0c02047c377035a383a046c03f060900ee01e803b1c2d01c698a8b4880c3008c2014053887e1122025c02507fa040a017c4f5211d00a601484b3095600940d74029895612641fb8029005e012c24c84ab24ca001c01283f707fa040c10f813701d60b0a025c4ab093200942b1874f0816175a017c60f2452137427081d121c60922014c007004a0fdc014802f0c1e102c04284430806118a017c029014212ac01283fd020622fc0ae84d7025a06144c7897b03ce280c4fe8a091392053432c8e6b059a043a014c007095612c401281b107fa040c09b840b0d7900961fe84ab0042005c02583f7004a183c25984170276008c24c8df3019603240c68121011e0244014828725120c6c0168f871fbe38cc7f281ff00b200bc049402d800e093a014c0250c1e1264010813b245244ec01440258042004c00b802d08fe014c143802480a70fdc2fb809f096615ac24c841902ca0d6c0294025804200b412a82a308fe02041fb85f7002e12c492887bb034e03bc24c84b309c21b7c2d78024805b01c4016808d093200a600b925109ba0fdc0108061002e12c425981bf01de0204014408d805a01c40108017009612c41fb84b30ad6126489d819709ba1af41a58413043e06fc13880ee805b0084009801700960fdc14382850ad600b410f817d103a064404c828a805b005c2588021005901c6010801709620fdc36f8463043e00b62598499037e009c35e839e8053004c02580cb255a008c41c86bd01dd00960a4847e80430084004801709620fdc8bd8029096612ac24c802506620a6c016807102721af40508389037e11b423b80dd0be20bdc16593f317f501c603881bf0522110a038c6bd014100b614d917b004a0cc435e90f501423f9c7f184251fe100a601084b1005212ac35e40298962036c1ab801724a212c406d802100120304014814312da3fd45dd4029802e494425880db22f60fdc24c84b30956009407781be8043002400b84b107ee158c0bf84ab02e200b42e989f50a420ab424c881d05460aec321874f0052494455381a6802f12ac010801707ee45ec24c802589c2137c36f809f07ce1062010c01707ee12c41f1811d004212ac03881f70662009404680a0804b0c6c00480ed10f20092038c33121ea0c6c046807101de028406f932680e300240768025154e029403882ad22b5023601686bc80e30654091402981de028405281f722b5008600b84b107b9005e02584b107ee004c0b6824d0956005c2b582770932005414c909f25120a8c35e802108fe325406392ad1072023404780a1026a413482a8f9d20c604fc7bd4021809612c400b8015251212ac2b586bd02da427c07e849904ee12cc00983f7017600846fa80710052177c09480e1061a1fb409a8ba120ea4f649f8819b08aa503a00bc4ab02da004c0258283002e031c0648081004612cc04a884d06b603f4383809b030206ea04dc2bf09622fdc0be826b01ce08042c08662812b12cc24c804b002e032401180c702da0a0c255801309620fdc15f835b012a0714059809c812b37d41ad8081031a0a0c12680130356122c0c085df01d634d409a8453012a026c0b381c0813b0e740a88028802f05b4141809d0366056c00b92210ee2092a0d9c16d03960a0c258839706be)))) (q (q (ReplayFast.packedGroup 6 0x413a02ac0610ab20ca4105805300020134008808b001203b402a806f1c9e00e41e58059209e149c050834680df082c036c01101160a0c1ab406180a60004810405580a6004403f405380aa0044003805280ab01340068ff480a701c400482dd0189013600480110041003e80f800f07fa3ffc037800f07fa3ffc80f806d086e40b4210800b202e0664447400f809a3c9c80f806d008a003c8168001005649447ff8053086a10848139017079e169c07a8cbd07f240ba029d01f001e40b4015806f1ffd003e721804d1e4e1564030901f001e0152026c053205e12c40264053815603d402680a71d1a00ac8168053088e409424f9026815712cc02640a7804a013680f8fff00c201348164061a03e10dc7ff405587ee4032029c05500a6390c80f83fd1ffe018480f805500a6390c1fe8fff009b01b4026806f88723a3202ac55b0aaa3ffc015902c80a7044c0298fff00aa02d47e64055800240b47ff901f00aa3eac1cd84a51ed9014e015902d004a014c80f406d80da0094036901f00123a34029862d087a40b42908243204d01b60068fff203e018621b902c80af06343e8831b14ce1952026c00b05764882022c60f0017008c00581cf00ad002e011804d0012004c00085f51be60114309870500c232942ed8cbb07fe002c2b68565061e01ba02bc05707fa008c000806d0aca00b469f85a701bd01be1a8823e80db015c06e83fd049a0004003812110f9015e01583ff009b029c1fd802306ae01b402690d30daa00041fb805707da008c0558009002606dc14385db005a169c05b8c79098e07440eb837100de0ea438a80c906b101be10e854480db013400083f700ae008c0558ca507da483400985610936067c2b685db098e03a41b280b703a2075c11b806d0aed013686986d500de00041fb8057004602ac00481b7050e05cc2ed802d009a48cc2d383f318f102ae38290d3014f0fdc000915707f6015a050c8111de1026e0128ffa81273d1c257806a80230044047c00d27f900460048011006a012e025808b02360ffa008c04b011e0ca404583ff001a004415f8237050601e400e88470f09004600983e3274602e410b821b05be038420a801105ea0ae2047c00902ea4f4c7e4408580124f4a03fc05105ad01de01282c4808700249e3402b895600a42598025004600aa01fc01500020b1201dd3d920ea0b24a07402780763ae200bc0070c0e0312000c023002e0204000807f181d000600b8081004601dc004800700020ddc2db80af0156009c11f808526ce11e44dd400180ee008c021803f00de0e5c04780010052128a000c009015e02ac013800108f20d9c04d408f804a010a01fc02301d6010a00bc02300ee010c0478017001200fc25580290055023e086807680ff158c0214077801a0902037c00d0209008e0068022806b05dc03b806f00fe2a4401a8b2d0e06029c0f88b070c9e055435e407780fe2a4401a81ed166a1bdc59684f9080a4cec0f887d5161e2c1c39c8077164e062c58b87f50912452c1f08555019d01de20287d30f961bdc0f68239244a10cc8c9406f89ce01fc5488035165a1c0c0f88b07011e01dc037408f80fe2a4459684e722a61f7c3c78b3510b6383203fc35701820ca203bc7bb154e053c1f38b2307be029c8a987d70f8a49a406c406f94624d6c06c406d85fe04a2022c52f0a7e169c40e403380662982021c00d00fd00e63028021800e031200cc08b0089003600c800d0012012c04584ad01a2008400982a307fe158424d821311021c1c32f932f0a3a4a6c0c4831b03ba20c43a78043155a01b4050836d06760b4c0584019801a0024025808b07fe1584010840d0bb21d5c23a809304060cbc2eb93ad0d5e0204418806d22ae010c1b683f50c9e006491f83171a4a44a2006c02101ce022c0068155031201bc15d803880df102c0734039a4a20364014806e801b00240aa89f5055a039c045800d253600e415d8d2502be1c5438f80a10d3100e60048155055a003428e85d30b4a197c383818f0cc60554004800d0a3a022c0738021050e0ab415180fd0bc6217c1a4828c801b008404580e70aca0a1c0048155055a0034122808b050e03ba006c1010042039c0aa80090e0e022c2b28287017e0ab41518407048e0034071815300ee023c083836b031e03ec110803903ee220a083c85f069200e203bc0210aca01da080c56501160084073828702aa0a8c07ec08b04a203b40a58387011e03ee445883681df0a8c08040bf8012055432f89f501ce0a8c010808b031203bc07d80bf01fa041c94d8565020303b4080410781160a8c01080ed10621594080c80f029503f600485630a4220c207dc08b0012501c29083fe817f008407381550116062400489f507de0084077808b01ca16dc891840b2746029415d80bf0172146c1b6820706120f4c187877c81df022c00480e90a422192073c00902aa1762010c0210116039c0f940218116008413940e78116039c00980ef042600da077c4b101ce002419786b5055d03ae00a8d1481cf00242ec84b104e503460608100818b2de45bf80c524420e4c1b740c5a1be031427b835c818b020427a8b8081633d0c10a903a80cb01943ee87ef2031029e0588081014e023c27a80fa814f029c047c0c501de02c427384f500122cb43798a2f034607dc0c080d9011e1e2c3c487c51002) (ReplayFast.packedGroup 6 0x410580b50012015401c8040807b009401e404180563eb201ec20b00060a0c0688048805700ac012803d0416016201ec02b004a082c00182870002011a01ac605006900ae04580090416000c0138007049a00f40008283138a149c108874d18561e7c001802b001e40049f18ff6807b022c018c00304160a1a017c20b05aa03d2010c131071a0244004c0490012022c010801e801300840008009058900860248021042e022a010c4af09660324010867b014e01fa010c4af09660324000816a802b005403f401f80060a1a00cc09700fd002e22f800a8027000c0154005805e0b0a001c08b000600140248023058a004610b807e800b0124044800307fa008c002825f077a01ec10d82c30b6602a4057909104b900160418003003201ea001c08b00920a8c1fe80031ff6005c008824d1855000e1fd8003010600140e480a301661194234801f00961b9436b86df0ef6016a002c02100e600c400280490006020c1fd80a30166012c0bd80b90162004c17f857c8063012400b80030106011402083fb0062002415f80990356028c03a84ff17ed00860018437008a093404180210546005c6158f2880430fec04780b301450046092801101ba4b6401a4011807a004401280831e8a10047fd80451e8e023401c802100d6027c03180a1047a3aec0858056807b00947fd83fb049a3d1479c8573000209ec7a392d91dfe08ec07f87eb05c6019c385844c80430f5c01e40118042004402992d8807b0234055806a8043014c049809a8023026c7a480f50022008415186151e4100461eb803d00224f2c05d80f6807b001c01180b6802300f4052855107b21e5c3ca87f90f3e004483580611fd6013c00b809480c30cb464486690b1900461eb844508563a2400b80b7009e031c00885c127d6416c040866900c102ee00b80c6814b014c778803d20d2156c364879b0eaa02947a2813d254d029604a80170041025674483fb15860f5c5fe80f71802111436490510f2a1e7c04a80a50f31019e1eb825f0042005c04680f1030d011601180668077011401d4035808a00d201cc045007100860228020816f011406240b5808a0be2019c045006502c602280ba814f011405b40a3808a02c2042c045010901fe022807e80fb011403e4071808a01c2037c04500dd0136022804c80d301143834065808a2b5a030c045182d012602280a6805f0afc00bc02f0102012400b82bb00c900be012808b042e012415d80c9005e011403f80cb016e4fac0308fd114ce439a017c04501ea0ddc13e802b00e201fc0ac802e80c34fac06b84ff002d014602280b4808f011416280a6802737a4009400980a2011c0648008808742ac06a402d842e08da00bc09f0085002e0518068800b034c015800500164fac7ed800b1ff63f747888267087e39dc302800701ae02ac04881b507f63f4a005c00b1fb601847fd400581a600ac7fd80051fba002c01180210c123f6a002c0171f0a022c13c8f5b1fb615d400240179ff6005c067825c802f0ad401680cf002d0016002823a81a70ff401540d1800241ca033c00b00cd033602880cc803b007404540cf80160962065c07f016a18f4026408b808a022a046cc3b062900c600880010195009e0468031004d00be03780b5005e0132004c009085d00ee004803a80d3002403440678012019a066c0092879004e00983f0819700240794033801200ca064c00901a5031e0048374818300240fa40bf80120e2a05dc009044d02e600487d8816f00243a540b58012066a059c013077102c6004821e815f004c34540ad802608d2055c009079d029e00492208143004c0de40998026177a047c00917c9022e0048176810b002407c407f80122e8203ec009281d01c600493f080df00249ec404d801241d2025c0091929010e00480c680230024065400d83f200260458103001207dc060806e8013023c006804b00220e5c0218071001203b45ff8c11159e0bbc154401180220394006808b00960f8c1ce80e10ca2192400987ed011608da008c00900220034025832905ee010c0568377009a0e5c03e82cb0dfa5062026c329009a455c006808b009603841414043808601c6045800d00960f8c31a8377002200240388477144207a427b8a770e0602cc541407180fe01c4008800908ee301203fc071001a022c02583e300fe0ddc008800908ee4cec0ab8c170c9e246a03fc011001211dc56a40718116003402583e30c6a0ddc008800900e211dc01b83df00da2b12038c6fb03de022c006804b07c618d419480ad06ee13dc28c80b30fae036c40681310cd6012c0088477001a00245e383970cb901b637d82568097012c036406f8022022c038406d801200d4008847712d90036036832900de012403f80cd013e0034032c02500c901be9d9806e80ff07dc037806d0022002400391b5052501c69d1917b000e070c221406f86ae01b60368085002200240ba814280db0034008802910cd016603d8356805701b4722802b00b101b6005800f1c7a0186003860900460312029c023001a001c0058e2c805700ac71e802500a5016671c84371c7900ae0158e4480ab0c8c07a4053887e37fa026c08b0175005e00b8fdc802301540298001009a4b64029801101160264081405580aa01842ac820b00a60004026801101160024076806d1c9e00e445e83cb00b2)) (q (ReplayFast.packedGroup 3 0x114a007c02300ed0036001803880030024000808b000600b401b400180460054017800f007a000c00285dd0032022c0158283045e003400e80690d7a13f45fb8071009a01bc04280011681003600c8005038e0724006820d0186010401880430e2e1044093401d8056017415083af003a021a007c0250079001e0098003000e003c2288287006900b6016807e8003000461d40419c0201fa01fc31b05bd00f601f807e80730c6c03c4031914201fa017d31b00fd00ae1cb807e801f000478b40079e3200060458031007a0004001820b03f500061058003050e003c03f824d007a0004066800700fe00ac615802e8003) (q (ReplayFast.packedGroup 2 0x41ca800d0432086c01f801700061a9c0118005001e01c4026807d00de3884098809d07fe097c01980ad001636ac05e886f00360ec2007c4ab005212c40d7827f0d7a017c05f82ed00c9003600480010046003c4e2800d0c6a000c01c8027018217ac038804d00fa00ec03786fd00da1c04333400d801a) (ReplayFast.packedGroup 1 0x248001014e00041bb808b0022007a000c0090002004c048800300e201340108159006601f411e865905a20142001c023000e004404540018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32116 : (runProg 6 (evenMask 217) (s32116,get4 s32116 0) p32116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h32 h38 h87 h88 h94 h96 h100 h102 h104 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R (R Z7695 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4894 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R (R (R Z5858 u107 107) u112 112) u124 124),Z1871,Z1871⟩,⟨Z2865,Z6721,Z2865,Z2865⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4100 u76 76) u107 107),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5053 u76 76) u112 112),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2083,(R Z6092 u116 116),Z2083,Z2083⟩,⟨(R u127 Z3151 127),Z6980,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4356 u87 87) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1265,(R Z5229 u107 107),Z1265,Z1265⟩,⟨Z2384,Z6346,Z2384,Z2384⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7185 u116 116),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4751,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1400 32),Z5416,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2635 113),(R Z6559 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3593,(R Z7420 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R (R (R Z7716 u30 30) u94 94) u104 104),(R u65 Z29 65)⟩,⟨Z906,(R Z4918 u76 76),Z906,Z906⟩,⟨(R u38 Z1925 38),Z5958,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2929 49),Z6767,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4144,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1075 u87 87),(R Z5086 u124 124),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2168 106),Z6136,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3199 u30 30),Z7012,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z447 65),Z4420,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1292,(R (R Z5299 u107 107) u112 112),Z1292,Z1292⟩,⟨(R u49 Z2510 49),(R (R Z6451 u30 30) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R (R (R Z7241 u30 30) u94 94) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z708,Z4781,Z708,Z708⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z5486 u87 87) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2719 49),(R Z6591 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,Z7574,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3976 u76 76),(R Z7753 u104 104),(R u65 Z62 65)⟩,⟨Z963,(R (R Z4946 u76 76) u107 107),Z963,Z963⟩,⟨(R u38 Z1941 38),(R Z6002 u104 104),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2990 u42 42),(R (R Z6835 u30 30) u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z287,(R Z4248 u124 124),Z287,Z287⟩,⟨(R Z1125 u88 88),Z5169,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z6190 u30 30) u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3232 63),(R (R Z7071 u30 30) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4636 u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1329,(R (R Z5321 u87 87) u107 107),Z1329,Z1329⟩,⟨(R u113 Z2535 113),(R (R Z6496 u30 30) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z7272 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z737 15),(R Z4801 u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5562 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2773 38),Z6626,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3716,(R Z7630 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4042 u124 124),(R (R Z7827 u104 104) u116 116),(R u65 Z116 65)⟩,⟨Z980,(R Z4976 u76 76),Z980,Z980⟩,⟨Z2019,Z6042,Z2019,Z2019⟩,⟨(R u127 Z3062 127),(R (R Z6906 u30 30) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4301,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5203,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2344,Z6226,Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R (R Z7124 u30 30) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4724 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1370,(R Z5359 u112 112),Z1370,Z1370⟩,⟨(R u113 Z2572 113),(R (R Z6526 u30 30) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3517,(R Z7340 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z758,Z4833,Z758,Z758⟩,⟨Z1782,(R Z5643 u112 112),Z1782,Z1782⟩,⟨(R u63 Z2808 63),Z6668,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3765,(R Z7660 u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R (R Z7699 u30 30) u94 94),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4898 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1879 38),(R (R Z5864 u112 112) u124 124),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u24 Z2878 24),(R (R Z6737 u30 30) u94 94),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4118 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1023,Z5059,Z1023,Z1023⟩,⟨(R Z2104 u42 42),Z6098,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3162 127),(R (R (R Z6985 u30 30) u94 94) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4364 u87 87) u124 124),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1273,(R Z5233 u124 124),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6410,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,Z7217,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z4755,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1406 32),(R Z5428 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2658,Z6564,Z2658,Z2658⟩,⟨Z3615,Z7430,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R (R Z7728 u30 30) u94 94),(R u65 Z34 65)⟩,⟨Z913,(R Z4923 u76 76),Z913,Z913⟩,⟨(R u38 Z1929 38),Z5970,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2943 113),(R (R Z6807 u30 30) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4176 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1080 24),(R (R Z5098 u87 87) u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u106 Z2172 106),(R Z6144 u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3203 u30 30),(R Z7020 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z455,(R Z4456 u112 112),Z455,Z455⟩,⟨Z1302,(R Z5305 u124 124),Z1302,Z1302⟩,⟨(R u49 Z2516 49),Z6458,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3413,(R (R Z7246 u30 30) u94 94),Z3413,Z3413⟩⟩,⟨⟨Z719,Z4785,Z719,Z719⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5499 u87 87) u112 112),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2733 113),Z6598,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3679,(R (R Z7584 u30 30) u94 94),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u87 87),Z7768,(R u65 Z67 65)⟩,⟨Z967,(R (R Z4950 u76 76) u124 124),Z967,Z967⟩,⟨(R u38 Z1945 38),Z6014,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u106 Z3001 106),(R Z6841 u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z296 u102 102),Z4257,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1132 24),Z5184,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2302,Z6199,Z2302,Z2302⟩,⟨(R u63 Z3238 63),(R (R Z7107 u30 30) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4678 u107 107) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1336 u94 94),(R (R Z5325 u87 87) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2540 113),(R (R Z6503 u30 30) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z7277 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),(R Z4810 u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5575 u107 107) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2788,(R Z6638 u104 104),Z2788,Z2788⟩,⟨Z3724,(R (R (R Z7636 u30 30) u94 94) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4052 u76 76),(R (R Z7831 u104 104) u116 116),(R u65 Z127 65)⟩,⟨Z984,(R (R Z4989 u76 76) u124 124),Z984,Z984⟩,⟨(R Z2028 u104 104),(R (R Z6060 u30 30) u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3086,Z6913,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),(R Z4308 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5207,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u38 Z2350 38),(R (R Z6252 u30 30) u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3260 127),(R Z7130 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R Z4734 u76 76),Z618,Z618⟩,⟨Z1381,(R Z5395 u124 124),Z1381,Z1381⟩,⟨(R u113 Z2576 113),(R (R Z6531 u30 30) u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3547,(R (R (R Z7346 u30 30) u94 94) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z762 15),Z4837,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R Z5650 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2820 63),(R Z6691 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3774,(R (R Z7670 u104 104) u116 116),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R (R Z7704 u30 30) u94 94),(R u65 Z21 65)⟩,⟨Z887,Z4902,Z887,Z887⟩,⟨Z1911,(R (R Z5869 u112 112) u124 124),Z1911,Z1911⟩,⟨(R (R Z2909 u88 88) u104 104),Z6751,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z4123,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1049,Z5070,Z1049,Z1049⟩,⟨(R u106 Z2116 106),Z6110,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3166 127),(R (R Z6991 u30 30) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4392,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1282,(R Z5245 u124 124),Z1282,Z1282⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6424 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,Z7228,Z3324,Z3324⟩⟩,⟨⟨(R Z692 u30 30),(R Z4766 u124 124),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u32 Z1412 32),(R (R Z5441 u87 87) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2670 u36 36),Z6572,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3620,(R (R (R Z7437 u30 30) u94 94) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3902,(R (R Z7732 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z922,(R Z4934 u76 76),Z922,Z922⟩,⟨(R u38 Z1933 38),(R (R Z5986 u30 30) u94 94),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2958 113),Z6819,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4184 u124 124),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1089 24),Z5110,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6156,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3215,(R Z7034 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z471,Z4496,Z471,Z471⟩,⟨(R Z1311 u30 30),(R Z5309 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u113 Z2527 113),Z6472,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,Z7253,Z3432,Z3432⟩⟩,⟨⟨(R Z723 u94 94),(R Z4793 u107 107),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1492,(R (R (R Z5504 u87 87) u112 112) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2744 113),Z6614,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,Z7589,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R Z7780 u104 104),(R u65 Z71 65)⟩,⟨Z972,(R (R Z4958 u76 76) u87 87),Z972,Z972⟩,⟨Z1983,Z6023,Z1983,Z1983⟩,⟨(R u106 Z3011 106),(R Z6867 u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z300,Z4266,Z300,Z300⟩,⟨(R Z1155 u31 31),(R (R Z5188 u112 112) u124 124),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2319,(R Z6206 u104 104),Z2319,Z2319⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7111 u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4692 u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1340 u94 94),Z5335,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u49 Z2544 49),(R (R Z6510 u30 30) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,(R Z7291 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),Z4814,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5581 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2797,(R Z6648 u104 104),Z2797,Z2797⟩,⟨Z3756,(R (R Z7642 u30 30) u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4062 u76 76) u87 87),Z139,Z139⟩,⟨(R u24 Z988 24),(R Z5033 u76 76),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z2034 38),Z6072,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3097 u44 44),(R (R Z6935 u30 30) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4322 u87 87),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1235,(R Z5214 u87 87),Z1235,Z1235⟩,⟨(R u38 Z2357 38),(R (R Z6306 u30 30) u94 94),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3265 63),(R (R Z7155 u104 104) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4738 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1390,(R Z5408 u112 112),Z1390,Z1390⟩,⟨(R u49 Z2595 49),Z6539,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3566,(R (R Z7352 u30 30) u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4847 u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u100 Z1801 100),(R Z5704 u112 112),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z2834 127),Z6696,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3799,Z7683,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R (R Z7710 u30 30) u94 94),(R u65 Z25 65)⟩,⟨Z902,(R (R Z4906 u76 76) u87 87),Z902,Z902⟩,⟨(R Z1919 u102 102),Z5887,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6757 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4134,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1070 u87 87),Z5080,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z6126 u30 30) u94 94),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3183,(R Z6998 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z437 65),(R Z4408 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R Z5256 u124 124),Z1287,Z1287⟩,⟨(R Z2477 u44 44),Z6442,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,Z7236,Z3328,Z3328⟩⟩,⟨⟨(R Z696 u30 30),Z4770,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z5452 u87 87) u124 124),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨Z2700,Z6579,Z2700,Z2700⟩,⟨Z3639,(R (R Z7443 u30 30) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3954,Z7746,(R u1 Z42 1)⟩,⟨Z941,(R Z4938 u76 76),Z941,Z941⟩,⟨(R u38 Z1937 38),Z5992,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2972,(R (R Z6829 u30 30) u94 94),Z2972,Z2972⟩⟩,⟨⟨Z276,Z4206,Z276,Z276⟩,⟨Z1112,Z5114,Z1112,Z1112⟩,⟨(R u106 Z2181 106),Z6166,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3226 u94 94),Z7043,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4508 u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1322,(R Z5313 u87 87),Z1322,Z1322⟩,⟨(R u113 Z2531 113),Z6490,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R Z7258 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),(R Z4797 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1496 u94 94),(R (R Z5508 u87 87) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2757,(R Z6620 u116 116),Z2757,Z2757⟩,⟨Z3697,(R Z7612 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4034 u112 112),(R Z7801 u104 104),(R u1 Z92 1)⟩,⟨(R u24 Z976 24),(R (R (R Z4964 u76 76) u87 87) u124 124),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2001,Z6031,Z2001,Z2001⟩,⟨(R u63 Z3024 63),(R (R Z6890 u30 30) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4297 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5193 u87 87),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2330,Z6218,Z2330,Z2330⟩,⟨(R u127 Z3251 127),(R (R Z7118 u30 30) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z576,(R Z4710 u112 112),Z576,Z576⟩,⟨(R Z1363 u31 31),Z5339,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u49 Z2548 49),(R (R Z6519 u30 30) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R (R Z7332 u30 30) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z753 79),(R Z4824 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5585,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2803 u102 102),Z6659,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3761,Z7648,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z158,(R Z4074 u76 76),Z158,Z158⟩,⟨Z999,(R (R Z5047 u76 76) u112 112),Z999,Z999⟩,⟨(R u38 Z2045 38),Z6086,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3128 63),Z6974,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z375,(R Z4349 u87 87),Z375,Z375⟩,⟨Z1259,(R Z5221 u87 87),Z1259,Z1259⟩,⟨Z2364,Z6320,Z2364,Z2364⟩,⟨(R u63 Z3269 63),(R (R Z7177 u30 30) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4747 u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1395 32),(R Z5412 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u49 Z2610 49),Z6546,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3578,(R Z7374 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4882,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u100 Z1848 100),(R Z5835 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2849 127),Z6710,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3823,(R (R Z7689 u30 30) u94 94),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3848,(R (R Z7696 u30 30) u94 94),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4895,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1873 38),(R (R Z5859 u107 107) u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2871,Z6731,Z2871,Z2871⟩⟩,⟨⟨(R u100 Z177 100),(R Z4104 u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5054 u76 76) u124 124),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2095,Z6094,Z2095,Z2095⟩,⟨(R u127 Z3152 127),(R (R Z6982 u30 30) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4358 u87 87),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1267,Z5230,Z1267,Z1267⟩,⟨(R u106 Z2393 106),Z6402,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7191 u30 30) u94 94),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4752,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1401 32),(R Z5417 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2636 113),(R Z6560 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,(R (R Z7423 u30 30) u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R (R (R Z7717 u30 30) u94 94) u104 104),(R u65 Z30 65)⟩,⟨Z907,(R Z4920 u76 76),Z907,Z907⟩,⟨(R u38 Z1926 38),Z5960,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2930 49),(R (R Z6768 u30 30) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4160,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1076,Z5087,Z1076,Z1076⟩,⟨(R u106 Z2169 106),Z6139,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3200 u30 30),Z7014,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),Z4422,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1296,(R Z5300 u107 107),Z1296,Z1296⟩,⟨(R u49 Z2512 49),(R (R Z6452 u30 30) u94 94),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3395,(R (R Z7242 u30 30) u94 94),Z3395,Z3395⟩⟩,⟨⟨Z712,(R Z4782 u124 124),Z712,Z712⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5487 u87 87),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2727 113),Z6594,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3649,(R (R Z7578 u30 30) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,Z7764,(R u65 Z63 65)⟩,⟨(R Z964 u87 87),(R Z4947 u76 76),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u38 Z1942 38),Z6006,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2991 u42 42),(R (R (R Z6836 u30 30) u94 94) u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z290,Z4250,Z290,Z290⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5179 u107 107) u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2214 u44 44),(R (R Z6192 u30 30) u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3233 63),(R (R Z7096 u30 30) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4644 u124 124),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1330,(R Z5322 u87 87),Z1330,Z1330⟩,⟨(R u113 Z2536 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,(R Z7274 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4805 u87 87),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5563,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨Z2775,Z6628,Z2775,Z2775⟩,⟨Z3718,(R (R Z7633 u30 30) u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4044 u124 124),(R Z7828 u104 104),(R u65 Z117 65)⟩,⟨(R u24 Z981 24),(R (R Z4977 u76 76) u124 124),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2024 u104 104),Z6054,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6907,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4302,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5204 u112 112),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2345,Z6228,Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R (R (R Z7125 u30 30) u94 94) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4730 u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1371,Z5360,Z1371,Z1371⟩,⟨(R u113 Z2573 113),(R (R Z6527 u30 30) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3519,(R (R Z7343 u30 30) u94 94),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z759 15),(R Z4834 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1783,(R Z5647 u112 112),Z1783,Z1783⟩,⟨(R u63 Z2811 63),Z6670,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3767,Z7663,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R (R Z7701 u30 30) u94 94),(R u1 Z18 1)⟩,⟨Z864,(R (R Z4899 u112 112) u124 124),Z864,Z864⟩,⟨Z1885,(R Z5865 u112 112),Z1885,Z1885⟩,⟨(R (R Z2906 u104 104) u116 116),Z6738,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4120 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1025,(R Z5067 u107 107),Z1025,Z1025⟩,⟨(R Z2107 u42 42),Z6102,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3163 127),(R (R Z6988 u30 30) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,(R Z4366 u87 87),Z406,Z406⟩,⟨Z1274,Z5234,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6414,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R Z7220 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),Z4760,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1407 32),(R (R Z5429 u87 87) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2665,Z6566,Z2665,Z2665⟩,⟨Z3616,(R (R Z7434 u30 30) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3885,(R (R Z7729 u30 30) u94 94),Z35⟩,⟨Z914,(R Z4924 u76 76),Z914,Z914⟩,⟨(R u38 Z1930 38),Z5978,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2947 113),Z6808,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,Z4178,Z244,Z244⟩,⟨Z1082,(R Z5099 u87 87),Z1082,Z1082⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6147,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3208,(R Z7021 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z459,(R Z4464 u124 124),Z459,Z459⟩,⟨Z1303,Z5306,Z1303,Z1303⟩,⟨(R u49 Z2524 49),Z6462,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R (R Z7247 u30 30) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R Z720 u94 94),Z4786,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z5501 u87 87) u124 124),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2738 113),(R Z6602 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3680,(R (R (R Z7585 u30 30) u94 94) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3992 u87 87),(R Z7769 u104 104),(R u65 Z68 65)⟩,⟨(R Z969 u87 87),(R Z4951 u76 76),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1950 38),(R Z6018 u116 116),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u106 Z3008 106),Z6844,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z297 u102 102),Z4258,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1135 24),(R Z5185 u124 124),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2316,Z6202,Z2316,Z2316⟩,⟨(R u63 Z3239 63),Z7108,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4680 u107 107) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1337 u94 94),(R Z5326 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2541,(R (R Z6504 u30 30) u94 94),Z2541,Z2541⟩,⟨Z3488,Z7288,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4811 u87 87) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5577 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2790,(R (R Z6642 u104 104) u116 116),Z2790,Z2790⟩,⟨Z3733,(R (R Z7639 u30 30) u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4056 u76 76),(R Z7832 u104 104),(R u65 Z128 65)⟩,⟨Z985,(R (R Z4998 u76 76) u112 112),Z985,Z985⟩,⟨Z2029,Z6067,Z2029,Z2029⟩,⟨(R Z3094 u44 44),(R Z6914 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z349 u87 87),Z4310,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5208 u87 87),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2351,Z6288,Z2351,Z2351⟩,⟨(R u127 Z3261 127),Z7136,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4735 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1382,Z5396,Z1382,Z1382⟩,⟨(R u113 Z2577 113),(R (R Z6532 u30 30) u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3553,(R (R Z7349 u30 30) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z763 15),(R Z4843 u107 107),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),(R (R Z5694 u107 107) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2821 63),(R Z6692 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3793,(R Z7671 u104 104),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R (R (R Z7705 u30 30) u94 94) u104 104),(R u65 Z22 65)⟩,⟨Z888,(R Z4903 u124 124),Z888,Z888⟩,⟨Z1912,(R Z5870 u112 112),Z1912,Z1912⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6752,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z201 1),Z4126,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1057,Z5072,Z1057,Z1057⟩,⟨(R u106 Z2119 106),Z6118,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3175,Z6993,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),(R Z4400 u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1283,Z5250,Z1283,Z1283⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6426,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z7231 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z693,Z4767,Z693,Z693⟩,⟨(R u32 Z1413 32),(R Z5442 u87 87),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2671 u36 36),(R Z6574 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3632,(R (R Z7440 u30 30) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3918,Z7733,(R u1 Z39 1)⟩,⟨Z935,(R (R Z4935 u76 76) u124 124),Z935,Z935⟩,⟨(R u38 Z1934 38),(R (R Z5987 u30 30) u94 94),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2961,(R Z6822 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z265 38),Z4188,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u24 Z1092 24),(R Z5111 u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6158 u116 116),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3217,Z7036,Z3217,Z3217⟩⟩,⟨⟨(R Z483 u42 42),(R Z4500 u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1316,(R Z5310 u124 124),Z1316,Z1316⟩,⟨(R u113 Z2528 113),Z6478,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R Z7254 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z726 15),Z4794,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1493,(R (R Z5505 u87 87) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2745 113),Z6616,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3689,(R Z7590 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,Z4020,(R Z7781 u104 104),Z88⟩,⟨Z973,(R (R Z4961 u76 76) u87 87),Z973,Z973⟩,⟨Z1984,Z6024,Z1984,Z1984⟩,⟨(R Z3013 u124 124),(R Z6868 u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4282,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5189 u112 112),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2321,(R Z6208 u104 104),Z2321,Z2321⟩,⟨(R u127 Z3248 127),Z7114,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4696 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1341,(R Z5336 u112 112),Z1341,Z1341⟩,⟨(R u49 Z2545 49),(R (R Z6511 u30 30) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,(R (R Z7296 u30 30) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),Z4818,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5582 u112 112) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2800 u102 102),(R Z6650 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3758,Z7643,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4064 u76 76) u87 87),Z141,Z141⟩,⟨(R u24 Z989 24),(R (R Z5034 u76 76) u124 124),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2039,(R Z6074 u104 104),Z2039,Z2039⟩,⟨Z3124,(R Z6939 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u24 Z365 24),(R Z4338 u87 87),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1236,(R (R Z5218 u87 87) u112 112),Z1236,Z1236⟩,⟨Z2358,(R (R Z6308 u30 30) u94 94),Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R Z7156 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4739 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1392,Z5409,Z1392,Z1392⟩,⟨(R u49 Z2597 49),Z6540,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3572,Z7354,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z767 15),(R Z4879 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1810,(R (R Z5824 u107 107) u112 112),Z1810,Z1810⟩,⟨(R u127 Z2837 127),(R Z6702 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3800,Z7684,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R (R Z7711 u30 30) u94 94),(R u65 Z26 65)⟩,⟨Z903,(R Z4907 u76 76),Z903,Z903⟩,⟨(R Z1920 u102 102),Z5947,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),Z6760,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4136,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1071 u87 87),Z5083,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z6128 u30 30) u94 94),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3188,Z6999,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z440 65),(R Z4414 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1288,(R Z5288 u112 112),Z1288,Z1288⟩,⟨Z2478,Z6444,Z2478,Z2478⟩,⟨Z3351,(R (R Z7238 u30 30) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z697 u30 30),Z4772,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5483 u87 87),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u49 Z2701 49),Z6587,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3641,(R Z7465 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3958 u112 112),(R Z7750 u104 104),(R u1 Z43 1)⟩,⟨Z951,(R Z4939 u76 76),Z951,Z951⟩,⟨(R u38 Z1938 38),Z5994,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2976,(R (R Z6831 u30 30) u94 94),Z2976,Z2976⟩⟩,⟨⟨Z281,Z4234,Z281,Z281⟩,⟨Z1121,(R Z5123 u112 112),Z1121,Z1121⟩,⟨(R u106 Z2182 106),Z6174,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3227 u94 94),(R Z7046 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u106 Z495 106),Z4512,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1323,(R Z5314 u87 87),Z1323,Z1323⟩,⟨(R u113 Z2532 113),Z6492,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3454,(R Z7265 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z732 15),Z4798,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1497 u94 94),Z5518,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u38 Z2761 38),Z6622,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3699,(R (R Z7615 u104 104) u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4036 u112 112),(R Z7802 u104 104),(R u1 Z101 1)⟩,⟨(R u24 Z977 24),(R (R Z4965 u76 76) u87 87),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2002,Z6032,Z2002,Z2002⟩,⟨(R u63 Z3025 63),(R Z6894 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4298 u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5194,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2338,Z6219,Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R (R Z7119 u30 30) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z579,(R Z4712 u112 112),Z579,Z579⟩,⟨(R Z1364 u31 31),(R Z5346 u107 107),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2549 49),(R (R Z6520 u30 30) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3501,Z7333,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z754 79),Z4825,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5586 u124 124),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R Z2804 u102 102),Z6660,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3762,(R Z7649 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4076 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1004,(R Z5050 u76 76),Z1004,Z1004⟩,⟨(R u38 Z2046 38),Z6087,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3136 63),(R Z6975 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z380,(R Z4350 u87 87),Z380,Z380⟩,⟨Z1260,Z5222,Z1260,Z1260⟩,⟨(R u38 Z2368 38),Z6327,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3270 63),Z7178,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4748 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1397,(R (R Z5413 u112 112) u124 124),Z1397,Z1397⟩,⟨(R u113 Z2632 113),Z6555,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3579,(R Z7379 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4890 u107 107) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5836,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2855 u87 87),Z6712,(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3830,(R (R (R Z7690 u30 30) u94 94) u104 104),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3849,(R (R Z7697 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4896 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1874 38),(R (R Z5860 u107 107) u124 124),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u24 Z2872 24),Z6735,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z179,(R (R Z4108 u76 76) u112 112),Z179,Z179⟩,⟨(R (R Z1021 u88 88) u116 116),Z5057,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2096,Z6095,Z2096,Z2096⟩,⟨(R u127 Z3153 127),(R (R Z6983 u30 30) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4360 u87 87),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1268,(R Z5231 u112 112),Z1268,Z1268⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6406 u30 30) u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7195 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4753 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1404,(R Z5418 u87 87),Z1404,Z1404⟩,⟨(R Z2645 u116 116),Z6562,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3613,Z7424,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R (R (R Z7720 u30 30) u94 94) u116 116),(R u65 Z31 65)⟩,⟨Z908,(R Z4921 u76 76),Z908,Z908⟩,⟨(R u38 Z1927 38),Z5962,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2932 49),(R Z6776 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4168 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1077 24),(R Z5089 u87 87),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u106 Z2170 106),Z6140,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3201 u30 30),(R Z7018 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4448 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1297,(R Z5303 u112 112),Z1297,Z1297⟩,⟨(R u49 Z2514 49),Z6454,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,(R (R Z7244 u30 30) u94 94),Z3397,Z3397⟩⟩,⟨⟨Z715,Z4783,Z715,Z715⟩,⟨Z1447,(R (R (R Z5495 u87 87) u107 107) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2731 113),Z6595,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3651,(R (R Z7580 u30 30) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R Z7766 u116 116),(R u65 Z64 65)⟩,⟨(R Z965 u87 87),(R (R Z4948 u76 76) u112 112),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u38 Z1943 38),Z6007,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u106 Z2997 106),(R (R Z6837 u30 30) u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z294,Z4252,Z294,Z294⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5180 u107 107),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2295,Z6194,Z2295,Z2295⟩,⟨(R u63 Z3235 63),Z7097,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4648,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1334,(R (R Z5323 u87 87) u112 112),Z1334,Z1334⟩,⟨(R u113 Z2537 113),(R (R Z6499 u30 30) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R (R Z7275 u104 104) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4807 u87 87) u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R Z5564 u124 124),Z1659,Z1659⟩,⟨Z2781,(R Z6630 u104 104),Z2781,Z2781⟩,⟨Z3719,(R (R Z7634 u30 30) u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R Z7829 u104 104),(R u65 Z118 65)⟩,⟨(R u24 Z982 24),(R (R Z4987 u76 76) u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2025 u104 104),(R (R Z6058 u30 30) u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3073,Z6909,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z335 79),Z4303,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5205,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2347,Z6230,Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R (R Z7126 u30 30) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4732 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1375,(R Z5393 u112 112),Z1375,Z1375⟩,⟨(R u113 Z2574 113),(R (R Z6528 u30 30) u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3536,(R (R Z7344 u30 30) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z760 15),Z4835,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R (R Z5648 u112 112) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2814 63),Z6672,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3771,(R Z7667 u104 104),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R (R (R Z7702 u30 30) u94 94) u116 116),(R u65 Z19 65)⟩,⟨Z885,(R Z4900 u112 112),Z885,Z885⟩,⟨Z1886,Z5867,Z1886,Z1886⟩,⟨(R (R Z2907 u88 88) u116 116),Z6747,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z188 u76 76),Z4121,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1046,Z5068,Z1046,Z1046⟩,⟨(R Z2108 u42 42),Z6103,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3164 127),(R (R (R Z6989 u30 30) u94 94) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4368 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1277,(R Z5243 u112 112),Z1277,Z1277⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6418,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3319,Z7223,Z3319,Z3319⟩⟩,⟨⟨Z671,(R Z4764 u112 112),Z671,Z671⟩,⟨Z1410,(R (R Z5439 u87 87) u112 112),Z1410,Z1410⟩,⟨(R Z2668 u36 36),Z6568,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3618,(R (R Z7435 u30 30) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R (R (R Z7730 u30 30) u94 94) u116 116),(R u1 Z36 1)⟩,⟨Z915,(R Z4929 u76 76),Z915,Z915⟩,⟨(R u38 Z1931 38),Z5980,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2953 113),Z6817,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z4180,Z247,Z247⟩,⟨Z1083,(R (R Z5100 u87 87) u124 124),Z1083,Z1083⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6154,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3211,(R Z7031 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z460,Z4466,Z460,Z460⟩,⟨Z1304,(R Z5307 u112 112),Z1304,Z1304⟩,⟨(R u113 Z2525 113),(R Z6466 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z7249,Z3418,Z3418⟩⟩,⟨⟨(R Z721 u94 94),Z4787,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1490,(R Z5502 u87 87),Z1490,Z1490⟩,⟨(R u113 Z2739 113),(R Z6604 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3682,(R (R Z7586 u30 30) u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R Z7778 u104 104),(R u65 Z69 65)⟩,⟨Z970,(R (R Z4952 u76 76) u87 87),Z970,Z970⟩,⟨Z1977,(R Z6019 u116 116),Z1977,Z1977⟩,⟨Z3009,(R Z6865 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R Z298 u102 102),Z4259,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1139 24),Z5186,(R u24 Z1139 24),(R u24 Z1139 24)⟩,⟨Z2317,Z6203,Z2317,Z2317⟩,⟨(R u63 Z3241 63),Z7109,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4684 u107 107),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1338,Z5328,Z1338,Z1338⟩,⟨(R u49 Z2542 49),(R (R (R Z6507 u30 30) u94 94) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,Z7289,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),(R Z4812 u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5579 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2792,(R (R Z6644 u104 104) u116 116),Z2792,Z2792⟩,⟨Z3735,(R (R (R Z7640 u30 30) u94 94) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4058 u76 76),(R Z7849 u116 116),(R u65 Z129 65)⟩,⟨Z986,(R (R Z5000 u76 76) u124 124),Z986,Z986⟩,⟨(R u38 Z2032 38),Z6070,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z3095 u44 44),(R (R Z6921 u30 30) u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z353,(R Z4314 u87 87),Z353,Z353⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5209 u87 87),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2352,Z6298,Z2352,Z2352⟩,⟨(R u127 Z3263 127),(R Z7145 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4736 u76 76) u87 87),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1388,(R (R Z5404 u107 107) u112 112),Z1388,Z1388⟩,⟨(R Z2593 u116 116),Z6534,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3560,(R (R (R Z7350 u30 30) u94 94) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4845 u112 112),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u100 Z1797 100),(R Z5698 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2826 63),Z6694,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,(R Z7672 u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R (R Z7708 u30 30) u94 94),(R u65 Z23 65)⟩,⟨Z889,(R Z4904 u76 76),Z889,Z889⟩,⟨Z1913,(R (R Z5871 u112 112) u124 124),Z1913,Z1913⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z6753 u30 30) u94 94),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4130 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1058,(R Z5073 u87 87),Z1058,Z1058⟩,⟨(R Z2135 u107 107),Z6122,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3177,(R Z6994 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),Z4402,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1285,(R Z5254 u112 112),Z1285,Z1285⟩,⟨(R Z2475 u44 44),Z6434,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3326,Z7234,Z3326,Z3326⟩⟩,⟨⟨(R Z694 u30 30),Z4768,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1414,(R (R Z5450 u87 87) u112 112),Z1414,Z1414⟩,⟨(R Z2672 u36 36),(R Z6576 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3633,(R (R (R Z7441 u30 30) u94 94) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3922,(R Z7741 u104 104),(R u1 Z40 1)⟩,⟨Z938,(R Z4936 u76 76),Z938,Z938⟩,⟨(R u38 Z1935 38),(R (R Z5988 u30 30) u94 94),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2965,Z6825,Z2965,Z2965⟩⟩,⟨⟨(R u38 Z267 38),Z4190,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1108,Z5112,Z1108,Z1108⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6163,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3220,Z7041,Z3220,Z3220⟩⟩,⟨⟨(R Z484 u42 42),Z4502,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1317,Z5311,Z1317,Z1317⟩,⟨(R u113 Z2529 113),(R Z6482 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,Z7255,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z727 15),(R Z4795 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1494 u94 94),(R (R Z5506 u87 87) u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2750,(R Z6618 u116 116),Z2750,Z2750⟩,⟨Z3690,(R Z7594 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4028 u107 107),(R Z7799 u104 104),(R u1 Z89 1)⟩,⟨Z974,(R (R (R Z4962 u76 76) u87 87) u112 112),Z974,Z974⟩,⟨Z1990,Z6026,Z1990,Z1990⟩,⟨(R u63 Z3019 63),(R Z6881 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4284,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1185 24),(R Z5190 u124 124),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2326,Z6210,Z2326,Z2326⟩,⟨(R u127 Z3249 127),(R Z7115 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4704 u124 124),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1343,Z5337,Z1343,Z1343⟩,⟨(R u49 Z2546 49),(R (R Z6512 u30 30) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R (R Z7321 u30 30) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),(R Z4822 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5583 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2801,(R Z6652 u104 104),Z2801,Z2801⟩,⟨Z3759,Z7644,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z146,(R Z4068 u76 76),Z146,Z146⟩,⟨Z990,(R (R (R Z5043 u76 76) u107 107) u112 112),Z990,Z990⟩,⟨Z2040,(R Z6076 u104 104),Z2040,Z2040⟩,⟨(R u63 Z3126 63),(R (R Z6971 u30 30) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4340 u87 87),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1247,(R Z5219 u87 87),Z1247,Z1247⟩,⟨(R u38 Z2362 38),Z6310,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3267 63),(R Z7157 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4743 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1393,(R Z5410 u124 124),Z1393,Z1393⟩,⟨(R u49 Z2598 49),(R Z6542 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3575,(R Z7359 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4880,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1817 u107 107),(R Z5832 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2840 127),(R Z6703 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3814,(R Z7685 u116 116),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R (R (R Z7714 u30 30) u94 94) u104 104),(R u65 Z27 65)⟩,⟨Z904,(R Z4916 u76 76),Z904,Z904⟩,⟨(R Z1922 u102 102),Z5951,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2926 49),(R Z6761 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4138,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1072 u87 87),(R Z5084 u112 112),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6130,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3194,Z7000,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z441 65),(R Z4416 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1290,Z5289,Z1290,Z1290⟩,⟨(R Z2479 u44 44),Z6446,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3352,(R (R Z7239 u30 30) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z702,Z4776,Z702,Z702⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5484 u87 87) u112 112),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2706 49),Z6588,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R Z7470 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3970,(R (R Z7751 u104 104) u116 116),(R u1 Z44 1)⟩,⟨Z952,(R Z4940 u76 76),Z952,Z952⟩,⟨(R u38 Z1939 38),Z5998,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2978,(R (R (R Z6832 u30 30) u94 94) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z284,(R Z4238 u112 112),Z284,Z284⟩,⟨(R (R Z1123 u88 88) u94 94),Z5124,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u106 Z2187 106),Z6182,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3228 u94 94),Z7056,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z502,(R Z4628 u107 107),Z502,Z502⟩,⟨Z1324,(R Z5315 u87 87),Z1324,Z1324⟩,⟨(R u113 Z2533 113),(R (R Z6494 u30 30) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z7269 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z734 15),(R Z4799 u87 87),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1499,(R Z5519 u124 124),Z1499,Z1499⟩,⟨(R u38 Z2767 38),Z6623,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3703,(R Z7617 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4038,Z7813,(R u1 Z104 1)⟩,⟨Z978,(R Z4966 u76 76),Z978,Z978⟩,⟨Z2015,Z6034,Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z6901,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4299 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5196,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2342,(R Z6222 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R (R Z7120 u30 30) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z586,(R (R Z4716 u112 112) u124 124),Z586,Z586⟩,⟨(R Z1366 u31 31),(R Z5348 u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2550 49),(R (R (R Z6522 u30 30) u94 94) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,(R Z7336 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z755 79),Z4826,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z5639 u107 107) u112 112),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R Z2805 u102 102),(R Z6663 u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3763,Z7650,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4092 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1010,(R (R Z5051 u76 76) u112 112),Z1010,Z1010⟩,⟨Z2050,Z6088,Z2050,Z2050⟩,⟨(R u63 Z3138 63),Z6978,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z390,(R Z4352 u87 87),Z390,Z390⟩,⟨Z1262,Z5223,Z1262,Z1262⟩,⟨(R u106 Z2380 106),Z6342,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7180,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4749 u76 76) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1398,(R Z5414 u112 112),Z1398,Z1398⟩,⟨(R u113 Z2633 113),Z6556,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R (R Z7380 u104 104) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4891 u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5853 u107 107) u112 112),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2859,Z6719,Z2859,Z2859⟩,⟨Z3842,(R (R Z7693 u30 30) u94 94),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R (R (R Z7698 u30 30) u94 94) u104 104),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4897,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1875 38),(R Z5863 u112 112),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u24 Z2875 24),Z6736,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4116 u76 76) u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5058 u87 87),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2099,Z6096,Z2099,Z2099⟩,⟨(R u127 Z3154 127),(R (R Z6984 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4362 u87 87) u124 124),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1271,Z5232,Z1271,Z1271⟩,⟨Z2401,(R (R Z6408 u30 30) u94 94),Z2401,Z2401⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7216 u30 30) u94 94),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4754,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1405 32),(R (R Z5427 u87 87) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2656,Z6563,Z2656,Z2656⟩,⟨Z3614,(R Z7427 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R (R (R Z7727 u30 30) u94 94) u116 116),(R u65 Z32 65)⟩,⟨Z911,(R (R Z4922 u76 76) u87 87),Z911,Z911⟩,⟨(R u38 Z1928 38),Z5963,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2940 113),(R (R Z6782 u30 30) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4172,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1079 24),(R Z5094 u87 87),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u106 Z2171 106),(R Z6142 u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3202 u30 30),(R (R Z7019 u104 104) u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4452,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1298,Z5304,Z1298,Z1298⟩,⟨(R u49 Z2515 49),Z6456,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R (R (R Z7245 u30 30) u94 94) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z718 u94 94),(R Z4784 u87 87),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1464,(R (R Z5496 u87 87) u107 107),Z1464,Z1464⟩,⟨(R u113 Z2732 113),Z6596,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3672,(R (R (R Z7581 u30 30) u94 94) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R Z7767 u116 116),(R u65 Z66 65)⟩,⟨(R Z966 u87 87),(R Z4949 u76 76),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u38 Z1944 38),Z6008,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2998,(R (R Z6838 u30 30) u94 94),Z2998,Z2998⟩⟩,⟨⟨(R Z295 u102 102),(R Z4254 u87 87),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1130 24),(R Z5183 u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2300,Z6198,Z2300,Z2300⟩,⟨(R u63 Z3237 63),(R Z7100 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z512,(R Z4676 u107 107),Z512,Z512⟩,⟨(R Z1335 u94 94),(R Z5324 u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2538 113),(R (R Z6500 u30 30) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R Z7276 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4809 u87 87) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5574 u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2783,(R Z6632 u104 104),Z2783,Z2783⟩,⟨Z3722,(R (R Z7635 u30 30) u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4050 u76 76),(R (R Z7830 u104 104) u116 116),(R u65 Z126 65)⟩,⟨(R u24 Z983 24),(R Z4988 u76 76),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2027 u104 104),(R (R Z6059 u30 30) u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3082,(R Z6910 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z341 79),(R Z4306 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1198 24),(R Z5206 u124 124),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2348,(R (R Z6250 u30 30) u94 94),Z2348,Z2348⟩,⟨(R u127 Z3258 127),(R (R Z7127 u30 30) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4733 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1376,Z5394,Z1376,Z1376⟩,⟨(R u113 Z2575 113),(R (R Z6530 u30 30) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3540,(R (R Z7345 u30 30) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4836 u124 124),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1787 u36 36),(R Z5649 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2815 63),(R Z6690 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3773,(R Z7669 u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R (R Z7703 u30 30) u94 94),(R u65 Z20 65)⟩,⟨Z886,(R Z4901 u124 124),Z886,Z886⟩,⟨Z1891,(R Z5868 u124 124),Z1891,Z1891⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6748,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z194,Z4122,Z194,Z194⟩,⟨Z1048,(R Z5069 u112 112),Z1048,Z1048⟩,⟨(R u106 Z2115 106),Z6108,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3165 127),(R (R Z6990 u30 30) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4374,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1280,Z5244,Z1280,Z1280⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6420,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R (R Z7227 u30 30) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z689,Z4765,Z689,Z689⟩,⟨(R u32 Z1411 32),(R Z5440 u87 87),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2669,Z6570,Z2669,Z2669⟩,⟨Z3619,(R (R Z7436 u30 30) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3894,(R (R (R Z7731 u30 30) u94 94) u116 116),(R u1 Z37 1)⟩,⟨Z917,(R (R Z4933 u76 76) u112 112),Z917,Z917⟩,⟨(R u38 Z1932 38),Z5982,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2956 113),(R (R Z6818 u30 30) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4182 u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1088 24),(R Z5101 u87 87),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6155,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3214,Z7032,Z3214,Z3214⟩⟩,⟨⟨Z470,Z4468,Z470,Z470⟩,⟨Z1308,(R (R Z5308 u112 112) u124 124),Z1308,Z1308⟩,⟨(R u113 Z2526 113),Z6470,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R Z7250 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z722 u94 94),Z4791,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1491,(R (R Z5503 u87 87) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2743 113),Z6608,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3684,(R (R Z7587 u30 30) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3996,(R (R Z7779 u104 104) u116 116),(R u65 Z70 65)⟩,⟨(R u24 Z971 24),(R (R Z4954 u76 76) u87 87),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1978,Z6022,Z1978,Z1978⟩,⟨(R u106 Z3010 106),(R (R Z6866 u104 104) u116 116),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z299 u102 102),Z4262,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1148,(R Z5187 u112 112),Z1148,Z1148⟩,⟨Z2318,Z6204,Z2318,Z2318⟩,⟨(R u63 Z3242 63),Z7110,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4688 u107 107) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1339 u94 94),(R Z5334 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u49 Z2543 49),(R (R (R Z6508 u30 30) u94 94) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,(R Z7290 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),Z4813,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5580,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2794,(R Z6646 u104 104),Z2794,Z2794⟩,⟨Z3739,(R (R Z7641 u30 30) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4060 u76 76),(R Z7852 u116 116),(R u65 Z130 65)⟩,⟨(R u24 Z987 24),(R (R Z5032 u76 76) u112 112),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z2033 38),Z6071,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3096 u44 44),(R Z6929 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4316 u87 87),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1205 24),(R Z5210 u87 87),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u38 Z2356 38),Z6302,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3264,(R Z7154 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),(R Z4737 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1389,(R Z5405 u107 107),Z1389,Z1389⟩,⟨Z2594,Z6538,Z2594,Z2594⟩,⟨Z3561,(R (R Z7351 u30 30) u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z765 15),Z4846,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1798 100),(R (R Z5703 u112 112) u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2829,Z6695,Z2829,Z2829⟩,⟨Z3797,(R Z7682 u116 116),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R (R (R Z7709 u30 30) u94 94) u116 116),(R u65 Z24 65)⟩,⟨Z901,(R Z4905 u76 76),Z901,Z901⟩,⟨(R Z1918 u102 102),(R Z5872 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,Z6754,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),(R Z4132 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1069,Z5074,Z1069,Z1069⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6124,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3182,Z6997,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z434 65),Z4404,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1286,Z5255,Z1286,Z1286⟩,⟨(R Z2476 u44 44),(R Z6438 u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3327,(R Z7235 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z695 u30 30),(R Z4769 u87 87),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1422,(R Z5451 u87 87),Z1422,Z1422⟩,⟨(R Z2673 u36 36),Z6578,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3637,(R (R Z7442 u30 30) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3950 u107 107),Z7744,(R u1 Z41 1)⟩,⟨Z940,(R (R Z4937 u76 76) u87 87),Z940,Z940⟩,⟨(R u38 Z1936 38),Z5990,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2966,(R Z6826 u116 116),Z2966,Z2966⟩⟩,⟨⟨Z275,(R Z4194 u87 87),Z275,Z275⟩,⟨Z1109,(R Z5113 u124 124),Z1109,Z1109⟩,⟨(R u106 Z2180 106),Z6164,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3225 u94 94),(R (R Z7042 u30 30) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z491,(R Z4506 u124 124),Z491,Z491⟩,⟨Z1318,(R Z5312 u124 124),Z1318,Z1318⟩,⟨(R u113 Z2530 113),Z6486,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,Z7256,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z730 15),Z4796,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1495 u94 94),(R Z5507 u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2753,(R Z6619 u116 116),Z2753,Z2753⟩,⟨Z3691,Z7596,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R (R Z7800 u104 104) u116 116),(R u1 Z91 1)⟩,⟨(R u24 Z975 24),(R (R Z4963 u76 76) u87 87),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1996,Z6028,Z1996,Z1996⟩,⟨(R u63 Z3023 63),Z6889,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4294,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1186 24),Z5191,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2329,Z6211,Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z7116,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z567,Z4708,Z567,Z567⟩,⟨Z1355,(R Z5338 u124 124),Z1355,Z1355⟩,⟨(R u49 Z2547 49),(R (R Z6518 u30 30) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,Z7322,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),Z4823,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,(R Z5584 u124 124),Z1712,Z1712⟩,⟨(R Z2802 u102 102),Z6658,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3760,(R Z7645 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z152,(R Z4072 u76 76),Z152,Z152⟩,⟨Z998,(R (R Z5044 u76 76) u107 107),Z998,Z998⟩,⟨(R u38 Z2044 38),Z6079,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3127 63),Z6972,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4348 u87 87) u107 107),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1254,(R (R Z5220 u87 87) u124 124),Z1254,Z1254⟩,⟨(R u38 Z2363 38),Z6314,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7176,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4746 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1394,Z5411,Z1394,Z1394⟩,⟨(R u49 Z2606 49),(R Z6544 u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3577,(R Z7363 u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z786 79),(R Z4881 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5833 u112 112) u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2846 127),(R Z6704 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3820,(R (R Z7688 u30 30) u94 94),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R (R (R (R Z7715 u30 30) u94 94) u104 104) u116 116),(R u65 Z28 65)⟩,⟨Z905,(R (R Z4917 u76 76) u112 112),Z905,Z905⟩,⟨Z1923,Z5955,Z1923,Z1923⟩,⟨(R u49 Z2927 49),Z6763,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4140,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1074,Z5085,Z1074,Z1074⟩,⟨(R u106 Z2167 106),Z6132,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3198,(R Z7009 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z446 65),Z4418,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1291,(R Z5290 u124 124),Z1291,Z1291⟩,⟨(R u49 Z2509 49),(R (R Z6450 u30 30) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R (R Z7240 u30 30) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z706,(R Z4780 u112 112),Z706,Z706⟩,⟨(R (R Z1444 u76 76) u124 124),(R Z5485 u87 87),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u49 Z2707 49),(R Z6590 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R (R Z7567 u30 30) u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u76 76),(R Z7752 u104 104),(R u1 Z45 1)⟩,⟨Z953,(R Z4944 u76 76),Z953,Z953⟩,⟨(R u38 Z1940 38),Z6000,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2989 u42 42),(R (R Z6833 u30 30) u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z285,(R Z4240 u112 112),Z285,Z285⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5168 u112 112),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2204,Z6186,Z2204,Z2204⟩,⟨(R Z3229 u94 94),(R (R Z7057 u30 30) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u106 Z503 106),Z4632,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1328,(R Z5319 u87 87),Z1328,Z1328⟩,⟨(R u113 Z2534 113),(R (R Z6495 u30 30) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,Z7270,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z735 15),(R Z4800 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5530 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2770 38),Z6624,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3706,Z7621,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R Z7819 u104 104),(R u65 Z115 65)⟩,⟨Z979,(R (R Z4975 u76 76) u112 112),Z979,Z979⟩,⟨Z2016,Z6035,Z2016,Z2016⟩,⟨(R u127 Z3057 127),Z6905,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4300 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1192 24),Z5200,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2343,(R Z6223 u116 116),Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R (R (R Z7121 u30 30) u94 94) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4720 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1369,(R Z5350 u124 124),Z1369,Z1369⟩,⟨(R u49 Z2551 49),(R (R (R Z6523 u30 30) u94 94) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3506,Z7339,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z757 79),Z4830,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R Z5640 u107 107),Z1765,Z1765⟩,⟨Z2806,Z6667,Z2806,Z2806⟩,⟨Z3764,(R Z7653 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4098 u76 76) u107 107),Z173,Z173⟩,⟨(R Z1017 u88 88),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2055 u36 36),(R Z6091 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3140 63),(R Z6979 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4354 u87 87) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1264,Z5227,Z1264,Z1264⟩,⟨(R u106 Z2381 106),Z6344,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3272 63),(R Z7181 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4750 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1399 32),(R Z5415 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2634 113),(R Z6558 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,(R (R Z7412 u30 30) u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4893 u107 107),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5857 u107 107) u112 112),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2860,(R (R Z6720 u30 30) u94 94),Z2860,Z2860⟩,⟨Z3843,(R (R (R Z7694 u30 30) u94 94) u116 116),Z3843,Z3843⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32116 ok32116)
