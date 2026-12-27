import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s33562 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359023) (lf 90119) (lf 90119)) (node (lf 51131384569869) (lf 7895909104260166680592) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 9150666023434607001652) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 97867943788586) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370117) (lf 3539297) (lf 110511187370117) (lf 110511187370117)) (node (lf 1368103) (lf 819738698689380376) (lf 1368103) (lf 1368103)) (node (lf 13490503876) (lf 1117010363654537302) (lf 13490503876) (lf 13490503876)) (node (lf 16175194343) (lf 14764703824) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 107212584615960) (lf 13892706443) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 783712100156801052) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998018190) (lf 76974940848136) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2039929) (lf 103359999246396) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 927848737702264884) (lf 10268893331) (lf 10268893331)) (node (lf 8120639543) (lf 900819985864507436) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882121) (lf 9396092940) (lf 66526426882121) (lf 66526426882121)) (lf 1056893))) (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 103914386137229) (lf 9150368766067990708240) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369576645) (lf 900822188377571386) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 111062620389426) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3277173) (lf 10403029131) (lf 10403029131)) (node (lf 7046897703) (lf 9150368770466037219352) (lf 7046897703) (lf 7046897703)) (node (lf 129206509478091) (lf 14966489108) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974511) (lf 828753596807315494) (lf 1974511) (lf 1974511))) (node (node (lf 10805715081) (lf 89620399226904) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864371) (lf 7527082315773431414812) (lf 64325255864371) (lf 64325255864371)) (node (lf 101553901283135817486237712) (lf 101164197019656) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905775554745) (lf 111057654382666) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759285257) (lf 107214598537270) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116994424628740248) (lf 1080977167783411756) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 121510733439179) (lf 8117414146134136815628) (lf 121510733439179) (lf 121510733439179)) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 516119) (lf 8855337954478412857360) (lf 516119) (lf 516119)) (node (lf 118210990497927) (lf 927851482723237960) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121098345) (lf 134152767569976) (lf 8121098345) (lf 8121098345))) (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053944579064422562) (lf 9150404799263056248856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 14966997074) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056519836713138) (lf 97862441107506) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 900805695703154716) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443400341) (lf 828737105206640648) (lf 16443400341) (lf 16443400341)) (lf 16846315707)) (node (node (lf 101715631349897) (lf 1117002671837872200) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126003273486450858) (lf 9150485876150976970798) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718605901) (lf 9932767252) (lf 68725718605901) (lf 68725718605901)) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 2214797329) (lf 9150666003643397701648) (lf 2214797329) (lf 2214797329)) (node (lf 44535120453641) (lf 8043744298613848326220) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 134153572876356) (lf 15772246187) (lf 15772246187))) (node (node (lf 7526974222789667537028) (lf 810737552788455440) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452175) (lf 8043699234030272217112) (lf 11745452175) (lf 11745452175)) (node (lf 13758931085) (lf 1004418178912763974) (lf 13758931085) (lf 13758931085)) (node (lf 2023543) (lf 101162049798200) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 819750800632234030) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669491) (lf 1080949680798302236) (lf 135802102669491) (lf 135802102669491)) (node (lf 47834326425623) (lf 990866691792273416) (lf 47834326425623) (lf 47834326425623)) (lf 974959)) (node (node (lf 12550643867) (lf 131954482577520) (lf 12550643867) (lf 12550643867)) (node (lf 12685107381) (lf 9150422829054728552500) (lf 12685107381) (lf 12685107381)) (node (lf 1585337443753328720) (lf 81369766690836) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3490079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 702640715028725776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 7600959378354602573878) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 108863060230186) (lf 1990891) (lf 1990891))) (node (node (lf 900799099506311300) (lf 3178857) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691307015) (lf 927825091356885016) (lf 3691307015) (lf 3691307015)) (node (lf 13490503816) (lf 1826879) (lf 13490503816) (lf 13490503816)) (node (lf 16040943791) (lf 14093713490) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 837759151089598488) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133602945179827) (lf 900805692213264412) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434569) (lf 7231754255613330292744) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926621122649) (lf 990895278289256508) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12282159251) (lf 1116991674574110772) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119897) (lf 918836583665713196) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973286937) (lf 6936723446222775697420) (lf 5973286937) (lf 5973286937)) (lf 17249018097))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 6936696433977169445004) (lf 7896017190651223769104) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412634141899923931268) (lf 9150566947541339553850) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 120958225186866) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 162734700691494) (lf 7379508360984463310872) (lf 162734700691494) (lf 162734700691494)) (node (lf 129206509461643) (lf 122605479329812) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679219) (lf 93465468403754) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 878297595318222876) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286613) (lf 7379517370382741323804) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512453668770955282) (lf 111059801817096) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153058410315284664) (lf 134148203937872) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84626873552489231146975240) (lf 102265521143866) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 1080983764853276716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 76971720179724) (lf 138003407855819) (lf 138003407855819)) (lf 3375377))) (node (node (node (lf 4764803079) (lf 3293515) (lf 4764803079) (lf 4764803079)) (node (lf 1319063) (lf 7896125277042280857616) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 963880279742267464) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 12617121852) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898317) (lf 8855274908481676066840) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132727140365) (lf 16376389748) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727597867109) (lf 846777891995222072) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220629) (lf 100066497314860) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 8855355975473992138780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443285653) (lf 846751503716155400) (lf 16443285653) (lf 16443285653)) (lf 1130536563082215610)) (node (node (lf 828746454143238280) (lf 963883583041880142) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 9150503890549486485550) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 9932963860) (lf 8389369885) (lf 8389369885)) (lf 3522841))) (node (node (node (lf 1140924423) (lf 3277145) (lf 1140924423) (lf 1140924423)) (node (lf 10805813393) (lf 6641530511643681980440) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852101) (lf 981896877275037772) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957100675276) (lf 13288276038) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 918820095555379332) (lf 837759150552727568) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452239) (lf 7896134288639582126104) (lf 16040452239) (lf 16040452239)) (node (lf 44535523139655) (lf 122609103208522) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986667575) (lf 7305793462074738245692) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876933) (lf 918829992434565166) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 1080959575597105196) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419557713690646) (lf 91268860657676) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 2105591)) (node (node (lf 12550627467) (lf 6641512492847125954576) (lf 12550627467) (lf 12550627467)) (node (lf 103916332548252) (lf 8855337974269622157364) (lf 103916332548252) (lf 103916332548252)) (node (lf 1585337443484827680) (lf 1098959680724336660) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3424553)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 121506572230805) (lf 900799095143497744) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940561512800755778) (lf 9150503894947532996662) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990819) (lf 11409227818) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 100617059360903) (lf 83571205570584) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979623499) (lf 14966390792) (lf 58829979623499) (lf 58829979623499)) (node (lf 8855513644349823500462) (lf 16375513176) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512728588) (lf 918841536568459288) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 6863008549520194945170) (lf 981870486713892892) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436448841) (lf 630578721601978376) (lf 5436448841) (lf 5436448841)) (node (lf 70926621024345) (lf 891820483728162884) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429905047) (lf 107214464319540) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297269) (lf 963880277192015916) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 7231952416195958210572) (lf 1794139) (lf 1794139)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1409392645) (lf 1409392645)) (node (lf 8117414155484147122316) (lf 810727106085814288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768226848834) (lf 7896125307828606435400) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 107764488110136) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32438747504683) (lf 9150395792063801491480) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 14966669354) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 9002839868166017318962) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 5570453523) (lf 5570453523)) (node (lf 103916265447603) (lf 7527109337371195686940) (lf 103916265447603) (lf 103916265447603)) (node (lf 16309248211) (lf 120955406614536) (lf 16309248211) (lf 16309248211)) (node (lf 2056315) (lf 1098999263142838360) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 963880277192015907) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393267) (lf 136347764326444) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 76972793987084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490065))) (node (node (node (lf 9597689991) (lf 3490127) (lf 9597689991) (lf 9597689991)) (node (lf 1269903) (lf 918813497142902800) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 9150666034429723279432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 12617318460) (lf 1958123) (lf 1958123))) (node (node (lf 86321394720907) (lf 3539327) (lf 86321394720907) (lf 86321394720907)) (node (lf 164930771066892) (lf 7600959361861928157208) (lf 164930771066892) (lf 164930771066892)) (node (lf 121509793849541) (lf 1099000916973879352) (lf 121509793849541) (lf 121509793849541)) (node (lf 13724918087124272316468) (lf 8117450199120411656248) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182728842672787832836) (lf 131948911886371) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499191) (lf 8855364982673246896156) (lf 1499191) (lf 1499191)) (node (lf 134154513055892) (lf 891787498379329544) (lf 134154513055892) (lf 134154513055892)) (lf 114852675792889672658288700)) (node (node (lf 3959660571) (lf 1080981571400237142) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 1080959576402952238) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733389981) (lf 6936777493816350752788) (lf 121510733389981) (lf 121510733389981)) (lf 3440925))) (node (node (node (lf 4899086345) (lf 3539291) (lf 4899086345) (lf 4899086345)) (node (lf 1319057) (lf 7526974227183351070744) (lf 1319057) (lf 1319057)) (node (lf 48933166948361) (lf 9150548944137946316878) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 13556645962) (lf 1957999) (lf 1957999))) (node (node (lf 5301723147) (lf 981891930814890000) (lf 5301723147) (lf 5301723147)) (node (lf 16174669969) (lf 8043744270026546003992) (lf 16174669969) (lf 16174669969)) (node (lf 12322920481182758551566) (lf 134155384815696) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16712130775) (lf 9002893916859104002108) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147990677) (lf 981880387217866798) (lf 12147990677) (lf 12147990677)) (node (lf 1107986675685277846) (lf 900818886352863276) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1108007568553951430) (lf 103363488743436) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056431)) (node (node (lf 1286173) (lf 7895891089861657165840) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 9150503893848021368884) (lf 1548473) (lf 1548473)) (node (lf 942187) (lf 103365233573926) (lf 942187) (lf 942187)) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 103914654638229) (lf 981863889644126224) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940561512599404548) (lf 9150666024534118629430) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 101167015591986) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033287691) (lf 3506545) (lf 5033287691) (lf 5033287691)) (node (lf 1035923583015338118) (lf 7379481339386699038744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 122604674023432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662138960) (lf 7231925408891845099558) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956873) (lf 981891931351760920) (lf 9731956873) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 7527055294175667142684) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965257) (lf 666607518621007880) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445950812216) (lf 108857557385286) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48929945346069) (lf 981884785264377910) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 927853678659469356) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978123) (lf 828739304229896204) (lf 67626206978123) (lf 67626206978123)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 270351) (lf 7527172381168909221904) (lf 270351) (lf 270351)) (node (lf 118211393167559) (lf 7896134315027861192776) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584161895) (lf 115461069619256) (lf 7584161895) (lf 7584161895))) (node (node (lf 42332338626571) (lf 3309947) (lf 42332338626571) (lf 42332338626571)) (node (lf 102816082649227) (lf 7527091320773662916632) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388921925) (lf 14966882372) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577880243) (lf 7305793456577180106802) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 918823944650850332) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460787) (lf 7896107269240841109532) (lf 134702859460787) (lf 134702859460787)) (node (lf 16443482323) (lf 7453232278088559411208) (lf 16443482323) (lf 16443482323)) (lf 8255332443)) (node (node (lf 101715094462601) (lf 1080973869248479267) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 9150404811357684154414) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 101165002326036) (lf 1810525) (lf 1810525)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3227987) (lf 11208351879) (lf 11208351879)) (node (lf 999887088542466190) (lf 9150512881256066826256) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 57729259987013) (lf 8043708269816829296716) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 13153992772) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 734172510832263184) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142328850567594852390) (lf 9150485864056349065240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121509793849485) (lf 1004418178778546244) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712114405) (lf 990893079265935416) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268876947) (lf 136352529055788) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 8855419025868775440412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 74772696924168) (lf 48934106587207) (lf 48934106587207)) (lf 1056879)) (node (node (lf 6107389979) (lf 1080983770423492698) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810925) (lf 7896026217641687826484) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827031) (lf 7305757411287486660628) (lf 1827031) (lf 1827031)) (lf 3359007))) (node (node (node (lf 110510650499207) (lf 3440993) (lf 110510650499207) (lf 110510650499207)) (node (lf 417827) (lf 9150287705672744402968) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 1117005965608026190) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 13556842570) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956871) (lf 107212048400400) (lf 9731956871) (lf 9731956871)) (node (lf 32439284441139) (lf 981868289972715544) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 1099000918718709842) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781975) (lf 9002902924058358759484) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 95668451377198) (lf 3691192343) (lf 3691192343)) (node (lf 3825655861) (lf 981883680853491756) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 9395896332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058960071049438)) (node (node (lf 33537319477261) (lf 6641530507245635469328) (lf 33537319477261) (lf 33537319477261)) (node (lf 2105529) (lf 8855401024664405458996) (lf 2105529) (lf 2105529)) (node (lf 1925349) (lf 11140792358) (lf 1925349) (lf 1925349)) (lf 3391789))))) (node (node (node (node (node (lf 155655) (lf 3408175) (lf 155655) (lf 155655)) (node (lf 85835946946058649289785356) (lf 8043483056850111528976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 1116991671956865076) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 101166478721066) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 3162467) (lf 110511187435657) (lf 110511187435657)) (node (lf 3691372583) (lf 837753097467297816) (lf 3691372583) (lf 3691372583)) (node (lf 110514207752328) (lf 1080983765658763354) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194319) (lf 852048) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 783715955561054232) (lf 11745222791) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 810733698323677212) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092016033906830) (lf 6124949611188743929864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440393785) (lf 990895278289190972) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10268893319) (lf 963877534721294388) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 1080963973643681836) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106505241) (lf 134149814779916) (lf 48934106505241) (lf 48934106505241)) (lf 8658034801))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 121506572181645) (lf 6862999522521609830416) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490495621) (lf 9150503897146556252218) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 11946033202) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3309941) (lf 11476770955) (lf 11476770955)) (node (lf 7046750217) (lf 783709906368053272) (lf 7046750217) (lf 7046750217)) (node (lf 113813212455051) (lf 1004410478975811604) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105585) (lf 828753597881057318) (lf 2105585) (lf 2105585))) (node (node (lf 720655664502898824) (lf 89620667007004) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661834773) (lf 7600869292068403839004) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 103363220307976) (lf 1728595) (lf 1728595)) (node (lf 141303956283577) (lf 115454627168336) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 48929945329673) (lf 963877535123947578) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 1117005965339246636) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 882782499758440460) (lf 138003542139091) (lf 138003542139091)) (lf 3522827))) (node (node (node (lf 882786900221427845) (lf 3195211) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 516111) (lf 9150485859658302554128) (lf 516111) (lf 516111)) (node (lf 127008023109831) (lf 8043744296414825070664) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161865) (lf 107764756545596) (lf 7584161865) (lf 7584161865))) (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053937981793255562) (lf 819738703387082776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688525) (lf 1826904) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007157) (lf 9002956961756329164850) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 89620667662364) (lf 14161240211) (lf 14161240211)) (node (lf 134702859460757) (lf 7600977378459460927516) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443482309) (lf 7231970428395444469768) (lf 16443482309) (lf 16443482309)) (lf 16846250203)) (node (node (lf 6789122479188201341064) (lf 109964250021960) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126003273486450842) (lf 900815591307804718) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718605853) (lf 115458653700116) (lf 68725718605853) (lf 68725718605853)) (lf 3424537))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 270361) (lf 1080943083728535568) (lf 270361) (lf 270361)) (node (lf 57730333745223) (lf 9150548943038434689100) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175161549) (lf 111063962566726) (lf 16175161549) (lf 16175161549))) (node (node (lf 918813498284261508) (lf 878300893047848976) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452267) (lf 8855355973274968883224) (lf 16040452267) (lf 16040452267)) (node (lf 14832738445) (lf 122608834773062) (lf 14832738445) (lf 14832738445)) (node (lf 8121147479) (lf 990893080071340088) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339658901) (lf 837765199141748782) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 1116978477817331740) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788998) (lf 81373255860236) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 909375)) (node (node (lf 14698127515) (lf 136352529088632) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 7527172400960118521908) (lf 12685107357) (lf 12685107357)) (node (lf 1585317652275527712) (lf 990873288056635412) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3522847)))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 1106053) (lf 1106053)) (node (lf 85837127663781805736230924) (lf 810727101253910544) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 8855337975369133785142) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 111062083518506) (lf 1925315) (lf 1925315))) (node (node (lf 900803497552822404) (lf 3211625) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6912663591) (lf 963853888912719896) (lf 6912663591) (lf 6912663591)) (node (lf 13490487432) (lf 122609640030271) (lf 13490487432) (lf 13490487432)) (node (lf 16040911055) (lf 134154512400466) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 900803493189935128) (lf 1187857) (lf 1187857)) (node (lf 102816485367955) (lf 918820090991181852) (lf 102816485367955) (lf 102816485367955)) (node (lf 7583965263) (lf 7305541231908302716936) (lf 7583965263) (lf 7583965263)) (node (lf 66528306077785) (lf 103361073053756) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 1116991671687995444) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 1080966172666970156) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 747674510937079820) (lf 8120901657) (lf 8120901657)) (lf 2105593))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 8117288054694580748428) (lf 8043591143241168617488) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 11946229810) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3424633) (lf 11476885643) (lf 11476885643)) (node (lf 1333122668064718856) (lf 7527082313574408159256) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 129207314768011) (lf 1004423673115541524) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986896979) (lf 6936804531906789441586) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570207763) (lf 810737553593761820) (lf 5570207763) (lf 5570207763)) (node (lf 64325524332597) (lf 7527091322972686172188) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698602707) (lf 9127460872) (lf 14698602707) (lf 14698602707)) (node (lf 136905708437688) (lf 120953259130960) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84628054144109948558278664) (lf 107214866972730) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 94905178124558541550600218) (lf 119855089664044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 990868890010124300) (lf 120410684874907) (lf 120410684874907)) (lf 3408145))) (node (node (node (lf 4764852231) (lf 3391821) (lf 4764852231) (lf 4764852231)) (node (lf 1319055) (lf 8043699229632225706000) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 8855419050058031251528) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960523) (lf 115461338054716) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 164930771066922) (lf 9150422813661565763608) (lf 164930771066922) (lf 164930771066922)) (node (lf 51132458639373) (lf 1004410480989077554) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867061) (lf 9002857885863061717048) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944596496403) (lf 102265520603180) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098979476296319124) (lf 9150503880653881835548) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134155184259268) (lf 7305793433487435923464) (lf 134155184259268) (lf 134155184259268)) (lf 68727329235005)) (node (node (lf 828750302635278472) (lf 1080977173353726030) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504365) (lf 9150512897748741242926) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718491165) (lf 134150351650836) (lf 68725718491165) (lf 68725718491165)) (lf 3326235))) (node (node (node (lf 1677795333) (lf 3359067) (lf 1677795333) (lf 1677795333)) (node (lf 1319069) (lf 6715317487938654404632) (lf 1319069) (lf 1319069)) (node (lf 57729796874309) (lf 9150666036628746534988) (lf 57729796874309) (lf 57729796874309)) (node (lf 16108044492) (lf 120959567364166) (lf 16108044492) (lf 16108044492))) (node (node (lf 1171471) (lf 900827137522073616) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 8855364980474223640600) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806795) (lf 122609640030288) (lf 61028331806795) (lf 61028331806795)) (node (lf 113038991888536552793096246) (lf 7748515319844572790844) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12147957909) (lf 927837191689322542) (lf 12147957909) (lf 12147957909)) (node (lf 135801968418983) (lf 1116988373152940076) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 93467883945996) (lf 135804116164807) (lf 135804116164807)) (lf 2105583)) (node (node (lf 14698111115) (lf 7379382255796850196496) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 9150485879449511854132) (lf 516155) (lf 516155)) (node (lf 876645) (lf 93469628776486) (lf 876645) (lf 876645)) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 103914386186381) (lf 918813493921415184) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953832472922519257092) (lf 8855364996966898057270) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8929278100447367282850) (lf 120957688315946) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 127005875364007) (lf 6641611576436974796824) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829040082955) (lf 1004410478170505224) (lf 58829040082955) (lf 58829040082955)) (node (lf 1974385) (lf 14764802140) (lf 1974385) (lf 1974385))) (node (node (lf 10035389081661512728584) (lf 927848735823216664) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8929061901273753084066) (lf 1080949679992438812) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7583965261) (lf 81372987424776) (lf 7583965261) (lf 7583965261)) (node (lf 66527500640313) (lf 891820485338775620) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7896026202252887867526) (lf 837769597188259894) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 1080973869248479276) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278219) (lf 7453313345080875483148) (lf 51133398278219) (lf 51133398278219)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 8117414157133615890572) (lf 7379517363785671557136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98530627489893313900199942) (lf 8855355999663247949896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 108863999754296) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 58827026571307) (lf 810731504132325400) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634058123378647646346) (lf 14966734898) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662547) (lf 846774592386596914) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 837759151358033948) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 9150422815860589019164) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 9127657480) (lf 14698569875) (lf 14698569875)) (node (lf 8389615731) (lf 1098999263142936668) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252200188107194376) (lf 963880282359513160) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916399583387) (lf 7379508373079091216430) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 91269397528596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3211601) (lf 10134560903) (lf 10134560903)) (node (lf 1826971) (lf 7896134284241535614992) (lf 1826971) (lf 1826971)) (node (lf 1646665) (lf 1080973870054113352) (lf 1646665) (lf 1646665)) (node (lf 2056427) (lf 134153036005436) (lf 2056427) (lf 2056427))) (node (node (lf 112709673787531) (lf 95668450910254) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 7896107267041817853976) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 891816085010505788) (lf 13758980293) (lf 13758980293)) (node (lf 13724936101522781798452) (lf 909828285167910968) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836929063844724740) (lf 131952334995500) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 9150512887853136592924) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269451923604) (lf 891787498916200456) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 14020102025499227422780)) (node (node (lf 6107144219) (lf 1117010366271782998) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 1116988373421981742) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832738461) (lf 801722103438393364) (lf 14832738461) (lf 14832738461)) (lf 3473693))) (node (node (node (lf 4899151881) (lf 3318163) (lf 4899151881) (lf 4899151881)) (node (lf 1335331) (lf 7895909108658213191704) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 9150566958536455831630) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211051) (lf 115462277578826) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723143) (lf 1080971122617221136) (lf 5301723143) (lf 5301723143)) (node (lf 1974417) (lf 9150548914451132366872) (lf 1974417) (lf 1974417)) (node (lf 12322920481182758518798) (lf 122609640079442) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16712130743) (lf 7453376421863937851452) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925125) (lf 1080959579020197934) (lf 12147925125) (lf 12147925125)) (node (lf 1107986675685179542) (lf 918833285130780716) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 999917328870719638) (lf 107761535320076) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056415)) (node (node (lf 15944730714125) (lf 8855121781696298680336) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548449) (lf 918833288352202804) (lf 1548449) (lf 1548449)) (node (lf 876579) (lf 107763280150566) (lf 876579) (lf 876579)) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 121506840682645) (lf 1080943082922672144) (lf 121506840682645) (lf 121506840682645)) (node (lf 13758963909) (lf 1116992771468492854) (lf 13758963909) (lf 13758963909)) (node (lf 7852564549) (lf 103366038880306) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033517067) (lf 3539313) (lf 5033517067) (lf 5033517067)) (node (lf 1035927981061849222) (lf 7527055291976643887128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 1004423672310235144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723024) (lf 7453286337776762372134) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 88520417976457) (lf 1080971123154092056) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 9150368772665060474908) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 91268592222216) (lf 5436416017) (lf 5436416017)) (node (lf 113643491687329514818043960) (lf 108858631127110) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 48932092846103) (lf 1080971125167358006) (lf 48932092846103) (lf 48932092846103)) (node (lf 16711622837) (lf 963882476215304236) (lf 16711622837) (lf 16711622837)) (node (lf 12765561280206010400794) (lf 9002839847275296391180) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3260743) (lf 13221568645) (lf 13221568645)) (node (lf 221207) (lf 7600959357463881646096) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 8043708267617806041160) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032807) (lf 12348751928) (lf 8121032807) (lf 8121032807))) (node (node (lf 42333143932939) (lf 3375485) (lf 42333143932939) (lf 42333143932939)) (node (lf 129204361715851) (lf 7600878297068635340824) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132727140427) (lf 14966898758) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846315731) (lf 882803388868755506) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 918820090991370268) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 8043681221830785957916) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832787605) (lf 7305712368694143107080) (lf 14832787605) (lf 14832787605)) (lf 8255135803)) (node (node (lf 88520954912905) (lf 1080973869248479299) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260109979) (lf 9150422825756193669166) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869901) (lf 103364025614356) (lf 6241869901) (lf 6241869901)) (lf 3293461))) (node (node (node (lf 13355835527) (lf 3277139) (lf 13355835527) (lf 13355835527)) (node (lf 2214830105) (lf 927820696397660176) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 8855365009061525962828) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 115461874925636) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479126669) (lf 878287698908119056) (lf 112710479126669) (lf 112710479126669)) (node (lf 11142328850567594852366) (lf 900803496679899160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980237) (lf 122608700555332) (lf 13758980237) (lf 13758980237)) (node (lf 16712114357) (lf 101162049732664) (lf 16712114357) (lf 16712114357))) (node (node (lf 99516339626131) (lf 10939760684) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 9150566931048665137180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254355) (lf 990866690986868744) (lf 65426915254355) (lf 65426915254355)) (lf 1007735)) (node (node (lf 85232590957988797898440714) (lf 1117012567442522202) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810909) (lf 9150404814656219037748) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 846758099175309332) (lf 1827023) (lf 1827023)) (lf 3408159))) (node (node (node (lf 110511187370119) (lf 3473761) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368227) (lf 702645113075236888) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 9150566962934502342742) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927727) (lf 134153975529546) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 734172511369134104) (lf 11745239183) (lf 11745239183)) (node (lf 30240126951443) (lf 9150666008041444212760) (lf 30240126951443) (lf 30240126951443)) (node (lf 1071978770998051014) (lf 122610311200856) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 7748542341442337062972) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 819754099167117364) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813337) (lf 1080962874132037676) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401673) (lf 115458116829196) (lf 5973401673) (lf 5973401673)) (lf 2105473)) (node (node (lf 33537050976269) (lf 7379400270195359711248) (lf 33537050976269) (lf 33537050976269)) (node (lf 140750106329248) (lf 9150548929844295155764) (lf 140750106329248) (lf 140750106329248)) (node (lf 1990885) (lf 120957419880486) (lf 1990885) (lf 1990885)) (lf 3457325))))) (node (node (node (node (node (lf 286727) (lf 3440943) (lf 286727) (lf 286727)) (node (lf 85837127663781805736280084) (lf 8855139796094808195088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 9150422830154240180278) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 103365502009386) (lf 1892547) (lf 1892547))) (node (node (lf 684626317392527492) (lf 3260771) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154436103) (lf 900803493190008856) (lf 3154436103) (lf 3154436103)) (node (lf 110514207752328) (lf 1117012562677792858) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194287) (lf 16375513168) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 878297595049787416) (lf 13892706439) (lf 13892706439)) (node (lf 102816619602099) (lf 819740897712635932) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465229) (lf 6789032397843495747592) (lf 5436465229) (lf 5436465229)) (node (lf 66528440295513) (lf 103361072988220) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282175639) (lf 981891933230809140) (lf 12282175639) (lf 12282175639)) (node (lf 3825639449) (lf 1116992771199516716) (lf 3825639449) (lf 3825639449)) (node (lf 66526426882073) (lf 6567788564747913576460) (lf 66526426882073) (lf 66526426882073)) (lf 1056889))) (node (node (node (lf 1597587) (lf 3309885) (lf 1597587) (lf 1597587)) (node (lf 121508719730837) (lf 7379508356586416799760) (lf 121508719730837) (lf 121508719730837)) (node (lf 15369609413) (lf 9150512904345811009594) (lf 15369609413) (lf 15369609413)) (node (lf 7047274567) (lf 115460666966066) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 7046897673) (lf 6715425574329711493144) (lf 7046897673) (lf 7046897673)) (node (lf 129207314784459) (lf 1004411578487455764) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990771) (lf 91265371340838) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 85766403620892) (lf 1204243) (lf 1204243)) (node (lf 64325524299827) (lf 9150395794262824747036) (lf 64325524299827) (lf 64325524299827)) (node (lf 63227757748243) (lf 107761266884616) (lf 63227757748243) (lf 63227757748243)) (node (lf 140754200477940) (lf 120952453791824) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48932092846101) (lf 1116994973108994106) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064487979) (lf 1080981565829988396) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 891789699013197836) (lf 121510733373595) (lf 121510733373595)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 10551816850932691550222) (lf 900799098633388048) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 118211393151111) (lf 8855401035659521736776) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121032777) (lf 108864268189756) (lf 8121032777) (lf 8121032777))) (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 1053944578863022218) (lf 7379535382582227583000) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132727140421) (lf 14967079004) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727597867123) (lf 846777890384609336) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 95668450738220) (lf 14161436819) (lf 14161436819)) (node (lf 846777897163571348) (lf 7896125283639350624284) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832672917) (lf 846751502105542664) (lf 14832672917) (lf 14832672917)) (lf 16846250171)) (node (node (lf 720660063086346376) (lf 963882483530252364) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126003273486385306) (lf 7600977388355065577518) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389369933) (lf 9932832788) (lf 8389369933) (lf 8389369933)) (lf 3473689))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 270353) (lf 702645107706527768) (lf 270353) (lf 270353)) (node (lf 48933166964745) (lf 963882478765523020) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175112397) (lf 13288210502) (lf 16175112397) (lf 16175112397))) (node (node (lf 918820095555379338) (lf 819744752043212816) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11745419407) (lf 9150503878454858579992) (lf 11745419407) (lf 11745419407)) (node (lf 990904631520952460) (lf 1099000917913403462) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147447) (lf 9003002001051137835064) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537345173) (lf 900815593925050414) (lf 10537345173) (lf 10537345173)) (node (lf 135802102669479) (lf 810743593928343596) (lf 135802102669479) (lf 135802102669479)) (node (lf 12617969311018801217558) (lf 666609716033650700) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 14093889000144529899582)) (node (node (lf 12550627475) (lf 5756068777307456864272) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665309) (lf 7600959377255090946100) (lf 103916399665309) (lf 103916399665309)) (node (lf 1585337443753328672) (lf 990873288056700948) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1138821) (lf 1138821)) (node (lf 86322065875085) (lf 819734300642869264) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 9150485880549023481910) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 11409162282) (lf 1925283) (lf 1925283))) (node (node (lf 900803498022609030) (lf 3285391) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 56628540137479) (lf 1080947480969183256) (lf 56628540137479) (lf 56628540137479)) (node (lf 1663051) (lf 14965997631) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 14764703832) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 900827138058944536) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213615283) (lf 927827290380140572) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465169) (lf 630578719991365640) (lf 5436465169) (lf 5436465169)) (node (lf 66528306077753) (lf 1098981670956761148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 1116999922052169780) (lf 12282159239) (lf 12282159239)) (node (lf 12416639157) (lf 918844280247222316) (lf 12416639157) (lf 12416639157)) (node (lf 66526426767385) (lf 9002758782482003574796) (lf 66526426767385) (lf 66526426767385)) (lf 2105585))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 8117414157133615939732) (lf 8855247882485865283600) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834058006599) (lf 1116994970491748410) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 134152364916786) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 162734700691464) (lf 7896017195049270280216) (lf 162734700691464) (lf 162734700691464)) (node (lf 8634058124478226456770) (lf 1099000914557960212) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 7231952437086679138354) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570224147) (lf 878300893853155356) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864341) (lf 9150404801462079504412) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 115457848393736) (lf 16309215443) (lf 16309215443)) (node (lf 140754200477880) (lf 134148204068944) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84628054252200188107210772) (lf 918844288233209928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399648939) (lf 1117024657037197356) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407790235) (lf 76972793921548) (lf 138003407790235) (lf 138003407790235)) (lf 3440913))) (node (node (node (lf 4764917767) (lf 3359055) (lf 4764917767) (lf 4764917767)) (node (lf 1826977) (lf 8855355968876922372112) (lf 1826977) (lf 1826977)) (node (lf 8486430125394151096454) (lf 9150566955237920948296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266891) (lf 12617187388) (lf 8255266891) (lf 8255266891))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 164929764409356) (lf 837753101896597528) (lf 164929764409356) (lf 164929764409356)) (node (lf 100344237589254090412032012) (lf 1004418177570586674) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528306044981) (lf 7453367412465659838520) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15944596496389) (lf 117658683621420) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098981675319574676) (lf 918820094212669468) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 120960373522580) (lf 882780299124572168) (lf 120960373522580) (lf 120960373522580)) (lf 14020102025499227619420)) (node (node (lf 828750302635262088) (lf 1117005970372755534) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33539064504349) (lf 9150548926545760272430) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853197) (lf 6936723450620822208532) (lf 14832853197) (lf 14832853197)) (lf 3375389))) (node (node (node (lf 1677860873) (lf 3391835) (lf 1677860873) (lf 1677860873)) (node (lf 10805780625) (lf 6862891440528599253016) (lf 10805780625) (lf 10805780625)) (node (lf 44535120437257) (lf 1117004866096398412) (lf 44535120437257) (lf 44535120437257)) (node (lf 15705342156) (lf 13288407110) (lf 15705342156) (lf 15705342156))) (node (node (lf 3154255887) (lf 927848735286345744) (lf 3154255887) (lf 3154255887)) (node (lf 1433745) (lf 9150512885654113337368) (lf 1433745) (lf 1433745)) (node (lf 61028331806791) (lf 14965997648) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712130803) (lf 882808886963765308) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626117) (lf 963865988708352046) (lf 99516339626117) (lf 99516339626117)) (node (lf 828762948696850582) (lf 819754091852234796) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 118211661586583) (lf 97865930522636) (lf 118211661586583) (lf 118211661586583)) (lf 2105567)) (node (node (lf 14698373275) (lf 7526956208386795044880) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 900818889842688052) (lf 516151) (lf 516151)) (node (lf 942181) (lf 97867675353126) (lf 942181) (lf 942181)) (lf 3506473)))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 1138823) (lf 1138823)) (node (lf 121506572230797) (lf 927820693310373904) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681079912863791333380) (lf 9150512902146787754038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 11409358890) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 819750800901554310) (lf 6715398552731947221016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 1004413776705437704) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323209296) (lf 134155183489116) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512712200) (lf 963859940656201752) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 8929043885775664726162) (lf 1116978477548273692) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448785) (lf 6936642379230459625480) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445950943320) (lf 909834883848290372) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1253401) (lf 900827140072210486) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 1117002666804314156) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978131) (lf 828739302619283468) (lf 67626206978131) (lf 67626206978131)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 270363) (lf 9150404794865009737744) (lf 270363) (lf 270363)) (node (lf 98531217785703672605851654) (lf 9150503904843137646664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 111063023042616) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559947) (lf 3187075) (lf 15944059559947) (lf 15944059559947)) (node (lf 90068884532266470469812234) (lf 6863008534118911098904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 14966784056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 8117414167024857743410) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 900827138327379996) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 7527172387765978988572) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929206034056095482002) (lf 134149546344456) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615707)) (node (node (lf 84122774184073) (lf 963880284506996808) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393243) (lf 7527082325669036064814) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 93468420816916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391763))) (node (node (node (lf 11208302727) (lf 3162451) (lf 11208302727) (lf 11208302727)) (node (lf 1237135) (lf 8043708236831480463376) (lf 1237135) (lf 1237135)) (node (lf 44535120453701) (lf 1117002667073142856) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925323) (lf 108864805060676) (lf 1925323) (lf 1925323))) (node (node (lf 112710479093899) (lf 100066497421366) (lf 112710479093899) (lf 112710479093899)) (node (lf 25841409253391) (lf 8043681219631762702360) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 1004411581708681284) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114419) (lf 8117477220718175928376) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931262867980292) (lf 131948912074796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407855654) (lf 8043744272225569259548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134155184144532) (lf 891787499989942280) (lf 134155184144532) (lf 134155184144532)) (lf 14020102025498824769596)) (node (node (lf 3959644179) (lf 1117010368419266646) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860061) (lf 7379517383576880857140) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510666272924) (lf 6936804515414115024916) (lf 121510666272924) (lf 121510666272924)) (lf 3490077))) (node (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 319523) (lf 8043483061248158040088) (lf 319523) (lf 319523)) (node (lf 57730333810761) (lf 9150666037728258162766) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584211023) (lf 13556711498) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 1116999919636250640) (lf 5301985295) (lf 5301985295)) (node (lf 16107552912) (lf 963853891463200792) (lf 16107552912) (lf 16107552912)) (node (lf 131405532717255) (lf 1004423677276291154) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880279) (lf 891816085681651772) (lf 16577880279) (lf 16577880279))) (node (node (lf 6641530511650192507012) (lf 1116988376039227438) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107986125593821334) (lf 927840484519739436) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553951382) (lf 108861046964236) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023663)) (node (node (lf 33537051025421) (lf 9150269686876188377104) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105533) (lf 8855364995867386429492) (lf 2105533) (lf 2105533)) (node (lf 106994141370981130044981282) (lf 111061815083046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309867)))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 1204363) (lf 1204363)) (node (lf 103914654638221) (lf 1116971880478507024) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907840344261) (lf 7527172404258653405242) (lf 125907840344261) (lf 125907840344261)) (node (lf 2007269) (lf 107764085456946) (lf 2007269) (lf 2007269))) (node (node (lf 80396297311661228071944203) (lf 3178869) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8486322024707295297670) (lf 7895990173451506008088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 14966423564) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323209296) (lf 7453313359374526644262) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731940489) (lf 1116976278524944408) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286643) (lf 6862999529118679597084) (lf 33538930286643) (lf 33538930286643)) (node (lf 62127843385361) (lf 93467615510536) (lf 62127843385361) (lf 62127843385361)) (node (lf 113643749955258445145505848) (lf 108858631192646) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 18143619751945) (lf 1116999922186387510) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614280857) (lf 1080976068271767596) (lf 136901614280857) (lf 136901614280857)) (node (lf 12765696388745191374874) (lf 846753701128798220) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 221199) (lf 7896107262643771342864) (lf 221199) (lf 221199)) (node (lf 113812943986823) (lf 8855365006862502707272) (lf 113812943986823) (lf 113812943986823)) (node (lf 8121032805) (lf 120958627840056) (lf 8121032805) (lf 8121032805))) (node (node (lf 24740152582149) (lf 3391869) (lf 24740152582149) (lf 24740152582149)) (node (lf 129205167022219) (lf 7896026202248525037592) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535388921869) (lf 14966931530) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846315699) (lf 9002893911361545863218) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 8855337961075482624028) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443400389) (lf 828737104132898824) (lf 16443400389) (lf 16443400389)) (lf 114248065300118170422165562)) (node (node (lf 101715631349909) (lf 1080973874818842696) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001260044443) (lf 7527172397661583638574) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369947) (lf 107762072190996) (lf 8389369947) (lf 8389369947)) (lf 3326229))) (node (node (node (lf 11208417415) (lf 3293523) (lf 11208417415) (lf 11208417415)) (node (lf 2214830097) (lf 9150548910053085855760) (lf 2214830097) (lf 2214830097)) (node (lf 48933703852103) (lf 9150512914241415659596) (lf 48933703852103) (lf 48933703852103)) (node (lf 16846250187) (lf 13154058308) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479093893) (lf 89619861700624) (lf 112710479093893) (lf 112710479093893)) (node (lf 11142328850567594819598) (lf 7600977376260437671960) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832738501) (lf 1099000917779185732) (lf 14832738501) (lf 14832738501)) (node (lf 16443547829) (lf 1098979471933440056) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537312403) (lf 810743601377476654) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 981870488995971100) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 74773770665992) (lf 48934106587159) (lf 48934106587159)) (lf 1007727)) (node (node (lf 10537361555) (lf 119859854671962) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 7379535397975390371892) (lf 68723570745373) (lf 68723570745373)) (node (lf 6241853521) (lf 846758099712180244) (lf 6241853521) (lf 6241853521)) (lf 3440927))) (node (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400995) (lf 783709901133545496) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 981902374833176662) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449731119) (lf 14093533264) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 878287699444989976) (lf 13892722831) (lf 13892722831)) (node (lf 32439150206995) (lf 1080947481775046680) (lf 32439150206995) (lf 32439150206995)) (node (lf 999912930287337614) (lf 134155384815704) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577650871) (lf 9002920938456868274236) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 837768497676632116) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136309) (lf 1116991671687872556) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901719) (lf 9395961868) (lf 8120901719) (lf 8120901719)) (lf 8658067577)) (node (node (lf 51129237020685) (lf 7526974222785304559632) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 9150566944242804670516) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 11140923430) (lf 1876163) (lf 1876163)) (lf 3506477))))) (node (node (node (node (node (lf 155659) (lf 3457327) (lf 155659) (lf 155659)) (node (lf 85837127663781805736280076) (lf 9150287701274697891856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 7527172402059630149686) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 107763548586026) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 3309923) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912598055) (lf 918817891967926296) (lf 6912598055) (lf 6912598055)) (node (lf 110514207752328) (lf 1117024657305698416) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943823) (lf 14093582418) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 878301993096364056) (lf 13892968591) (lf 13892968591)) (node (lf 100617462112403) (lf 837755296490553372) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465225) (lf 6936606350433440595976) (lf 5436465225) (lf 5436465225)) (node (lf 66528440295481) (lf 1098981670956695612) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429659287) (lf 1116991671687872547) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 900822184887795756) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 6789149493632830849036) (lf 8120901705) (lf 8120901705)) (lf 1056881))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 121508719730829) (lf 7600869285471334072336) (lf 121508719730829) (lf 121508719730829)) (node (lf 13758931077) (lf 9150548933142830039098) (lf 13758931077) (lf 13758931077)) (node (lf 7047274535) (lf 11946098738) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3277175) (lf 11476787339) (lf 11476787339)) (node (lf 162731479318536) (lf 6862999526919656341528) (lf 162731479318536) (lf 162731479318536)) (node (lf 120410282221707) (lf 1004413777510744084) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679251) (lf 91266445082662) (lf 7852679251) (lf 7852679251))) (node (node (lf 1812111379) (lf 783715955829489692) (lf 1812111379) (lf 1812111379)) (node (lf 64324987412501) (lf 810733703155580956) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512451469747699730) (lf 108860778528776) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410315284664) (lf 6980042832) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48932092846089) (lf 1116999922454822970) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550665770) (lf 1117010363385823276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003542139035) (lf 909804097522712588) (lf 138003542139035) (lf 138003542139035)) (lf 3326221))) (node (node (node (lf 2617319431) (lf 3260747) (lf 2617319431) (lf 2617319431)) (node (lf 1319067) (lf 7600977371862391160848) (lf 1319067) (lf 1319067)) (node (lf 127007486173319) (lf 9150548940839411433544) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807751488355205487820872) (lf 111063291478076) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 24740957888517) (lf 3539325) (lf 24740957888517) (lf 24740957888517)) (node (lf 8633913991695749628042) (lf 7527109335172172431384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 1826920) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528306159669) (lf 846777890921480248) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 7748434236364146507923) (lf 98966985670700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675520925874) (lf 8043699236229295472668) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443482261) (lf 8117414143935113560072) (lf 16443482261) (lf 16443482261)) (lf 16846119099)) (node (node (lf 828750302635278484) (lf 1117004870861127756) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1126002723126591642) (lf 7896125293534955274286) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241755165) (lf 120956211920916) (lf 6241755165) (lf 6241755165)) (lf 3490073))) (node (node (node (lf 13745036271623) (lf 3211609) (lf 13745036271623) (lf 13745036271623)) (node (lf 10805813401) (lf 6420169582758764707864) (lf 10805813401) (lf 10805813401)) (node (lf 57729259986953) (lf 9150566957436944203852) (lf 57729259986953) (lf 57729259986953)) (node (lf 16108044516) (lf 115462009143366) (lf 16108044516) (lf 16108044516))) (node (node (lf 918820095354028164) (lf 878301992559493136) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16040452263) (lf 918817895189413912) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 122609103142986) (lf 1695823) (lf 1695823)) (node (lf 7986896983) (lf 1098979471933636664) (lf 7986896983) (lf 7986896983))) (node (node (lf 99516071190661) (lf 900827139535339566) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 900815587817930796) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419557713788950) (lf 666609716570521612) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2105595)) (node (node (lf 14698111123) (lf 684626311150501904) (lf 14698111123) (lf 14698111123)) (node (lf 12685058205) (lf 7896107282434980642868) (lf 12685058205) (lf 12685058205)) (node (lf 1585337443753263136) (lf 81370840498196) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3375401)))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 1204357) (lf 1204357)) (node (lf 103914386186389) (lf 837748699420786704) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 900819989354315830) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 115460130095146) (lf 1990851) (lf 1990851))) (node (node (lf 900803498022609028) (lf 3375473) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 88859811120685952352403462) (lf 1116976278525018136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 1004384089891045384) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 852056) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035172900632860393480) (lf 918823944382414872) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816619585683) (lf 963856087935975452) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434513) (lf 8117197971152999383048) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528305946681) (lf 1098981670956892220) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642887) (lf 98966986260532) (lf 14429642887) (lf 14429642887)) (node (lf 101717107974297) (lf 927851479636181036) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691900403601495359512) (lf 6789203536828359393292) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 8117414157133615939724) (lf 9150395787665754980368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834057990151) (lf 7600977402648716738632) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 103366441533496) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3473785) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 8855247886883911794712) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 14966636582) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577896691) (lf 828760194950823986) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 819744752848519196) (lf 5570256915) (lf 5570256915)) (node (lf 64325524299797) (lf 7379535384781250838556) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430134419) (lf 9127526408) (lf 14430134419) (lf 14430134419)) (node (lf 140754200461496) (lf 120953259130968) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 84628054252196339615170568) (lf 927851487487967304) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916399648923) (lf 131949717749804) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 990868890010189836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457297))) (node (node (node (lf 4765048839) (lf 3457359) (lf 4765048839) (lf 4765048839)) (node (lf 1269911) (lf 9150503874056812068880) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 981894678251782216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 120958896275516) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136196747268) (lf 3506559) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351112876580225036) (lf 7527172385566955733016) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12249052440094493458444) (lf 122607895248952) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13724936103172250681444) (lf 882806687403638840) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 29139004497941) (lf 117660831105068) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675520925844) (lf 8043708243428550230044) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134155184259220) (lf 882780300735184904) (lf 134155184259220) (lf 134155184259220)) (lf 14020102025499227619388)) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9150666020136072118318) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853149) (lf 6789203541226405904404) (lf 14832853149) (lf 14832853149)) (lf 3391773))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 40133852274697) (lf 40133852274697)) (node (lf 1319065) (lf 7379400274593406222360) (lf 1319065) (lf 1319065)) (node (lf 57730333745221) (lf 8855401038958056620110) (lf 57730333745221) (lf 57730333745221)) (node (lf 16107995340) (lf 134153707094086) (lf 16107995340) (lf 16107995340))) (node (node (lf 5301739535) (lf 963877532305375248) (lf 5301739535) (lf 5301739535)) (node (lf 1974447) (lf 927825094444171288) (lf 1974447) (lf 1974447)) (node (lf 43435743043599) (lf 122610311200848) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130791) (lf 882808888037507132) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 963877534318641198) (lf 10537312389) (lf 10537312389)) (node (lf 1107986675685277862) (lf 837768490630152236) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135804116066455) (lf 101164465455116) (lf 135804116066455) (lf 135804116066455)) (lf 2056439)) (node (node (lf 8043618171440365453450) (lf 7600743184681767469072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 8043699249423435006004) (lf 516143) (lf 516143)) (node (lf 942183) (lf 101166210285606) (lf 942183) (lf 942183)) (lf 3522857)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 88521223348365) (lf 963849490866208784) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940559313576148996) (lf 9150548930943806783542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 134151828045866) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 1035927981531652258) (lf 6862972505321892069400) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033081278475) (lf 1004418174752014344) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723048) (lf 16375513192) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956877) (lf 963877532842246168) (lf 9731956877) (lf 9731956877)) (node (lf 8929061900174174208146) (lf 85770228826140) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843418129) (lf 8117233999950018412552) (lf 62127843418129) (lf 62127843418129)) (node (lf 113643749955258445950943288) (lf 107759119499332) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13745439023113) (lf 963877534855512118) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 109959484866604) (lf 136901614297241) (lf 136901614297241)) (node (lf 51133398278171) (lf 8117396131735627300876) (lf 51133398278171) (lf 51133398278171)) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 270359) (lf 7527109330774125920272) (lf 270359) (lf 270359)) (node (lf 98531217821732469624815622) (lf 918844283468480584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720617126) (lf 12348686392) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 24740152582155) (lf 3219847) (lf 24740152582155) (lf 24740152582155)) (node (lf 90068884532267569981440010) (lf 7379517368183718068248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 14966816828) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 9002857882564526833714) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 918820090991108124) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 7600959364060951412764) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832787653) (lf 6789149491433807593480) (lf 14832787653) (lf 14832787653)) (lf 8389615675)) (node (node (lf 101715094462613) (lf 981894683016511560) (lf 101715094462613) (lf 101715094462613)) (node (lf 102816351084699) (lf 9150395804158429397038) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 97866467393556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178773))) (node (node (node (lf 13355786375) (lf 3195219) (lf 13355786375) (lf 13355786375)) (node (lf 1826967) (lf 8855364976076177129488) (lf 1826967) (lf 1826967)) (node (lf 48933166964805) (lf 7896134317226884448332) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925291) (lf 111063828348996) (lf 1925291) (lf 1925291))) (node (node (lf 86321394720901) (lf 878285499884830736) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142112669538808283150) (lf 8855337958876459368472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14832738507) (lf 122608700489796) (lf 14832738507) (lf 14832738507)) (node (lf 16443662517) (lf 101160975990840) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516071190675) (lf 136350381572140) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 9150548916650155622428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 909801898499457032) (lf 1761367) (lf 1761367)) (lf 1056887)) (node (node (lf 3959644171) (lf 117660831416406) (lf 3959644171) (lf 3959644171)) (node (lf 33538661785629) (lf 7527091336166825705524) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827035) (lf 828743701202665492) (lf 1827035) (lf 1827035)) (lf 3522845))) (node (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (node (lf 352291) (lf 8855139800492854706200) (lf 352291) (lf 352291)) (node (lf 48933703852041) (lf 1080977168588996686) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584210991) (lf 120959835799626) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 89619862355984) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 9150566928849641881624) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 1098993765584617535) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 7748524327043827548220) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 1116999921649516590) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 963869282075574316) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 111060070252556) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023647)) (node (node (lf 18143888187405) (lf 702640709660016656) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515681) (lf 9150512901047276126260) (lf 1515681) (lf 1515681)) (node (lf 1892581) (lf 11140726822) (lf 1892581) (lf 1892581)) (lf 3375405)))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 1335435) (lf 1335435)) (node (lf 121506840682637) (lf 79173159059472) (lf 121506840682637) (lf 121506840682637)) (node (lf 112713432342661) (lf 8855337977568157040698) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876165) (lf 108863597101106) (lf 1876165) (lf 1876165))) (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 3825524745) (lf 8855220865286147522584) (lf 3825524745) (lf 3825524745)) (node (lf 120410416455883) (lf 122604942458892) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200673872) (lf 828753596270444582) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10805715085) (lf 1116999920173121560) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579221) (lf 7379508363183486566428) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965201) (lf 97865662087176) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955257345633878072) (lf 111056580640842) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48930482233365) (lf 100066497888310) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622809) (lf 1117004865827602476) (lf 16711622809) (lf 16711622809)) (node (lf 12765696388745191309338) (lf 846753701665669132) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3457353) (lf 13221601413) (lf 13221601413)) (node (lf 188431) (lf 8043681215233716191248) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 9150512912042392404040) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 12348883000) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42332338626565) (lf 3416479) (lf 42332338626565) (lf 42332338626565)) (node (lf 837765199679471754) (lf 8855256894083166552088) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688581) (lf 1826896) (lf 51132458688581) (lf 51132458688581)) (node (lf 16309182643) (lf 9002902918560800620594) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 14161207443) (lf 14161207443)) (node (lf 134702859493557) (lf 9150485866255372320796) (lf 134702859493557) (lf 134702859493557)) (node (lf 14161584277) (lf 8117396129536604045320) (lf 14161584277) (lf 14161584277)) (lf 16846315739)) (node (node (lf 101715094446217) (lf 1117002669690388552) (lf 101715094446217) (lf 101715094446217)) (node (lf 846779546229620890) (lf 8855337970971087274030) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241869853) (lf 108861583835156) (lf 6241869853) (lf 6241869853)) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3342675) (lf 13355901063) (lf 13355901063)) (node (lf 270365) (lf 981863891926204432) (lf 270365) (lf 270365)) (node (lf 57729796874311) (lf 927853681746493516) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250155) (lf 13154189380) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 783715955024183312) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452199) (lf 7896125281440327368728) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 122608834707526) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117027414004498612) (lf 990893079266000952) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12147925139) (lf 878300895061114926) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957911) (lf 9150666010240467468316) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 74773770731528) (lf 48934106488855) (lf 48934106488855)) (lf 1007679)) (node (node (lf 10537361547) (lf 1117024662070427760) (lf 10537361547) (lf 10537361547)) (node (lf 11658617006051033448476) (lf 7527109350565335220276) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 8657772625) (lf 9002857866071852417044) (lf 8657772625) (lf 8657772625)) (lf 3473695))) (node (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (node (lf 1466531) (lf 810731499300421656) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 9150666042126304673878) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194347) (lf 720976) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 89620398571544) (lf 11745222795) (lf 11745222795)) (node (lf 63225878454323) (lf 1116976278794076184) (lf 63225878454323) (lf 63225878454323)) (node (lf 1071978770998050958) (lf 5460866824533992112136) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9150697582724241866934) (lf 945859281344397372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 900827139937992756) (lf 5838921751) (lf 5838921751)) (node (lf 3825655833) (lf 98964368425004) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 120955675049996) (lf 5973401625) (lf 5973401625)) (lf 8658067569)) (node (node (lf 51131384569877) (lf 7600761199080276983824) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 981883683135504436) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 134151559610406) (lf 1876131) (lf 1876131)) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p33562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112e204844a8963102c25844b3881612ca2b8c5d90ae115ce2ec8572a0df1a0c7a845b78bae16da2d9c5d70b6516c62eb85b08b6b175c2da4f4188163d0281ac409206940be1cb902e9feb09f47fa4f7f8bb23dfa119c27f046541b63548750a0b3262403c87ed204615fc5fd86fd032214bc82c505f9efe14ac2bb852317fa10e40e9859d17ee21ac28688cb20bd41ae35488bf117a1d42834c9890afe2fec8338f532002401c3198fd90a5615c2833cf7f1f0e14bc2968316a0cb2c946f780551c7632d4558898916fa0fa483182ed20460a52831ca2f010a030401b8d6ea04701fc811506189ba19b2811c98d13121fb42bf8bfb0a5e064401381e92045417e43a85e6a0af26241769057052a151481b505d835a416e43c87c3915a1f0a82cc31706e941062ec905319851fb67bf9052840737bc1e4814916fa41640328083054e28bc3f587ed112e21fc3e987b1208209740608f49047a080a82cc26f1f3a38ec7da8f5317f638cc82c85590a7e38e282ccf53090d41262a38545209237fa82bce3d1c76177471b505582ca071214cc635053141268248df28fb71f6c12250538afe2fea828c12b2025413e30186de8fd322b43f4486590fe2192409c8ad1025413602c8258a097174c5f84f679ece0c02824c02f208f1b4420b90459062228a821c129202541060b28b24a07f0b8405382c2a07b03147b0503b80b240cc7d750398c661c9a81bc05500c2121a81ac0610c6a1142819c10301fe009a20bc3ff082d40c6302801b1f5d40be379902d830a0dc27dec5131f7940ae2858ba2a053061c807502783a20812812c1eb204703dc12c502184be220410287d790521f5a80fc26d03854076340867f0c25345e0c2836c9a2b07740134d0f90f222ae45688aa99ff345468781ff040233fa687cd1703f6343a68acd151a0e07f46a3501b80aa406601c8084a02f0b7c160501594f22b2c1e88a8ea0270ffc01a81531fb6105a808c40d080e1542807c5d90df210fc2bb500d8bb23d4c80086f90aed402e123824f03854026009801b0109401e7ff9000a00b005c04250038632009c15c81e90789400602a829a9fff18cc3178778860309e41804ffd84da072a7fdc373030a0634045484181da0fb433b87870a3e3e9c34e8801908220027fcc0ed05b93fde0f0822e9feb198405782c49fe71df436587509fe309d4023828e9fdf1a3434486129fdb15642c74feb94722cd40608b8c9fd311cc30c84169fcf1dbc3b3872c9fcb1dfc3a84fe3830e15d23ccc4030c9e1e6415a4fe1848e093c0e242b584ee026c15a483190e620c27efc247049e072a3ddc8730f753f7630e86de9fb720cc3dec8270f793f6630086030e913f5e2fc85fb0e913d4e31a8f529fab1e1c7a6c6771e993f4e45e88bf11213f4633b869a9f9f1e1c28f85e69f9b10242ed85d908a1203645a880c9f9703f409141cd9c620a7c6f941c9839209240e64fc9828a14d21abc3ed06ad3f1e017841500ea3f163cf882c9f87102402d810708a10a6613d806105ce0a62257c0a5095d3f060f181df095d3efe2ec866f004e077412c4fbd8a3e142c5234fbb919620027dcc8770f9f22fc3e74fb784de3ed60c381ca9f3f1b947cf4fb38f0e19d4279869d1f63210442640e98cb21a42072c0e5001a03a27d7c27b05313eb605284b09ea709ec7a94fab83a6167a7d4c6770d393e9e33b828305b913fe2ed810709fd3e9605284b29f471cfc29885b29f431954334487d90fe21f27cfc3ed050619dc16e823f06b13e760c2826f0726072a7cdc73b03b20ea27ccc7450cfe1de27cbc5d70e8e1de27cac041085108ce35f8145062908c6118824704653e4e315804f086d1e7e45b879e8e5f042c17a472b8e5e1da43954f9190c2232c3df4f8f8f2220aa7c6c22701d110461ff84109f1700dc08e80e288330ffc20c4f8984ce071a08dc21d0236037a7c3c6fd03220dc27c2c1bb036a09627c1c6bd0e8e0c5a7c0c12b02a93dfe37e81910ae93df612f82450bca1f6446588749ef7091443688bf0fb53de601f84289eef05ec3718f7583621c747b9c7c710fe22c27b8c71d1022232c454408f8146037a046c08f001602327b6c40b1ed93dbe09a8259036e05d27b6c661015e12c27b5c0a305be0b0a7b4c175003a04d408f80de826b04dc09a82589ecf203445a889c89ff1a3c27f4f658bb61a3c2814f6380be009a7a3c27f06763d1a445c5db09fd20f6439883c90b71d9434e88c91083232c4474835916a21023c8c79110691fc645a87f090931fd44214837830e09623cac79510b5203e31284348f271e4c44547f58f2620da3ccc49b0fea1e6442447e5916a1f923f9c80f114a1fca7b0c2630a2a01b47afc5e71ebb04547adc87b0f5f225c3d7466f8316063c013466b8cde17e43354f59831a06240134f57830606040134f5581da044a267c0c5099d3d4e030829a9ea3175c24f84fe8487090c11e873707561d4c7a7c81b119622ea7a6c87b0f3b1e7444a869a9e970ccc09c83149e9303040874f4782721ad418a4f458492093c1174f4395ca15fc6314f4183be078c2594f3f849609441174f3d88ea3bba79dcf3b1e7a3cfc7294f3b9e760cac18e8e2c9e7f0c8470d4f3d9c5e3cee72083251c313ce628f8a389e6f1454520441387fe104a79acf351e6e00ac6b14f379a263cd601680311a01) (ReplayFast.packedGroup 6 0x21ba83bcfcf20eb3d6c089507381b608aa838c7350ea53e36341906f1f1a222a834c1e317f941963cd8874839b0fc45f58c03131a26240e6826b20ca3d7e7af85c50b7a16e45f88bfd02ca078c0e481c70456020406a8f569ebf300c1f18be116fa0f247b48f5f145d419e05380af11153d7e601878116fa09ac4c6898902ca07240e380650102093c7ab8f5f17e2174c06a822a9ebf099428a80c51ebd41961f881cd1e933d245f5506380a2014c12c505f82ba009a82cc78120af1794829c877209322143a9503b8f2e1f627b4c2f320921dfc6004f49956209ac1f18c03131a2624820903b1ed216e42e285bd17e22ff40f18fa320a63d2471d837f17b6415c115803701aa02147ac805104b1415e80d803902ba021418b805306d93d2682090690bba3d245ed837f1c6d414e0f1841b023a01e403f822b09ca057425380269ed31e041f18be116fa0f248248a2f20822624829837f17b6419c5fd857f1d1a089c2e98f691af9414e71e82270ba63da46b750498e6e0bb45db82b105961d4c3ff88c6a0771fb42e28bf10c73106c24541cd87e218e41378c0317d62c942e483c904be0734032807b010628bc3e98149038e05dc0c28bdb07da2df40608f5d18020bbc5db829501da0a0c0878dfb1ad21ea4072879b204b074c80bc5cd17f93d7628f8f5d1f9d1f4e12f83c916fa030410587d30f9e1ebc43b88971f9e03b460082ef176d07366018b2504de17240e48f9d0396060c0e6500d82221a6c3d9c7b3113507360e682ed05de28bc6008b7d13173f3c06088770ff20b420e6cbdb176e0a541418dfb1a36151c2a290491bfe186c0e6463987e22fac4c583f30c71401e34185008c73300c59285c9164a18e4517886f16fa232e06088cb1afa00dc06f9003802a0212465cab106fe2f6c0d288cb00aa406c04280371ac521be5178b251c7a2df483180c1001621bc6b7463998060f2459287811562410412d807907d23fe41bf8bdb2046179443b887b0ff2221444386389ff30fa41768bb700f22ac48208e3b20ca408c7f4c28317b5262e1f88fe917d5261e30d90468c73262c4c382ed05e62edc6008b7d0cee0b2c3aa86970566185c3688639110617d27f4cb251806172455887ed8fda2f6c1bf8d211c7601b40d18a2f1b720bb482b8bb71fa30a0c6f74fc78a763dfa3f6cfc720823f446978d31034a1fb429d8d129fa3069c1528e8e9f8f410471e8d211c76068c6dc853b0fd93ece13390549f5703540134f9f887215da7c6cbfd091a3dde39a8faa9ed703bc0894f69818a2fc27a4c57f17f6064437e8f7f0a5a0dd40a2831691a31e04467c5c90bc9232e465857f0bb22fea465c25b1806232c51787810b9215fc5fd81910dfa3dfc82f852b0e6a2ff2466c1450d7e0c5a465c7ed20b214b482948c984fe400a45fc03d1ed122f613d900691730ffc7e348b787023e7a45ac5851eed22b613d903a914f09ec80648a58efe3f42450c50b1f65225e12e8f48912b175c812488d805e3fa23ccc09b0f3121fe13d901690e70fbc7fc480f8802203a08dc037023521be2718f8c89371bbc392443784fa3daa16dc3ef05b50ade13b82b6886310042184403880210da1acc3ed06b10a3e13a828e85bb0fbc16e42d787de0b5a1d3c40309350d6e1f6835a86ab0fb41aa430387d60e9a16cc3ef05b109e613c8302882b0ffc20a4829806a104a293c4050a4d10ce2008432886b100421a47b590521ed204ec8290139208e4148822903320a440c480b9052202a3ffc8290ffd1fbe41487ee8f9320a43e447b390521eca122c87f04891f5643f87d490a321fc428482790fe21ba3d8c87f0f611f1e43f87c683b7209c0ed4009904e00223d3c8270f4d1e8641387a08f2f21cc3cb47a590e61e9242ec87310b9221e44b8894909f225c427483f912e20fa403c897100d1fee44b87fa8fd7225c3f54863915a218a099c8bf0265221645f88bc90db22fc436484b917e212a3fcc8bf0ff11f7e46587de8f37232c3cd486b919621aa430c8cb10c12136465884c9037232c40d481191962042375c88d0dd5220e44688a090d322344344845914a2112433c8b710cd214e45b88528fbb22d43ee478f916a1e3a42ac8b510a91d9646887648fc723343b247e1919e1d923efc8c90ec91cf645c873c8dd7229c37545f5910a17d23eec8830be91f6644385f4848b1f8412247cb8fbe09123dac7e304891e8e3ee82448f371f6412241db8f96076a099c7b5026502763d1809c80131e6c00447978f2e00223c7c78f00110ea61f583a887570fac1d544998806126224ec403093914a62028528a07f09f481f500184f640027f1c5d91fc53f3e1328fce856b193c15a4fc188163f02257c40b095d3f2635f8fc89f4b102c7d24f8384fe3e0a7cdc3eb1f353eb62058fac9f2710047c94f95880e3e527bcc4071ef13e8e2eb8fa28a07176c28142bf84fa0afa161c27d05850b0613e82c08853101c21445af8bae16ba25ac40b096912b620584ac9e9709fc7a544fd8bb613f227dc5db09f514062ed8500853709ec14d429784f60a5a14ec27b05390b1613e82c4862309fc188431584fe0c5229ac40d0a690a5613d8294889f102422745798bb215e22bbc5d90aed15d62ec8574863309fc18c431384fe0c4a18bc27f062d0b1e13e82c688a31024228444d88121132224c4090891)) (q (ReplayFast.packedGroup 6 0x2fac5fb8bf10d063e34280886b087221d45fd857f0bc91eae0e68b7d01820f743d585c91b411eae2dc823918020bbc5db80ed16fa0f74060825d022a146c28a8beb17e21eac11c8c01039a1e345be83dd01820bbc5db83fb1a0e01b4558839317b60a0c6c48f699ea6122211cc51f022b04541798f690472036c3354239980604547b4826905e630041768bb7114a226443e877f07de41a42f3823904c643fc5588bdb07260594846c185038d414e16182bf0cc242d27b4cc03164a097c59290df022a21ec44382ed176e22947b4504b8afe05ec2f4856510c621e27a6c43d0a012ff67ab8f590741133e26d866a822b133c059910904d6300c5be8a2f039a26344c482650f02045460082ef176e03b487b81110b7217142de87a90f5e2fc45fe884d10f6037406a85d703c6434c1168bf702ba19f427990f5004e10ac5f59063215904566018781145e099426780b322123d345db811517d6412c74085c50b7a42345f8504b945e099460191091e9a2edc34991050cd5133e601910904d62df451781cd04ca1e0483485e710ea21dc43d8fbb110a1ebc2678c010f1a0bbc1fd8bb701da43dc089806d15620e4c5ed828310e60b5c3ae82c90ea5133e3c08a2f04ca442413590690bce21ec443887710962df40e68f4d0d362edc3ae867520a62fdc1e984ff17c212347fb84cf209544266018b7d145e2c94060825d221230041778bb701da442e08887af10f6437a884cb7d145e262e1ee898aa20f21b443b5105816628bc2dc84d91f9e13fc43d8bf70f5e440e0778110a01b19d4077900ca203218443a85e89f7f035c7df50d783a2435a87fc6771f4e200434d50fd83ba077c01350d787aa435a3d9c1e3045d045632180710d321ecc08a50fb84b20da417550f98f5e1f2a87bc26501da04443d7887b0bce1e0460150f581de09940e685e70bd216e42c48ab104ce0594118822d016607840888be10f520ac47dd90eea1e7099c0b28fe10451439e0ee815d045943862f4905b03653d363c382651e9a17a47e790e701664382878c6f50ef11ae635c8778a1df19f416d50ed84d63fda875c87d0bd143a63a283c4a1cf07342dc8f4520d216f4123826717fa2ac42bf8bfb21cb14ac2d990e38ede15d2834c1cd0b7216f4834822ea1c303b433b900ca1730f5485c50df8b921e042f350dd90f6221c3d788751f7603b433b8fa910e60a8c08950db8ee20f1286cc1d121af1cdc1d550d58cae0b0241bc5d9106d434e837849f020a04042d88533004d43460378112a12f078c84b50cfa0da1a6a866c26500de1624865c5e920b606c2864c0dd02de08aa829c78720a63f3a863cf5b0bd143167dd87a8a1871cec247859ea1833d641b950bf81ea13ca4c5c5c9131542f63a385b6a1771ba40bf8568a1731cdc2e4878120a541fe33a907ea16f00f407050b583da16d2859c75321631f5c46350af80ca42b620d8482a15707642cf50a9849609540e25025830a0dca44bc0551f5d1eae03288970f561f3c8128206a14f05ec0d850a583c616d20e6c3f50399428e31a844ea1430944091509f83a6170c84ec7350b3d426e41388c4a13302bc2725097893e16d284ac6430d31424e13381650455424625180b0a11b2ff420d908d17ee423e24f84fea11b099407786750d3622643d88851022613cc032842b090542163bf90851f9d415e4478fbb1036415c16d42438e6e1d4c12188bb1f760b6a845c49f211307b43a385b4a02f405c12f85c903a61cd43a988c510fa209c2f2859f0afe12345fd9087887213f234fc7750aed1a6634f87590d31421643b887b110a221c3a9875d0d35420e27f82f4a1033ee4103507f81de13c283ed06d0d3941ee05280e6a0f3081c7dc85e69ed30bcc6004f5f8f1e20aa0e6c98d1312300c0e68f5f1ed216e42e285bd17e22ff40f190791562099c0b2822b01ba03547ab83f1038d41e63c0807304c6162483c8a2f0a3617a443c887b0f861ebc08a8113016608fc0d5826b029208aa83cc58904c61e0417982ed18022edc28c88a520db3d242f44f699ebe073460183c907c62df45f087370f023da4517851b04ca41ae82985e6a0af08f41d55041a0c60222811c7370ea53d7e6018b250b923d7a7f4c6750d393d7e59281cd18061e0412f8f5f145e146c03885e716fa21ec06087af02293d7e3c082f305da30045db8519114a3d762f38f4990fa2262465c7b302251fb642687a88fc719f416e47d382261cce3d9869c8dcf1e54417435b8e6a1672101c4c11cb107361f881cd04d62fac601898d13123d7c1f88f49039b300c1f88b25039a2fac3f68ab104061ccc3c085c916fa09bc12f86a507921f8c51780c106b6019403d8f5d0fa630040a482ef038e2edc0c2818101da2f6c14a8315112e0a0c6f6906b0f550d6e39987810b922df4060826f04be0f247db81cb03923e745fd817702922f6c37387d304160a7c3e887d510262314836835a8fc71ccc179808305da30047db8bb70cee2fec1f787530dce22143f1420387e21fb45588beb164a300c2e48e3d16fa080c51780c11ade21be27180e48407020c17681c91f3a2edc7f482028fdb300c1f881cd0e662fac1e483f307d221bc1bf8bdb164a300c2e4825f16fa06543f690412046232c51750238f0201e481190569ff3221443b486f87e20fcc5f58195164a300c2e487ed1ff2) (ReplayFast.packedGroup 6 0x12c28f2c70b0c8d478e33084b2a39b189423391cca3c30d7418a41538f7a054a8efc0ad015e0f128aec6fd22b90a2e224845100ae122a144c27505120a2c81d51dd82621ab429451dba35e1f828ecc6550cd9475e007801d01c5475600a80e28dcf1b9c29351d38bf6182433651d18e1a1b428d5c4db2355473e2c9849ca39b01242748434909321241d351cb8256054a163c609058d472641e87d8a38f17dc3008668a38b17dc300866c9f5b19547d65197905e1aa48cb51c38db61c9a8e0c70d022946fe30486dea37b0c4c1888603002e0a728ddc095019946e633080af058d45268da914915bd46de32783a6a36b155c2be8f42a1d743ac40b51b389123e528d6c617064e46b28d8ca5d0afe27d28d7c0f5048946b635491a6a35719547d251a980ae113a8d3c70b0da146960a286bf0631468e01d8428a3431384214519f8d6a0c4a8cec471082d466e35681310a4d46660d28152a32f220c36851958d521b428c9c16b038d464602a8294a2e716148b9518f87d61cdc3ef4a3ba31e147c2858a3aa31f29042868c3c97bb2c7c5f683d517b91ae635e86b886ab1b9417c837d06a946363108f78a317061c0e250858b7a1cd43c0825f21be0f6c842518981b609a41174fc59f8a104a7b1c259027e3d8a8c3c1ed0e8e16ca859c78121654616131806f0a3643828c1c0f701f2009a8c0c07d00ee009a8bfc1d10e6e0ea28bec7810b7a179a881c2650a1a440a8bdc61f0ccd45e6132851b0bd145de374817f06b143661ee82b121b145d62e48206a2e705ec3718566a2e3204c40e516f85ee1b0c1a6516d8a162a225fdc3d517f51a563b08694a2d7206444051699eb2009c1838370a26744cc28c850b187d459e28c850716a145962858b3ca10342042f2514d870645328aac38302f21b941ac5151a2a245528b1c5890b0e29e26b3c1ff0402359a8b0d161175616fc58b51618b7a17245884fe98c823fa28afd15f22c215f462685bd18a9458659c85c91891457e2c3857b18f616f464051518b1245428aec1910af1432e13190caa2b716f453d51598e6a41aa8abc263036145568a98c470b162b4a8a9c57d0afe2b628a8c5870af62bca8a7c6e30e3145360bc913ea297077411451498b163d0a09fc143027e09625aec5c50b8e16ec5ae51478a5615c28a2c1710451450e1178ff703be0b128a0d02d030a0cdc0e3513f8f0a098c2c590caa27b07841f2822894b314542828a58a277078412c4f4d820a1a0c7a6513983c20f1289bc1e3094a16d282ac2671f56415289ac5d321924424013513398a2141c63a4ab185861a1c5584a61a26629842868c74a267147c2858a58a2631a3c897c1070a0144a68948baca25b077c848c10121213cfe0bf8f3ea257028c85551298a3e2872855c65705851cee39d90aaa24f449c52c85071485449e28d850d187d414e28285150a2228ea6c4cd8903da414c1e2479d8b961dfc12f851321be1e7483551258186097428a910a9eb703bc12e850d221504467ad8110a01b1e1c132900ca24705fc3748245102e0d5a890c15902d2009a87cd0f90221066613281130f521ebc3cd887b033217a288fc03701bd44762958574a23715fc0bd90650bd14466299854ca22f09541ba5115829e096c1025113865a0c9c1ab4c0198020812888c5c90b8a2d2a887c3171f061afc2d9510d8072021a427c84f10f544260ee815d0455441617c8f9aa1ff0be41d450f782720c4287ac1910aed42d60c38576a1671794842cff90ea1090e1588242a0d71e048354eb586220be475a5069881a102c2d8505f8d6a3f7280bc1e104593eae2e9824f0306060484990c91f553e3611f81129e7f1ba41ab4d89894e07ac2da4d47802e05d268ac1e704b1070e0c281c300ca044a3f6c7ed0225341e2da8251111530a639b87351851300e858820698031f544104bfd850221ca5fdc1d10e6e42cc1034bf78a3e42123cec87b0eba1e725f8c03d01bd2f860c38f9e96fb09442da4a2f8a563dfa4c6c7e90555262601984150f57033411cc7a7106507363c9882c822b08e46c487ab180609ac08a87ab17f608e42868bf70bb614545f881cd131a26245178be103c23fdc11680dd01aa1e3417783fb17fa0964082802702720f0c1df8745058528be51783d316f928be51782f304712fae1188f3f045e3e340914a2f98061eac13581150f562fec11c8a2f0a2a2fc460080d501ba14345fb86830a362fac0e6898d13121e341fd8bfd1a0e0944082905f0459341e2ed850104b210f468a4c01847204543d58bfb0a1a2fdc341851b17d607344c6898904623cfc11790691b4214040ee81df021a10f401380391a8d08e66008239145e341c5fb87ab04d22fec08a81cd131a2624289851917e22fac06d8fcb046208bc7c6c03900f243f2683c50b02292fee5fd8d071b130bcc5174bfb97f62fc408a85131801341e08a8bfb0a2a2fc25fdc5d30f552f6e01c9063004d2ede8318084964b3fe42f24ab18cc2222a3d5c7ab164a2ac460181cd16fa17241ee8e4f05e6300408a851309c62fc2558cc030f5607341798c0116fa2c942e48ab107ba393a558c78104e22c9408a85130a32142c5f88beb17ee03f47e5808316fa2ac41ee90168f5728bc59281cd18062df41ee87ab0b9221bc72747ab8472300412e81150f56092c1378ab10a36143428a87810b92))) (q (q (ReplayFast.packedGroup 6 0x15860a485b90a9902d605a8cc30346324205ac149049a095c0e2923f0856121c65c8c830c3200d420b88330f421ef44158caf0eda17643bb85d70bb62b4c56a8ad1121610bc9298c9b016a0494095812919e633348a986b50e5a1b6c8f040b5885e10040a880f10f1e097c0e984970b36323464c8cf300ea158428680b521f1166e2af855919163dec2cd4c9b8292093412b81c50bb62b442eb8ad50bb200d420b88330f421ef436185390d6614d464d812500ea404c0a8850d210a2b6a929c1490bb2175c2dc85bf0a9a054435981250a6949462158480a49f1ad436f524d8c3a48da925d14f2493218445452478c3a3f7491ec6090ccd47c601b80552479473e2c991f1239d1c4629e872489db118c0a88fed0e22074c12f82450f361f8443a84ed0bcd48d600e800f01bd3d9e09486a91ece46b28ccc41b01c53fc62e9822a99c317dc300866699630bcc3334ca789c219b25d5c35d1e9522360959198911300dc08e8088907b14d42a844378076490a202c03701150b3665083330272482c1bb84bf18e6331c2ec85d7193a3324660803d235632f49208405055e195c05182c5075a32dc21b8caf107a05d41118cc50b261d2c5d58c7d15f20b340bd857f04c606b43e387fc907b06fc1518c90880b175c8d58cbd1962193c13b8617241633043538405007a0ccc09c87dd0fb220ac444883d194e08840ba81bf19863244385888d0c8e32e434984e10cd5329e2eb91ab197a00f4199877304a60f1487b835d195e0a8c64881bf023a021402b8cbb195a32fa25fcca118e6331c2eb8541198232748d585490a8e32f465c8cc50c3212fc208882b0fca215491a8cb3245e3d1c670835d195e189c7f8877304a644ac653523981460b0a7f8cf4706ba32bc1a8833b04fe0b4c7f8828f192201140df811d201248e2670cca106761ad43b6877719c1338e6398c9c992f33b464b8ce2a47b04740425239807a1dcc12b82530eee04e49178f47004e0dcc05181bf078a08840ba52338afa162c55651a18c3e00fc8d044af8bae176c26a84ae9907118c22c8cda96c3320c5b0523182e20392904c5bb190931ce6398cbf243633142ee8cc2a3fb0b2410080ce839b073420a50478d4e1b427a1c01d02e9320e2df8c8299c31cb47ee4ccf827205d2656c4e90c5532ae918882c995318646704c73994231cc2a28ca91e864824663854523fa14ec6608cad044a0fc42a38cb5197e33246558ccf08d61a9c823831b06420fa41d68cb2995b482429d8cc1198e15148fe8cb70a8e32b4664882f0d4e220c91c86d107b21b3a916c1bf010948262a28cb8a3fb186465c4f43806632e2654cc731952328267ec6570589338620a8cd188de11ac6764cada42a10642638ce6995717642ed8cb91992330465e8cb107fe186401986a7242a09dc327882b0fba189c312923c9953151c2a28cc70eda1ddc2ed87251972332465e8cc30c3200cc04b84c1242a1c2c4198ba30f4e03342868cbe994f0fc41e24ca58e0247f2639c0b3049a094c9168c731956329c1158555098632b4663876d0eee32a4392870b19a2329467e841b19c1329623d8463191e485c6524cfd8b7e2cfa668c5d90bae31ec633857b0836313264bc5d70bb6117c2748c3a98e748b4662920924663344261853f198e1db43bb872518e614fc2ec8cfd0b26325c923841b1e860594670c5bf1695325e23d8463192e485c6704cfd8bb2175c6338c7b083615ec9234c738986175c2ed8cf30b26319c639841b189a141c6764cd1998a48b49049233098614fc663923919fa33e42c985d90bae15f42c38c4308363182667ccd10e1a1c2c6674cd199fa1c4c66852478bb2175c6268c4722a616fc0b28b3ea18f14340778265218e044a904ccb9245a33146638cc9241248e63858cc2a41300cc30c9209105a1e4c9209238a48b00e40df924380aa022a920c6270c4a48fe2ec85db247b32bc81a8cbaa47348e42a5523b82720c5a91cc5d90bae04ec29a86090bf61864661846f23f948de32b8666a45b48b465052358b264772918c7930c8d48b66628cc70a9215049168cb1246248ce67485dd19cd48c665c864f098618640198419105620d48e78cc0a45f1ad409c833b062d48b62a480b30c3a13948f65005801e4012915c655096948a62858c44a44f175c27185d4a44b17c424e462b809e18ac21a52238d5a149a910c58b18e12d3e2eb85db09d2164c5a7521f84c61e142f2921d9a1e1c7290dc4d723f141760bd82630afe1e0482e85e4a4330e2c45a4fcd80ae3f3290bc5d90bb6015c23f844aa42b130420c52138afa0452908c6090a69054e0a98832a41f02bc33084b4a41b1ad418b40f3802a037a078c0f101e61e3a905c5d90bae3f22904c4cb0831481e1f3822c94eb29d42df85c915f143be07a90eea40b097c7a485e6a407219c4164a538bb2176c9018a490a0a294a901c5d90bb6143428a8c56a4031e1c28f8fcf1e933d2434e51ff8902022a8fec6470d26199a8fdc3d118593f262068fc8a3f3175c2ed91f78caa12b28fac05708951d563c08754a2cf1d1c0f683c4a2cb162c2e287191a1e1792851c0612145456e8b39165166d29d68ad8a74a3e71e2439650a1848e42828d8c58b2361469e30b91a6a39f025c26191cea3e317c429451efa30e12d28f6c6570cd947ae32b8668a3d30b7c85551e78caa) (ReplayFast.packedGroup 6 0x28527dccfb90bc94abe6e492af1d2d4ad67428dc1064e388a959c3e106320d2a958c05709f94abe1938e2a88ab115472f52998a324a62956c4591d054aae1348916a5533e440d8445988b23962953c17921954a960bc8cf2a1d71e1487552a38dc615a2875c26321d54a863c385e8a53318fc94c529fa5061efa94ec81306b14a6e11f84f2a1d745542c590ea88e734ac72c84731d054a662c3907ca52f04d40c95295876e0962949c6e507061c7283ec78720f94a4621c8690a447160c5d34f758dca05e47ba4f739ee606c241fc7870a32488a23ec83f08f94a3e2c58785251b06c47b98718a51706441b95289802e021a943c58922f13dc67b89176a50b162c929528390220d62933c14124cd4a060e98c0320e1082e1d6834a8413082411a820a836714e47bf41af836608dc0d7527f8476081264dd26f00c21a3c64d527d97ea1434516527b80ba0a6a93cc39f011949de1938db4a4eb39bc6df83271c3d49460509250a4e723341ba489b8f0a46ba3ffc7ff113549c60f683c6a4df01847d748af80ba22ba936c58b13e5295e52b8505149949ae365914ea4d307b40f183e8a4cf0ebc18b52658b12162c62852638b9a14ac2a552618efa1b2c38c525f8586497600680150115496e02a805306e949663c282630b1617a2079c00b01e5495e74283211c4549562be8a8aa4a72a3c2bf8ba6a4a3084c06f51e1807a4782911c589219522be1b1829a907f20fc457521d87660b1290ac587150947fe09c8314a3fb089c07251f9826a05d28f0c22102ea007406f51d1827e14d28dac16b069d46be2c3919da43a17a28c2c6e50e3945fe2868ba0a2eb22ac44951598146038a5c4c3cf1711454e09e8314819f015c226400782aa001c0675141802a0b0a89bc0ab0585283e4fb8a0f07aa287a870c26321c1446e131911aa203185c8e84ce98b1233a287cc09523f943d62de9158a1bf16248c2500d8a1e4032866c25f22e943261c791409b131d1c6c44fab84923eaa861c51b2199325628d8c9498b3099462c5097823a447a25dc57d097541ee30e8666a09b00cc90a4f67864e3d9a7f2c3ef235d3e9e0ec90c29ef7174c8644f1b87de3e9a789c3d522fd3c462e891369aab097c86f4d518ba2425a6a7c45f08d639526a6c03f09aa41ea6a5c61b233934562d084b297d709a45f54cfb8946040427e4cf58dfa43d261dc5cf187533ce3728356909f179c42784f2987714ac6774a5594aa28fc2868c3a9477327c51d4cef83c616ca52ac51b0a0e2952674c07306fe455a666c05f089532be12782490455327e28d85190a0e295a64dc62d0899326602d8258948f144428d8507148d325e28d85190a22293264ac5150a3e30ca646cdc50646389a645c26901f2096222dcc951916116c2338c8c991732546458d4d08be353a64acc9708b632546464c979916352a64ac45b08f23c42646cc8d1e2d116e236845a88b311642358e6488b711cc22d8f1a991b11e42308f129917322c6ae84591aa1322e23584551aa9320e1998331045931f67ff829b03064132639c6b9062d245e2ed80fd04b1245648a89170c25319638091b50b162b7a261c57d09853186343861298b303b428f81111f9d311e077850f0cea13ca2d2c0ad0b4a12ca621c0a305892d56136889523022d3e2eb8d1495ab09a406d8fca936309ac1fd490b8db61caa3d0c67524011d7e1ce81c68e73097c10246e784ca14348be44c38f0a453a180c6a9060112ee3c28263220245ca257c3271965001691f824d04a6175c002853d095e12ec64f8cf318e605242a1822b19f607f437384c323f233a2261c59309862d1a373cc7319f607f46768b4f09a633a225dc0050a86331491f8463095e001412682530b7212ec2ac86e70a9208ac39c85d90bae171c2df8c608e7317642eb8b450b762d52373c5590b72176412682530e721b9c2a4822a8e7315642ec85d7083616fc62146e788362ce225dc0050a7a1ce2257c0050a7a48fc2a184bb09c2463437384af0e73177467544bf8b7a2b9a257c53d0a8615248c686e7194212bc2ec85d70ab21d7c25f873919cd1d7e2a482570bb209342eb81c50ebe32540d18adf0b762bc23afc5d90bae1ce62c98c610b8a31f2373ccf50ab210ac2448cef097f047452944bb800a150c67d84af19d214f46798593247e10ac25f84bb19d912fe2578ce90836325a25dc5d70bb613a425d8c58800b48fc6418005097d158635681310dcd10c642a8526800b32e491f8c830856001466184810ac2482c218812b1981166e19a83148863482c30c8035082e20bc43488330f7a20ac218923e89db142c5c7443190aa1e4420092410bb2175c65f8c89198215647f684310806310c4d885270e0a03c402685dd0e7213b22b0d23f198632e46418619006a105c4158855197e32cc09485610a72177466245619982156491144f1825604a466644958b3a1d7c3cd419f8726071a05ac6b30a69001665780b5247e10ac2ec85d7032a00143598535001e01548ff4005998615fc2b08caf016a015465c923f0292320c30c8035082e20b43c9819f10561e4492084310806012c2a68005032a10042ec85d70b16191c33a850b0f0e179c43a8877109a221427892510116310c62380370db612545f385d3029e2ce224ac6c30bb2093412985d7092a123c3ee873918ca17547f283c90451)) (q (ReplayFast.packedGroup 6 0x3c6e3c393f0900310e489847158c821e0c0768fa910023c6a34ac7830a3e4fc443c887b1156221c34a8714a7e3099428f85e8a4ef49dc70053ef8de215da9f6c6310ef14fae7f0822aa537160494d40b58aaa02d42a64bfd9f762ff29bfc78326fd4a6e33a87830c7e1a74449889910c6214494d53e98c1617f433353e1a7c213ea9f3c63f0e394c4e3039312a7cb059411653e38112014402b8500a6bb09fc0c0818526b94f86227805b11154f7e02b8088a7bb09741ee80c125014f6e3298666a5eb0f9c1cc89b0a4e7064467a8f7f22ca49ca002c005198d48163c392048a5b1bd429652a587064a92971c6f525c542fe33e90be9a9700bc6a5528b8e7e4bd238fc6f50e3d49be37e928aa2cb18d49374f118e863c427b1c4091ec5434e3be9164993741a4869462f8c5e326a9ecc6410c8a4a1662585bf1679495674782a11bf1494e929928524a94f5e3c285e49bf715b42a544cb854237ea262c4cb098a36529eac00f002e022a9e9c613120215fc4a653d19732142c5ce53cf8a3214442838c5aa79b004400c808a9ddb3c2c2358eeca79706e412c53c9887233d29e3cff509c94f1670682c91af14f0e02a93988b5702b42d581eea78335cc0fd8dbca77f35e425c8d76a77b35a41648deaa777186c20853b9806a37029dbc0a509b6039a9d1d3a31a614ed63178296a7671e1c7aecf5d0d354ec63548033130d13b62768b929a0734441508d029daf05ac0e44d3d9dae34f423c8ee0a75f01cc0d853ada6362b5a9bdd37b186546de04d91b69c0f381c1648d72a757142c58653a99a024e9e1648d1ca5f3187c97c53a59b020a8c6b453a39d260a8c6fd53a18c363a5a6face79054637d29cfc34f06ba0d329ced39b1a66346c1508d20a7374e6c152829f1bf94e6e6f782a31c7d4e663178faea72f00bc4c353958d4e261a9c9ce5f1be60a8c69253918d4e1b4a9c7cd231ca20a8c6f8538d82d6071227ac4f51a554e2e7508ee1054634f29c4c50518794dae9b58c34a70f38541518dea89eb3a0c1518df6834337140d08e3a81d313d407453859eae072a9c1cb9f0b162a1a9c0c81f100e43ba9bfc63f0d394df60e985bf0e714dee2858c2ea6f315dc8a8537785620b62867c787219d45d68ba8696a6eb2a3c2c48b94a6e7127c27e537181a603647ac536f84920954091536d866e15529b5c58b159d4da62c58a6ea42b162c90a53678812101c2415365828a15429b1c73703a24b5e96b8752a6c344742ea4f1983ce3c62769c4c11da54a463169290a5ef1c7c97b535f8b8a179a9aec3150c1e3d5a9adc24f04aa02c47ab4cf399e608ec1d4535983c6424a83cc26520f14d5e5138507144941e606185c720f14d56466915c9ee705ec7b9914ea6a705c4118535182e24c02467c77d0b16233a9a7c585029206b29a6c3890b1649fa7a7cf4f21ad42c61ed90b09dbb3b6c3858edc9e533b5c794870d1e4d4d2e442874ca33b1e14371857d23394d268298a4714714ca6182932907854d1e13287850a3646ba9a2c44500c54d0e2838a5a907b173441e51b1832a46c29a0c13b0a954cfe1e78b2ea67b0be497d531b8a324c6a592c5c916494cee131928ea4134444636911124113c6629985b69ddf1ad418a4d5f81fa13f26a9c52f0ae935266a4846188c211e422f8d5288c3357c2308f1c9a93356478c84671e4d350e6a4846f08f6350a6a4ceef08e23522755ccf522a137567658dd5064e3aaa3abd2ef0ead4cde99b93398b0e15f44da533793aa15ec4e053358142027c12c533380b6113294dc6e3085a4a6c2b4465b8cb60b0a998c0ab04b14cbe9978c7f0af63142997c5870afa3112996c57d02fe3df2995c20d01cd3e6e17b8f9aa653093c1b85327881a101c2a54f318e1a3cc2992c5cd0b5d4c8e3be858b0b8a1792990d0d91e9f3d3c81150b18e6a170c0e990b097df17142de8beea5bb1b2c3c292dc9efb16fc0e98f7ca63f10348c389dc9f7317247dc90cca63b196c160531b8a162b4297ac5cf25e94c661458480a62f0a0c8bb53158a364b7a989c01908994c4630186090d2142c610290b11fe54c3e0e88fe4831b0dc41b7818d1f5d44de1e09137078549fe3c0814f0b9249fa296c52d0ae94c3682d85e4a617106c2aa5309849e0f1a298c531093e16ba983c03d02e94c163288666a607036c980c5d304614bfe13d827f06dd4bf6687871aa4ff096c2f2887910ee1f0c3e7927f03594b7696e85e4a5f73c4c1ea81d118014be6328866898c31a2c63052f7a5de184a97ac53119dd4bce0b58114a5e315d42b8818f08994bbe20684090ae1240647f89010c2525664ab89590c254bb61978e90a5d70c9c71352e988a2017c1ba52e78b0e15ec5d352e58d7e15423abc66f0aed1c7e2968fe28e371c7c3ab871aa5c714b42b845e18f021782970c10904b117862e285e0a5bf28542838a10a5bb21e443b88ab110a1c643ad8ff2a5b7029c1614ce982f233a27c8cf9122ad4b6639a81d30ea24b5e8588204a5ab1cdc1814b25964a408a969c81306ad4b460bc8589259f1e0486552cd875a0b025e2c50d0a2a2f12965c7850bd14b260618b08a58f007400b8108a58b0c147c352c383220dd2960c25b0efa17242c58b250ea9159e0bf8566a57f06fc24552bd8ed61dd439252bb80da4532810d0210bcd4ade28f92b6a5730e5439352b78a16) (q (ReplayFast.packedGroup 6 0x4442f3424387a6090aa82c40708121202a81c40908164e423e9c78301de143c33a86410fa554061b2829aa9ff19d4a7ec2652765432e0bd857f21953d763c3850b1eb953ee12383faa9f305942a654f38c1e17f4203840d0a9a53cc2a553e985de4fa2804d00926cd272e286851f1395277633a89dc9e9f0f547a749dda76617242df89dca9ef3a5471483211c7953d633a90cea17342e46aa54f382e21b7aa78c409081a53be0c38572a9db1bc497754eb87aa408aa74c68f0812102c0838502a9cf093c124822ca7231a0c27d4f65820e3d92641c3c5077e1d9c64193f0a073186c9c8418d8de60dbc81c818ca9cb07740ad822ca40f09ac90354e3872e4232a70c5132765537e13188cf22d64a92105c20b069d53765b1838b14f542760ec909c8ebf061c3af54dba9b6372c1928db6a9b70c8c1978e2ca9b3161c2c58aa8a9af135c44554d5a4d20ed47ec54d3830a0e4c1b986310dfa46a2a68c3931a2d08de3728236a10307442e383d101924202a67c39324dd533612f85bf2041532e31886f1235153262d18748a98f19443298778a98b162c0bc838322ad525e99a92e0a69b0f6c9a643018caa530c30e94970602153294ac3692529530e68a94c189ae15527a7c7810b923d3aa5fc4ff28cd45fe8bf8a1aa37f17e48df54bda58652ee0a28f7ea97323340f48f8504b202141348ccea96f062ca474d538de2354aa5ac7750ed61cb2254c101095152ce747870d1d2152c63c59296a95f162c54654ad8a5e1542a55c6f10dfa0e82a54c2c3057e197c1e154a78c621bc422854a5898e00cc20a47ab80661eaaa51c5d50b421542a50cf190ba93eb626d8faca93f37241918e2aa93b102421f871f0c25526e6b784c71c6d526671f870b1c81525e3599430895312a444554959b0207f46e454938a1a2baa954c58502f64aa49514f918afa0e2c0bd8f9125455246378872ca91f1bc42ba548d84be16fc2f3548b8a26171c9d95489a8b24fd27d4c6430f0e14642c48fa8a59709949654fd38e9a3f4c34b5487830a49eaa42d48500e201cc4f35485942201b454252c38dfa4b0aa41c439286d52063a283c6a2e30f3c17c910522e23cfaa33d46720694b269648a108cc302bc33082c2826704cc3ed53f78de64fda9f3c6e30b024f9a940c5c32501511e3c59446a6ab4d547c3541d857e0404a0e480d89a64762180c4d70cd90a3640682750d5204a43ee878f051a0c02a3fc0050d5d43c62ec90f0a8fb1ae418c4d158aaa34542a841e783ce14cc2d8547b8982104aa3cc2e51f5d51de2b78450a8eb0ebc18c541f8072507a3dac3ed02f21ed2883c5bb091e167a3f6c0ef0fda311a2cfc5e7220e167a401c7f91005228607788a0a65b1e149965473853e0a8c38e50798a2a41e2a38c77f204551be21c8d5e8fff0b2c3ff8696a2830a5c14a8601228133ce1e78cf2a8971e2ca25542789b6509a998c2bf014e4cc2a36c28301da19dc43990c5022551ae1c6926ea52f0e54379872c9da716242f44e578cee1e1c78d851f1e912e261c2838b022924461ec8b88921f244448780268557190415542039cae080c7384e57897a131c72b4ecd8eea4f0c1b94d95a52e09626c9cecd1b22365425c8d929d9b3b4c76784bd1d993b4e2638ed28473131c0198415019708e40655469a45613929d0c6192741519e7bf8f52a50733d48b2926ea35f0c1c1b65101a1fa08a211bc5870f0a19141c08283230a46bc4548237250541162089045220133466688cc6a72341348229390a8cb1a9c2945463806a36da7d0c61f1f4151861f88e1a99e70df417c87370efa1b2c67988bb0e9d33ce408881b19e5517e8b28107282d51762e4825f2165516e3788570a8b31b6436a8612a8af0fc471d508184be4202a2ac3391f0d4b8e0f592e2a8a7061ca28c2670389513e29585b09807300c3a8543f89f650fc445544d8c3a19b2a25c395136151260f687470785511e1cf826f07f551163788f9ea8871a2c2218500a863102c30e9430a8831dac27d52e383ce009a255c52b25c6451c2b9876f0df2093c3378613095616da992c4a5264950fe12884f70b6d50f61348fcaa87719542594b7d89f613f43b88b7ca17b07b485e4c018562300239fc73f0e86184aa1cc683111550de07e8500a86b0b7c8b254338ca619542d754318caa184aa17c6a10ef1217642e88a29087214c421542d8f124fd2a15c05708fe022aa14c03b08fe4f7a9a4c03d2691509e0529425807a038aa11c09f014a222aa10c4e101c9507e09d8026a76f1bc47f1534984424eda7fec0771ff9419e34190672155414e9a490530a1a30baa0ed31d2372222aa0dc6f30ef14aee28f92baa43309840369218a3c702bc8f1541780c2505a964c0c525915066554806d1449505e31a844ca82b01cc03889e8a8272e5c5b886cb1729504637c8576a81f10342979032a81b1ae418950d780da29ba600c1d11802435aa05c6bb0d6e1de22bcc6f50ef21aec2bc5409959e01b451c46af8d621abc3bc420784ba0f7406082068a631cfc298540782ba05bc819540582b605b481947e381ea1f8aa01c67d050621caa00c6ef0dda184a9ffc42b22614ff632b8c42a7f71e2c1cd93f0a7f31b8c2c2871ca7ef0e5c81253f58de21c929f9c6f108723e7c12a850085f70bec1ab52a382f6161495153f187ce26c27d4d06d1f51) (ReplayFast.packedGroup 6 0x275c39b8f130f020f5497d83fd9036052445d90110d861d42099c403056e04cc20683fd0ab235ea1fec4091ae904ce24a8133081610341fe85591ce50ff6204840b1cc504ce0fd857b081204cc2ac83fd0a8e36fa1fec559080e102472a8097081200cc2608413105620bc41a8883093a17ac2f88e6f130e0f6c3674133881210342ad85471cce025c0fd81f50af6097c206855f02660f6c1fe80330982104c745882b130e20d491243fd880e103472d4133880e103472d809707fa103401984c1082620ac41788351106127424c85eb0be217cc21784ef0d9e1e3c67b81328ab707ec2068dc2892b15ec204840d092a025c31480330982104c415882f106a2154441849d093217ac2f8864b0c9a156c77b84e91dfd156e12f85b90ab2156c2948cd3025604bc1028dd90f9a151c3ef8ef90f021b3a314c4070812103477585591dd1100e20181d308ae0adc31446ab81064d9a314c25f0812102c9f486ab0afe15ec314891f12ee2734a84826f07de241407686eb28820fea375c3770726448c4ce4629a88e244c314890c8d57183c2fe860b0c0a27544e49447122a16244da8629aa124022201c1d308ae0adc2dc860f0bfa182c302825f27d2241c48c89d513ae25bca2387350f0245f41f7867d01ea245443a8881109e1624435879b0fbe1ed42ce804d0c521aac375883b0805246620384090afe15ec48c8481266d24662038409288e243e240890c920f142c28688e30afe241417989df288e246a482c8f5288e235a471c9d105e623ba436c48113691f6e12287db0fc221b4a8344958812102c2068ef30ab23bea22bc2b70812102c20692ef0ae653b4a7886e10ed21dbc3ba8177049e092412a85b70a06115c24a8357102e238c48f89db139a24144a0825b03a63f949f48976920b53b4204840d0ae6095420592ef0eea140c4e6824f0ede16dc4ed94f1123e1b840bb849506ae205c43e82630ba6271c4f1850522f9238e15b8409081a4574a7892ef0ed215cc124845704aa102c3ba8503049e1dbc2db860f004a006c01080130b162464489890511fa174c8a2890f062a238a482d4f10b161024206857304aa102c97787750a06244c127876f0b6e24643708177092a0d5c40b825f03a63f949f4890491c7123c71047f1891e3dda24ac409081a53c4a76915d120e162c4ce445786ee0fea15bc45706360adca7694f10fe6183c2fe837c856f115c18d860f0bfa125438082b706fb1b7c80842b788ae151c24a82b707e2183c18d8025062a0df43878e1886fb183c18d8025062a3ac44c0837d132d0ade18d8013044a00940ba854707261fc415b89d70d960e1c72047f187264fa48188d16892b0fc422b831b0792183c01285fd0c161814205840d092a238c4bf8315062e42f415b89d5122a1bcc3f8826f29c51fc64e789d70e6a24f40e985b90292151c394877b04be4b5a15bc60f0636009418a85fd056e1b7c1fa9296856f183c18d8025062e0eb41d192670042101c009840d0aa205d49ae82b70fe2156474547f1881239ba15bc985003617f4010860b080e10242058e551cc632ec7048d750c36025c260864f209a20ac3f88835056e46dc16984e70cce09bc17992e0930b101c205840d0ab2396c7398d7b1c1e186c260904d105620d48db84e91cf925fea92897e930310242068ec30ab23afa4bfc45711c627543058605092a17f4307891512fe151c395497fa022275c361902f132e0c6c1e485b90f02545c2e689cf0e6a1d4445d881b220a268c4afc0210c1609bc9f481c705863f9c98448e38ba6546224ac457063606543f990110d8615fc24a47f3804a004c3f9449588ae0c6c1e485b90c1e0094205840d092a0c5c85e89d7139e0f8c49e814f04b615763c092d8892b101c70e84570792125449e85d30b9e27144e7826313ae35b426390f4892b065418d8025002607c40a78175070a373a22bd46328f608942dc84950aba0cf422b860b0c0a05ac2fe860f122a162c39589d488af51eca3182250b7212542ae816b067a0cdc0a494ed08ae238c4a0858b11f9238ea76895f2a46238c7588d8f0d4e00cc4c3870b1d5d238e1f088e30e1e38b24afd4ed080e3ab475e870f07c2238e48f89e3134e096c97d4457880e238c22b845d1d75238e229840902d6006c20380131d7211c40458d3a8abb0094009817529e2260a24ac3c90c1e0094009840b081a549419b8ccf125a0c5c85e89850af6257c0e9814912fe4d9c04188e304ba260410287cd092a1e6c2ae952692bf0fbc9f4895eaa4f10242068e66892b21ac2ac855f0929549620495230ab2387aa3dd01128c7183c01285fd0a8e549436f9463062a0e5437985fd0c1647cc3335463a8f6518aa92c33f0672518aa3dc60f0bfa103419f86df29da260ca9285591c49518e2038e1d2a465494a318db708ae102c70c8d6d1c4222347ed947aaa4b102470f5523881a3892a90c5d30cd9547e1298778aa3b183c2fe86de8fe708940ba42b58de60dba13cc131074a09e43f982b4aa2705ac2a854e983c20efa4c0c0ef2a262604a74895eaa3712dca8cc5fd0c1619b2a8bc40b081a175485e83e8aa2b3e0c2d74f7d8f023df2a89c0ed01ea238ca8489809f731e047dc55118fe20ad2a86d50d1a5d543e69793e9206254366fc82a31d1d542e3b787670e515426204840b1abd541e2ad859c8223))))) (q (q (q (ReplayFast.packedGroup 6 0x38607090b7006e462a367cd9d1e0607f46ed46ab84fe09f43a383c68d3717243a9462981d6140a307c7810bc9182e1f189b0844f0fbc11346058a3e1a6a2fec26b03c2320a2f9c855233517c63228381268d17ae28594f48abf416c9eb402187c653a200dc2632645004e010860b0bfa004c00d95050cce0bcc04440218042543a2aec3f1271d156e3c693f089df0f9480b442fa2aa53141519292881b0f548134409848e0f12203c0ed021d0ade3b383fa844f19f48ed41338bca00969a5887680430094203801308121034010813325de15cca7887690492152c2a6822702ea0d0c1a083fa844f008409994ed29e504ce09980210c1e17f4203840d044e152c2a6816b0dbd0a761bc9316844f089c09982b7053a24b49f4892920620e7c9fb893106fb0de47e842b7826617c415b857b0042101c206837d0a9615343618149081654144e1440b8b7e097c2ae437d844e04cc010842f08160df43c09447263e0fa2217c021264d0df61be840b853a04ca1bec2b702660084203840b081a153421790bd20d216bc1be922f039e1cc42e4902f132226ac4d082f902fe1ba41d4837925a62072217c2b70af654144db437d82921b0c205840d217a41a42d7922f039e1cc481787390f9a1f5440d88c50ea226444d590ff13410ade11381330042101c205840d127a152c2a686c3029205ac4c1825f056e275c2e4878107b64b644e790bd134648bc97d902f05f2265a15bc133081a0084203854d02d654742a5422782660084203840d29f104ce11395050265089e30785fd0c1618142bd8589122904ce4da857f1219008615b837d2a0a00842bf857b1219008615b9505266e04cc01093e9288e0e7c8188227212e4e7215bc2b7080e1024241842f026600847c5442f885e07c4a7894ed09dd10be20481330042101c15b909709050ade15b94f129da10bc486437d86fa24f412f813301661024205855b0216238c2af85cd1abe272428589dc8abf275c3c0893d04be16e4205840d0baa42f45fd89a28ab70df409980210026037a1bec1330446089c9f4896f016616e430785fd0c1618142af89d506fa4cdc2c5891525ea0e643c681c913a2020c62c88ee86fb183c2fe822306f909e63568278892b099c1148403849e071a1fed20308250bc6320885a853b101c20683fc8267546c203840909020a742bd8403138617344db87350ba624d40e98557266e15fc48685f104be1e0409982f7205e26540bf84950b72540c2f589af0a1a1d4c47588c505e23f944b34495880612542ad45f18792511a24ac29d02660bdc24a85eb853a15ec2dc8407081212042e985cd138624d42f589b6892b15ec20384090816142c28f8481135e357c24a455b853a04cc17b85b9080e1024205857d0afe15ec4ef891b137a174c2e6902f13c224fc4ec899b0f02097c0e9873507da05fc241808311e617ac2ad89ca8bd71cd412f855720d60f2448c44958f0e15fc2be85b90812102c46b88f5205e174c2e688e711f2236c47883ed02fe1ba412f873503a61254476855b89fa13ec07586710fb512563c3850b0cea1252201c29d0af654144d6429d88060a72277c4ef0b16174c47e44ef8ba62502201d4f129da0adc2019505085d12563f0887d291910be2c589c08807101c204890e856f1624a7894ed0b0e247a14ec60f0bfa182c302829d07920adc4ea93370b162454201893d044a40441f386de8807275c3be840b081a10bc85e85cd134627140e89079080510be2dc8494856f04cc14e89d7079216e430785fd0c16181415b891504c610bc3f9898320221b0c2779521127913be13187810b72102c206814f25b2273c85e9363134510be9f4896f0792101c20683e127f61b6c4d1893d0aa2253c0a48c00856f101c20682b707fa260a15bc2f7205e265c4eb8781079216e4205840d05f2268c85e83e3139e24f40e9873504be0adc19392d6856f097c1cf878107924b640a4895e853b275c15b89d5053a24f409982f70c1e17f43058605085e271427784570b162452277c9d50c1e17f4203840b13061b7c1ed86cb1ae23bc42608efc885f0adc4ea829d127a16e430785fd0c1618142e69337139e162c217891488af05ac1cc8344856f0a7449e860f004a17f4305860500261e2ca2393e9122a25bc4eb8781056e091c1fd839b072a260c0ba9031132e0f6c0a782831b990ade14e893d13ae4fa44b7813305ee16e4010860b129e0b0c1ee83bf2642268a14ec13305ee0084305829d0ab6260c9f4944b132e0be44d181e105860efa14ec60f0bfa182c30285ea8267183c2fe860b0c0a0adc22b813309de24f414e85eb93aa162c2f58914853b174c4e2855b0c1e009400d84070c0a102c9f4896f2896265c18a829d05063a6474d84c11b09157e30785fd0c16101c3028409288e24542c4886c89df0adc09984ef0afa15fc30785fd0abe247c2f5c16504ce404411486df049e0e640e3455f856e04cc277855b0c1e0094a92944b0629156e0b886db202113be2be857f1282511c47e43fd8db6544a099c1330afa04cc22b85b90c1e17f430586052672162c3c2891507fa27142e68495939e10be3c289d7080e1024241808311de4f744a743fd84be07c42dc840b081a12dc4eb85d5217a268c97d83d51e261cdc1fe44038d5623ba099c4570b72102c20684030266273c12f90bd1346) (ReplayFast.packedGroup 6 0xf2e13f845687570eac4a3897d07a6263a1d5c3ab079e0f644a543ab92b60f2c4d4437b8f0e19d439991028047008c177809286a73a0c13d8e37054237da181c41b090102667118e37063e3702049c5ff0c1a199a035d3a51a01008e1a9890306062584035896306fe024c04c864b12ba008c36d8e408133024c355839b081a2572049c35312061aac00c801101260264179837b11bd024e1d5830312c2024c19f83f30f810eae181896106a601ac4b1895d0742192a049c35312061aac1f389790126249a181c40b071a25741ca86ab07e20c0c1d5440b84fe09ec961896d056a0dbc1b686e10eea09544bc8353120625d42c2817b0d56008c03589630e6e1df420589730fae0d4c481806b12c60fac46088bb10c61f7c9518675085614044b5440b86a6240c01182f311be0984036838b25190d4e13f827b06a653444b0435384de1aac011806b12c6007c13d801108160e7c3e4895d02c625e449389450e6e074440c8f131042237c06f80c10fa21f5446287d712e61d941a986db1b1920862ff860d19612066035896308160e7c3e4895d02c6249c0e889790e6e251435580231042206c3ea88bb0fa2237c17989730faf1dfc3a747d1818243323e4c40b073e01ac32589628817102c13787c082c709fc0b183e706891f064ba80230c1a0e043b289730c8241ec773476580d6258c00f80110f1a0bcc1fd894511be192c4ae83e7124e037c0608d6e88171aac035896304fe0e64205895c8d5725e4035896307a62512011c02307921b0c035896304fe1aac4ae834d128a0f440b889268d57008c035896307962512011c02312ba25e43658975081a008c4ae89790d9625d4035896304fe09ec15a89610c970be413f83791c311036035896304fe0e544b0840b85f251821d5c8df00d6258c13f80190022386c17c89610726240c1bdc08500da348a011c023124e1b0c13f83e702e20d32181c2f30131008e0118978813325d44b986411ca1008e0f8806b12c609fc0118019003e09ec00880990606240c12d837b029205d41cd82b512c225142e4840d0faa2314a38897305e6237c06f808506fe03040368d0486f707c4361806b12c60dec1cd83f10d550dee13f827b056a0d2c4b0895d06f60be40a78dce86070264361839f288e01ac0f883e9040b09fc0b5834a81331b0c13f89750d962574049890302d60e641a540938b92096c4ba877d00d6258c13f827b07160814049896125860e344b6834b02f64d3a049c06b12c625d43be8093040a0264a6242058e6e41243e0409984f60fc49cd4093871609fc1a383ab069901ae469827f04f609f433d802112e2249c0e9830307c225e41df83c10b861cd4123824f0ede1d9c1ba83fb12c20ddc1cd839907da25d4481877d0dca096c0bc80930d861b14364834d0292102c10287d10f9a1f0c409886b0f361f7c0d492a522aa3ddc1ad80990c9601ac0988288881709fc13e8021124e102c4bc409384fe09f4010892706060f841df824707821d9c1fd8399120609ec127876f06ea25844bc839b12ea0ddc33d897111a6024c205c3dd1289024e0bc825b0dca1df41f687350b86074c3a892d91806230446288bb029a052c40988ab104e09143ef92a522aa1c5c7bb835b0126192c356863d05110c0e13f827d0042249c30885ff12ba0c0c1df83c112f2091c3b383db07f61aac72986df08160e7c0a78902881709fc13e802106060efc12383c10ece0fec4bc86ab124e25741ed867b081625c2355c92712ba0f6c01180110d9625d41cf890302ea13ae0a78dba8607257413f827d0042249c33d897103a60f244bc85c30606240c88a87d707e213aa181c95d12f20f2413f827d0042249c33d897106061b0c3658975073e1aac275430392f21e0413f827d0042249c12f867b12e21cd42e189450792074ca2e83030816300c8428975029203041cf88df03920bcc04189730a322592181c67b12e2074c2df825f0c2217fc38087850b0e15f42c5896512da240c3b287c9079225e436f89450e6a4b6460180c9029225a420d83028f93257430885ff12f21b7c1ed8e528ecb09fc1f084568d5720643eb827f04f609f43c5950b056a1ca41e089610dc21bc446b83c912da25749be817f222513ae33d89710e6a1e042df825f04fe220446388710bce1d447bb86c309d625d47f9895d07c20d1a275c48d04fe09ec13e878b2a160ad439483c712c21b843ba825107da1d9444584eb12d519ee0f686aa875705241d5888104be0e6c1cc8975119e240a1d5c25f0f920e341cd839912c225d448181790b1606b2181c27f0aa21554291852b0ba625c449389790e6a074c2ce886b11760c0c4ae834b07360e644ba858b12050c0e3c083db0d350bfe24f8d0685b71a2417542858de242d40c3826f05e60e7c7db81c700724f7a11ac58b25b9075e1c693f083ab03b439b82b105961ff43fb87fb0f623eec40d88c305b60b5c1d583030eb219e433d8285054608d40ea81d705fe1d3c0878617017a40ea471c2b10cee415c34b48db84b63c4c2e4882125f621f40d2860e91af1dbc3b483e129f60f0a187c30f078d21b63c291848e331b940bc87c3102622ac0d692a50e3220ee0a4916e903b1fec40f47f387860efc32f92388fc34fe492492a28fb7088c05290b68f6b3e3c20a47538a3e144c50947398dde18da375c03b0111)) (q (ReplayFast.packedGroup 6 0x25e601b8bb692ef459467a497592e62bb42be8ae892e715fc91049718202041446a496f86320c5419c916686630c6418a833122cd07b60f6874722ce0f0c3308233217925b6295844e92d7030488549698cee24f24b3c2672126059420149658a5615ca103c7cf040d258e158938121b1258633781c492b717440f1895a92bf017c64c45c38b864f724aec9210455256e134907292b30d9437f49579ca60c9c70d4953820a009a4a7c38f21192536133824f0452035e06880d70cdd1f262e781e30f91252e8b284ff282d252628f826520ed135626a861f23b1251e8e48434928b04ac294494381424caa4a0c25f291524fe3ba876b0e4d24f62e294e09197098403788cb26fd18b631693ec926b0f647f949338ba6078c460849f01ba1392009c013291124c6009941e925f004ca2c473f80261cfa255c013095524b600992e29257004c88049298026501a493c0131f7d248600990fc923f004ca00491b8026501248cc0132181245600993849227004c9b8490d80264d6a484c01318c1241e0098b549203004c5f548ff80264602472c01323052386009916891bb004c82a48d580264482464c013226922b60098fee9043004c7d5480b80262f6a3e5c01311591f06009901c8ebf004c464469b80263d62337c0131ead184e009866e804f004c01345ff8026184a1a9d233022909ce26b91f683ab1aec2d1853482c70d4c0b183ab003209ec00881d5104223741f885ff12ae09cc47f808506fe1f022ffc3ab07e207541a9827b070237ba139c1631042237413983ab00460f9c491825d07c2252c0e8895b0e6e03b41f983f107ea07541a983c907de0e444a6817f0f361f2c45d880710e61d6434d440d893e1f5a1c8c6f10ebe0d0c39442b58de2470a139c1d502c6251c1d583f104e507561a9816304fe006413d8011129207544a389071a2e0ad447f83850bfe0bcc46e80850f8107560b1827b12920d4c1d58019002210340ea839112ae0e2c2ff82f311ba02141f887c180da34da2ffc16312ae0d4c1d5827b12a619041f88ea2881b18442ff860d0c0e25240ea890086a71f04179835300460a0c0b183ab07920064008894903aa021420647c186a6008c1418163075609fc13d8949120e254c96181d507220f9c4a688ff12ae248c12d838b0f0619049cd88b4872309fc13d839105691d9623594a48cf70ffca5280331ebd0df61be89bf0afa26ca1bec5870af6274a17ec82b05fa1e3a1a9c0230506058c13f801904f600444a492c3129a241c68b82b511fe255c5c4858506a60bcc042938a86a7008c141894904f609fc15a895712a6190471f41d584fe09ec1c78d1682c720840ea890d00460eac00f827d00220f840b1876501be0d4c14188e5132624bc15880c11ad50d4e00f801103aa2434011816301be0eac1f0827b04fa37ac6b482b10f8109ce011827b06f907561d583f1121a0eac1e4802304fe007c139827b04fa345c410939d06a619ec84b83e3101623944bd88d5133e264c15881d51c29202e011828304f609f46f78deb06f2202a33dc27b04fe345c011827d0cf60a0c6f78deb1ad20de4470880b01820084495467b804609fc13d827d11ca25ec4cf87811226242492a82b10bba264c010867b125e4f744cc491391aa0eac1e4802304fe09cc13e8e3f1ade07540608993004224ba487d3871a39242613d827d121124364838011003209ec9ce8821010924266f582a11c29241e1f883aa920b020c8d149038b6651a247ec033082523ee1508cc691f31bc48f948cf84be233a3f8c25f1f7117062e087f08be31b942f848f781fa535a47ac2631da523ce3c193e691e3098c7d442fb948e414a0bec17d05f5058e1cc8162861f079418748ef8c6251da476c14128e923ae0c18ffc91d306248d748e789a63e8246fc4e323f914c62e6853089531a1c25448d980260b4c0119032907b20f42aa48d384be4082467c7811649230e13190d29183173464d488188a64c52413c3db24fd11666a784589033096c467480b804625f415889468faf03f444547d58a9213923e8c845236d044628a81108f93099c9f247b3901621c21d5c5ff0c1a32c41d5473384920fea1e5c26b0f650eae01182d305ea008c00c827b00221e3439983ab12b623743e48265032a021420683cb12920a0c68d43cb80260654308827f0bfe183413d8607258625349e983cb12b20e5415a43cb82f61e041c586e3251e455c3a5930c87571e34011861104fe00642ff827b00220eac206808504de511c1e583fb0dbe06fc7268e531be2386c7288dbb05063d9a3b2c27f04f653421d5c7330f1a008c00c80110fa20eac1e580850eca075c3ea8283133e0f4c4c947d584f6346a3b2c01f0022037c3b28d0107a61f023e8c02304fe007c13d827d002200841e083bf01be1dbc12793bd06ea1f44141899e8fa3008c1ee8283125d1cce13f827d0fa2237447b87d507ba0f4c39947d18f1a09fc13e806d0f921f543e889210796263c1d583d70042250a3eac06508191f461ee83d907a61f4449583cb11f51f4613f827d00420eac97a89088f93008c30885ff0c1a09ec303895b120209bca2383cb07f6255c36f894707261b2c4a482831bfd1f0649980c111d11d964ad88f7003e004406f894301823402399c8e900422362355d2551c75192e320869c881b09ec205c55d2739) (q (ReplayFast.packedGroup 6 0x26bc8d34001991232fc0168035198e04b4654882f110620ac41a87910c32490407882cd247e00142748cc9086a26bc0008003009a012c8d386d309323df44df412d997e00b425c899d095e3312078ccd1005902764ce8cc50a723302023c39b0e5100b6016899d198a1db42ec87770bae176c023809d242e09cc26e8537198e1c940788cf119be339c6768ceb0e1615646318c7b091e31c2078c76d008e1ddc04e899d198a00b439284dd0076187c21485d9198603c404191490a0a04b2078ccc30eda011c3bb809d133a33143928cc709ba176c52980f10e16093652c8c5d0a1a293a078c99d198a02740168537242e011c672855919f1027666d809d0bb61764016845323ea270204ec0470eda17643bb80f1049a0272129c57d17cd09360238cdd13ae011c16682570eda09343bb82530e524bcc0e34253808e0b343b6877707321c9408a40f1808e1db43bb872501e104b62ec85db12e903c60238cdd13060b342ec85db198e185c38586d1113e1e4c4e180f1025a25cc576412d8a16335a078c04719ba185c3858983059a1b4444f879313861a4c01685db0106298466b4047886632e2016c99d198a00b46508547005a32846488cc311f6011c166899d198a33244d7870f0a8a4e5c65c402d9922330c47d899d198a0524078802d0a72482c3848cc8805b32440238cc3034e03c465c802d029223ec1668cc1139604ac828829f0f6e17b44ef843081e332440168cc311f6011c0d382cd133a33143e68cc1111a1edc3dc879110aa1e7c433829f025a262a023ccc3008e324204ec72522a1011e65a89bd13aa27842f98a03137a27844f885d9008e2bcc0d18ca0808f23ec4de89e113e20b344ce8cc50ee6094c2eb85db148e273c6648ca1197214e419f8335034613c41ff89df13962bfc65b83c319662bb457b891d008e1edc3dc878118522b2c1d2878f01e21e7c0ec874d092e266c04e88c6948f2674662898b8a8633222f9ccb513aa262c2be89bd13c227c44ce8cc50bb2176c2c58ae90be6106c2a191490a0a33c22f9c9bd13c20b344ce8cc51406273c6648539066a33044e58cb30be61eda501c341199127c612b824d27192786166899d198a095c2ec824d022a48cc0e285471991276e0e994cc93ab0b344de89d5022a275e3858cc693ab32d44eb8333029226bc47d82cd133a33142a289d5196632e40178d4b130e20ac42a857d2335275e4d789d7059a328401681a313961eec45191a7198d275e361899d198a14ec90583f106991c266598ca11972068c38449d5933a3314660853b194127462e9866a937b23ec3b687770e4a276c0d1899d198a14e466382cd0a8632e466089db0c3241424c5c8fb059a267466282570eda09343bb898b0e4a151c36d81c515520b342ec857f17cd262e16682570bb209348a881c502d6484c5f348fb88f6331a3e6c99d0a6e3312384c61b13ad149e2459150895f486c65e42cd91f60b32219c99d0a863312166c2cd0866331c9208005095e274418d899d198a32cc66089db1986150c65c803508de186420b882b105a1e443c989bd19763f342fb8601194a493a219cc91198e2754166ccc9196e1f344e8832f1966262c65c8cc7198611bc166412d99121a9c4ce923f13be01247f68527086601d4384812d025e03bc286826520ca179a4c5c32f13163282257c99d198a148c29c853b095d277600e82c493a3274419283231992276e4ce8cc50a8e32823e6c7cd196927664f8857d13e9274647d8cb6939b002c6a3499b808e274403a498b933a151466248fb8f9a266a462c99d244e33123e6ccc3133a33143e6853911f61f341bc838506ee095c2ec824d0eee2314140837313b2071c55e48c58f9a1b0c1c28377133a095c2ec824d0bae176c4c589cd038e0f245788ae915ea1cd43c08751118a22ec43e8fbb0dce1f8c4f882ed1539262e4ec87cd870e0de41bb82570eda17643bb85d70bb6276c0a4872913ba27841e48a0318e231ec60b8b5706e64df414087cd1f761f8c5e682ed05de2e9c52e8c7f13163202501c9db133a3314661853b11f723ec4ef49e38a1a3daa4f0c3770eda09341fd49df9982156491f49dd933a33143b6824d044a0fea4edccc9065a32824ecc99d0a8e33124ebc32720852756151800493a720d442a91ce93a3043465f49cf939e00d40178c8e939f328c0168c92939b32d46508329196d272e66091cb1941054e01a8153105127260d29012938f00e40ba49c58bf648f24e1d24123c9270666a845d19ad26fe01a81551fb6104a4dec5591f2526de5bc85bd16fd12be2eb85d9095e3f2466049b58b0e15f462449af8d4e1aa44d78cc093670fc465b49afa41632ca4d6c01d0a6926ae50485bd1405181633a850b0f0e41fc7d886049353317c2868a5085e31b8c3c182f0934f05c490349a394a216f452549a1823a267e01b91d50111267666185dd197d266e1f88cb49333005404444bf897e2b824cbc997169a16f45a349978b7e1724634499597de2fca257cca1095e33224c9c6090bf619a24c8c4892341263e30f866c930b002c8ea49838d4e1aa466c920b199526069de8df092671e0486148d7867e51522b3c6e90acd17867d3850510d621d42f048c183c6230421389328e670e3446b932906e21d9c399497f8d4650ba4bec6630cca17fa4bdc00d002a02ac04281c12795) (ReplayFast.packedGroup 6 0x358e01a8d629d9700eca154ec98df218da3abc6130eae504437a897c9bb3062c6ec4cc98df23322763c5d5044a15426f9c2a11be53b0e10193be898b131476c84c71b2d3afe30f91a29d7b017c0c384509cd304d409f85509beb0f040f74d299bea34a2732c339249d210e25e88429b9f373c48a446188c2399473f84651a5537e620d9148908713a42908843236d32b66fc8e69013639d2424ce4701363912327c58b243d026e327809b09d221246564405886203c40dc84049d770a0c6034eb98afe30c2693c66f004e04d40e3446188c211dc22e8d2680eb00bc7e280749d6304542c58aaa9d5f0afc658874c877b064437e83bd01e13ab674782a51a5d0ef61de951e83ab07542a84ea38d5e13c41a64e9b8ca619b274cc6f1032539ce5738ac719e62ae21b8ccc306e1399e661902c9cc7095412581c69cab194c3a44deb815648726edc33d23c11fc606087f09bb314bc2b94dcf807a07226e6c7830e39370e35786b90aa1250e01e894296c303dc4644b5996c217242de8b589b7f52ec7c34cd5825a09ce1398cd482bf057c0134c9d993a1d326cac91f0e49363e30e8c9a924f03444934d8da4ca2bec2c38ad68aa746942a94d85827a292a3a3c74724e111663bb874888ab116495684551cd9353e855865725b6202a6a5c03724a2219a6a3cceb0bd934ee3c5949081cf1b440734d378d5e3f7268ec67f197132c600a8cb09a3700042284d0b8946222a11ac263046933e63c588fa99ef302c6798c5099e3017414a4ced998604b2675c76f07620dc2673ce411c320c9c6dc4ce58b924172671c3a50535337e09683a519860a6a66ec3650259336e7a988d7206933660a3802699af194c66ac7410bfd334e87886f90bfd33462e48b20999737149758e90999310fc31b4cc78c3e47b22f0c5c50bc13316316844c99871bec37b85fe99830b4c01182b9076619bc07849d9a362276265fc03f233132f6304831894af3ef452b4cbb85a6008c3468689197324bc95e465d8cba04b252bc51514ad32de39087230259118e23d84631a1532d632b85fe9967106c3354cb1803a064a654ce610e16397a652d47f1fb9328e09683c709e21bfa650c4f11e9532761d980f099371ddc3334c8b9916326c787870f1e15326e38687131e19326613382289927184c6664c8fa342136c3eb8c8e9923032406289fa991f505c22d4c8b9d963b243858ec699131ddc33647f183a21fc23f9c0a30fe60afa050c0a101bd320e37f877698ff18cca804c7d89e20dac63dc7770bfd11ce128824b045911b6239846d1a4a11e472f446d88d611b46994c73843e08540784bf597ea3702638c19301e131a636b834e81c700fc27080e298c707040dc86d098c347147d74c5f865a394a3dac7b51959316636880e2985347cc395861d123d1d6e49080f08b3b04e40134565823e045c078456390f221d4431886b0ac615943ad823b0b39305e02892b0982719bc7c4488191024b7a604d4d9022916ce49685b2980742d45234b8f8a322e3a3d2c73f0b5d001e01887bb0f4a001a600c13d03252fd61968e84971f141c6094881910214345c74beb8c2615ca5edc65725992f3637892f084a7094c08a4bb7815a02a42ed49cf8dca273a525c4f1062916b65258507149614645fa44b58b5a197425a49d593aa282a519ca330a1a30225aec9d316ab146c9a149d3948a143462047b7825607f401889d30f6e05525a3c5db0a9d094e2c38252964b2394013853501a62bce49684a701611ca63c5872895e327c40784ae9823203c252ecd6f1c7a07f46dc4a53894e16c2525cbe90a162f92523d2e7172a15f45c84a038b9216f459d49f183d227860f2802693bf1ca4376831493af02b425949d596da17c45b849cf85060e047b849cb91ca048a4e1c18501e1270633b9376937f09b407d80f092af255c6dd4733860a0f8439949bd8a564c924d9c52b0b9a461a4d7d07121360d6a4cec3ad1199266e0c381c6932f2364175405d80ba0164078498b84a23f047a086870a01260e01881fd1f0125fe1db80f092f70834078497980721e7a4b9c683111613fc96d495f820e401a48ec0ab01e123ee37992b8918f19041c5871a918b09ac0f083e3045122fe37e819124e652f401388e503d203c245ec7750c621f5c22641a18342227e44f81a7034636e244fcd21034a344a0d0c1a11a5d0006000895e911b00045db4867800225e2316c0010c59202e000897a8f9b00044bf47b9800250323cfc00123f11e3e00094b88ef30004a4b47778002531a3b9c00125291db60008d948e9b00049984709800251f22bcc0010af11b4e0008c728da3000499a46b98002502a357c0010d5d17ce00090408bdb0004a0d45db80023e122ecc00118f9175e0008c8a89e3000435c44af80023d8a24bc001227504fe000813e891f00044054433800243ea218c00120c50e960008ffe859b000445e427380023e6212cc0011edd04d6000813484af000445f412d80021de2078c00104b102761338caf038d0136000940b23a1012e01c922c805b13fc55840058002257c226400396ba265a000c003000a00046504005933a331411188c48007338c000c99d198a486c65e802d198e04b407882cd133a331400082a1196a330c0018cc9013a04ac4df81f1244e32740fd89b2800700b401a8cc7025a32a44178883059a)))) (q (q (ReplayFast.packedGroup 6 0x348a0a0c1410789472e5ea837f15513b86179872b23963b8471d8f811f520f64690949918aa01cc57f51cb85da36448e591cfa96604528e5ce4d06563a428e4c78d13613b8660490c11dc1470e8618316a3733b3c07291b18f1626c2767c2710f160fea6c8d15118124a0c32ecb89070e1972262cd91098a3b3a412d3c11c850f7e48484fa800f001c41283de85730ae41e049e18baa155215cc3c3057227828b4c7230d5e45a28d7cff509fd469e01c90489e7b0b341754eeda0a2053c8ad4df19dda11a479e48499c0a21246f8519987a641628c2c03723e2265a8c1c51513b1298e3318d9494b7298c285851f14b54606734883c85b7180480082da9aff35fc6be85dd1af145be20d90f0a2d31d2465b515d93da15fc524513ba32a387289ace61064a3872891c8a310621044721475fa1861d7a4abd4db12ad369e2638da6a24311641144e899c56466c74441d5a00a0752167c0c9059d446621d84a10bfd25d62868974873b093c1ce511589fe4c62889c56b26c1442e2838ba0a20f24b42db49ef93de147ca49421d8db61552109c21d042603c2882d4bf22c9413e2fb904e954b2a9408a5101862e4c443694a6394c6143463b50ff87160dfc5c250fd8a0a2e8287dd0c3004d43d62b68480a1e30bcc33550d38d0218da5c8d2771c2d2a961c58aa48b032e442c09223151d16062c0858d151528a65ca8641172527a64f4857f14512fe6557857f17f1233684488cc9a2b15442aa8d150b424842866ceef2187050409e80f0a1830454322864117d119761bc8ac08cb3196432e50b78cb21a2c65c509b8b521532846c5cd223141469d6931b0a0e2baa7dec14f035d316e9e19436949b3ef4526850d18b53db69e7937a9e4349f428f850b144d3c5e1928e2289833c5c2608f208f571eaca524f038bda338a5e3c57f178d37968468f989bc704e49b248bf917e09fc96149ef93e6142c4f74aa587022a926d7c6f30eed1a7e39190508af31a7c2bc4b9197222a142c28b949b5b3db43304dab9e0636ac0fd8de2898313046d643b79b5e07ec6f242c7876e0b1c18c46fb8df6225a84bd2e510793db68988f6c9ac700cc6b1508d88362e6a83fc76f0ece1c923a9c753173941ce83991b8a0ef1dd43b886c11211001e0fd8006a0e751249074f239c6e177471e4f1f8c8619145af4a6b87020e2c5358abd156a2b0c2be88ce9bc350c42724a0596a2143450247b79bc236a478f8f250f6e3c8a838c9090a0141a65a4850b168541965a486411695418e7ec83a4a0af52bc5d650559c3a36f41918e42a0a737140188d7c995718646558416a0a31c843bb892ea09b2ddc2bf8a7e9fdb2c0c5bf83d516dd0e76124822886f7142c1bd4391873a0e42495c3ab12553eae3b48fec992719547d54a5385e64c124ded313192525be35a896e929b0eac4a645098a124a6a468c25f11a125f63a189bc8b371ad42cd41eb83d6294a3edc16312f9136626c87da9e1f143c83f4d538d7a3c3a0c5c18b1aa523be02f88ee9fa71dfc7e950458c364112824c6552985410e28291069fd31e0c7f4504187da4cb281dc6fd24e540ce13393ea92030eac48048e1a5fe238262ec4ff22c9293e527850d18ba162c56e4a4f93da162c52750318f8218da801c00d200532b67088cad1cfd202e053880aa04f029c05585da871f0e3c81250218aa215542e7853497eb2fd471b4999801a266280ec3251c510dc61b8827b06d9405e2db85370b693b46a4d8e3092334bfc48c4d91898a3b442648d909ce739cc572501387562392808c157038d3b560c385789da313147684d979b2e12f476a4b2996522c7a185c30b077d2ca65948b3e991b323472650098efa1b2c38b4fff8d721e927fec2690b9e08ba594cb2f168233cc5944bc197820a0c6064ff38a9a04fc05a41d583aa1552012c781004a179a75cceb90af6162456f4eb99d722b3a669ccd30259233e1ea88ce9fdf388c73e8e711c1a09e472449bfa90e09b402e89bf1f5d3fb613d876f19860b32601ca4718061dbc6694fcd80ba3eba22cc1e308b13f1610690a09f830a0c7504fbfa2ca12127dcc39d1215035e0b180d69a8304746a04fb18de23e620adc15b02da009a22cd51f03c211627d5c61f09a619b27cccf990af616245454fa99c5e39441528d229f4f38bc6f882a11ca1059e0b38157004d3e860f288fe9f332a142bf8b909f133ed45234f859386499c68b4f81a42a4dd27bec3a5052d3dde07b80f911a93dc6961916522b9035e7d980d726dd3af639286630cca247a4bbc977258534762448ebd03892e6e543857f1735244e3408d1c823f047c2b2891319e13dbe6ba82c91c113d9e70a82c91b01280e5018b410b7e313a7b1c3ab045e08c401c89209c2735fc1648e128b4f180c77e85a7004e07947ec4f5f849e02c434d40cb8066032c47e4f59803a02b46384f57a71e3d069d4938705924e92787c3bb02820c62786c3c503ca292c1e04efd83d607a43a44eb19b263ac277dce4d1afa0b247084ef98baa152a77bc54309013bce49689d69d8705c4495420384063b0c6b94da78972369a5b0c34d227a0c622ebc0db04d24dbc85081230bae2d820e6c619039a191a778c61d1d3632da638c43118e13bae30f848a9dd309b49b781c49dcf12247554ed3a2ca122275dcebb177930c6618857d186915e62bc94110bfd) (ReplayFast.packedGroup 6 0x106c2449165206a476427f406180c2058c0d981a1273a478435086a30c3e14f429f834b05324a0c1498c7c853306849ce91e10a7e06cc29e834f0a5614bc18341a79b2e3b620d0c1a700c24e748f081a1067637a40d9879d1ea6121c2a0853b08b60a643e5843315b10a6618d92131c7e390426283370e16186a0d0c1b300c24e748f0816303424a0c7c392c50dfa33d414986850d4631f43e6848b129616a47eb41a1834e06cc6f4939d23c23d4c2438dd90a56116c14c81a106d10a663ce83072425069e14c939d23c214fc0308299273a47840d3833b85de4a0a0d3c1b300c20bcc29e834f0696069c8d2863307621f3214ccde900c206cc9ce91e10d46122c29591ab12963b9c17993f105de03cc14a4213a30645220d3c29b24f60a5c172821301e5018619d81b3034e1b6c14c816308de4e740d084091f520d14182852700c233d48f0853d0a722adc118406183661b6c8a8848b0db6150c211920700c22482293d0150e2615f429391e1145e14e453a8e928a4f29cc1ee8af488130cec0d981a70db6235c8ed433ba73a3d4c0d981a70db61b5c36e829902c61e7419d848722a247846ec852b0a720c1c1a283190bfa19ac670943127b60a6c14b8f65078a002c00a82ed014251a2183c3e107ce0c1a19dc6db0a7a47849024299834e06cc19d82991f0e1b6c2a485268533069c9ce81b31ea61b6c2a48541090e482a0d3c1b305320d3c9ce846f0f9610240d98299068e0c1417b8fa90e5605c480a857f034e29ac67a91e1286a14fc9d48ab78cd6136c245894a94d72d5c64088db184d1f2e38787131d2d10269ce829903660d3c7a9872b053206cc1a3879d0f96121c8a891e1234a338493d93790ed21dbc20483fa8f971cac8fc479d85be450214cc299273910ce2c4858b06fe30321b4cab707022b62184c12d0c5a1bfa183c3f507e6485400a81ef00b90a661e4872b08de06cc8e783e107ce0fd41f9920f03420d2c3ce8369060e0c2436887cb091645447559283145e517c14c81ef08651f2e368827b007e009c030c0611dcd0c260d9834b060e0c241b5827b0cd6338464d87770c3e20f40218cf525061f2c03082990866009c77e812c8f3b3c8c8d291e10aa229ac8a88df914f21e7457f520f83660cdc9078f8723b5483e1f983e707c2483a90ac29b1fb2338a907cf530cd6338414d927b002a005c02e81ef241e259424391509e473c8c2c5837f18313c8e57d8381157d371e661836e87fb0ff42c7487f9b8217746e3474b95ae190456c446f90fe06cc3a58e3f0cd63c8c718846f09162b5c32086db15b13c8e26e8f228e971cac43f8e3f1c821c2c57d86430e962b626c3cd991a0a0a8c6c351f9a41e19aa44fd105091121fe44f81b312164e748fc81b312164e742c5887f007a48541a381390cd6338427084db0f9638dc2459133129613f290ac1b312164e742c593490cd633842708e370916252c77391331eca0a5a43fd39d036648541a392130cae47a416f887f002a0c1414a521583661624485939d0b160c6c19b866b096e483c30d51cf8cae473a909cfa91ade0b247015211a1860c628e7c3e110fd186e72091cf1c62186c4178883232a3862907c53f0836482e8f09150a40b12248a851f98a8247848edc74b22a1473e71893bb1c81472e62e90349bd3242c0d942ff8b9a0bfa0afc17302bd364650e858b13cd27d62868ba2836727d40d98489273a350e17791649a7b0bbc54d4257822e095a690c6270fb93026171865a97b324243eb4aad86fe15fc5ec49f58e9606ca4cecf6927391d2e31c866a8c5f3ab471d41b383662ab43178c09239e38ea317caad0c5e476c71d462f83662ab43a59151133a34845c4838706f218bc6c88ac11efe14dc29d82ef070e2bec6a1864306560ca46f4499d955a06cc901899d15b239043658ada933b2ab43a59151113e4e7429d91e083672ab43a58d3d0366302475641b39712480c1c38379158206cc4ce89f51a5d06ce0d991509a7b2ab43a58e3b22a214e48f0939c957b14649024aad957a2ab4a5891cb06f20e1455b4aad955a38ea569c2f314492ab6690872b0e964e742a381a10f162b4a3a5caad0e9647e469e8ead22a230243178d91273a2e241c38fa905de478457d83290a82190c6e44d3da3f2348469e51f9955a47e4901cb8915b20e1c55451f98e962ab471d915118124e748f0854103422b641c38f22a3c33dfc7a985710ae618cc93d4aad955a478471d4ad395523f9ca5a872d0d5e17b478183a50de22adc14b8f53002e2b4c16f8e331dde156470c8e3905f214d43a38ac4a3c32ab47914abd955a34f46908aad9d5a2ab4a588abd23952ab655e878b29621cb43788aac957b1e2ca58872d0de22af23a5c74b23c238ea8f2d283052a459414b818f282147863a58f229a43348423d8e3e8e971cac3a5862f1712476c08a8aa90c8a3a3a8edc99d17120e1c6978ad913eb01c44fa51d597122a3c1c38a7e933b2e24179838715b22bec3218e8e8c5f45446048d9117120de41c38ac11d563e1c0c88f7f24de517c296899d0c5e499c1f98432955b47542bd8aaca3ab160c1bf8bd8957b0e141bc8ab70af62af28e8c38506f22a02770c0fb25b51d2e770872b1c7639047178e3d0e96348471f949908f63152770c72b1dc247448e7cc09239d47465c4838713ea2b640388d350656)) (q (ReplayFast.packedGroup 6 0x50ea243cfe1090e462c68d49e584c627925ccc9d7173250ea949c1b901023162706cd791c1a0b2472450ff94fe2dec87f8b7495f316ec57c4c5fa5260cae1958c5f1b750cae19583291b954a4e7178e41065e36e280cc08100f6009a796ce371d0a0cac7244f299dba04524f0d16713c13b96240848b00ae406276ecf291dba1c3c3898f2c9bab335c1e24dd1822a37446ea4ee3973e0db276fcee51dbe1c2c771528fa1860c426e2ce4d25da37128bac64122e9487e94885709e57487c9c7447b9ab63cac23d8f24a51b10ec34584faa513077c0584fff8c063ffa93fc31324fb0d843bb4f17911613f4345844e828b1afc0a29276945b28b478b8be8a4f7305c0434a7394e62ce42bf8a6e8dd701543754f079e023c143858f0694af13fc8b28a56a4ef254c939c9091115492e933822a8ad31614371817b249615a26e9cdc1006235e264bcc971ba51b3e6b286cea4e325c44455097a57a13ea6f1cde3212d493e5d9828317a9086610c820f0861492601c81bf010d49060079288a47f4e8473086171cbd48f635d8570a45b254c28051239c36448c8ca4a2d8a32146c51652278b0e16245724d0b804e254c6854f378a963cdc29a4001842e000288bc3110d7a0f1279cc4f1222e222a6b2c1ff0402359279bd3410aa93ace0368f909ba73ce42898f36864b0c9419783271d650c966e983251bb92a762be858b153941060769040a44b057c7514f6d9eda144c9c451bd86ba46f252bc4fd09f604149cc4a4d94ae29328f3c251049608a2610cb3f0afa2ce2054c0a923cd2f761af83610776547c07843cd97ba0f3499f8b40879b0f6c1e68c20a4473d4ca33853b273d488662a83db167d487e6ff83251c9637b41518e2aa43b486c7284959a3c2256290dce4d0e16394a90bccc90a690c8e1918dc09883314c2858c4094e716242bd8a729bbf0eac24f90711bbe3f6290aca5b0d9629828f2d1e50259254e08089529e73325c79c8c32a4271404080943a9eef4dbc13681231eee07126facdf51c89483e8a8950ca417430c384427984f23932902c90d038947e60fd8dc893ff142c4ff4feb94064e8a2bacfeb0ae93c5e28f8a2484373c5c72442118436084407851e5874a1a428edc6bb299145d63c191751b993c5605886129b473c5425e8da2a39f1af489c43bb81e20eec8e15063a0c63eba8c1d38f27460804035516d9ae204347245141830e15d4894c7691fd5444e3208698a1ff098ca7a50f983c616c281acf4b062a06040e24e9584623fdc91d4d539d2a393a2d5c29719e2354c1d24143828616aa6ffcd351d2e0a8c6ff4e4b9a6a0c9468f4e11a336392a1eacbf316420f545ef42799d0e384473a82791c4d40763858d80800f37040038d789cd7391c8db8e049beb39ac6ba90f91c11169e2bb89650ede37d205ac4e50a9a16a405a400783f6001a1e0c3ab07820efc2d38cd6a02b154411989569e2f3c5c7424e95a03a3a52805ce4d1d220c947134feb8ede1dd466949d78caa275a7ebd1311ea60cea7d4c33b1ea63d927afc62d0bfd3c8e7278dbb03fa35c276cced91c913bf695e8a4b12ad3b66742832f1b813ade7a984809d53085c62c4de98bee1804301923b1ccd27761e883dd1841197e107900a8773197c1dc89dd0e1116de39f85b6966f143459b4ddf84a20efa4b5c26512d537466ef832d064237426efcddf063e3ada48eccc32049029e053891c8a5f14bc08a838116d9376606e80d50cdd36c63688bf09b2f04e43694c9199223faa6c8c47b1b45324664892c89b1705e44994d878e4e1bb437787da9a07222c1ef8105089d04ce3c08132999b27dc2868b0c99032c241ea8b869823063c6084c2784ca183a608c105268930362e2802498030dbc1b68cc304aa19547af4b9f84aa3d7a5ccc0a901e12e165c48aab070e2b925abc785218d2d4e5cc850d142525fe600897e800305741068001004d2796132825f13c92a961ee83d31665197632e8aa4940f281c2868b52956f38cc7018e371bde026c71a41a18aa215b40d04a8984aa523a4fac6431759267640490ee91430e0455c462f874a3f32224d4170891176686183148a2f09bc3c683fa8397061c67a94110535018e220806280c3072c0308fdf04de3e743c58fe70bb24e72183d1311475072e28b80611fbe09bc7ce8fb70396060c183939d1ea633c417681c90c5e44c40b58a3b04a638dc1c3837908c230323f6c2bb05d514be1c383791709145e0308f9d13390c1e177829527390186030862e85332a340d9c38b175901860d9890b00c20a6482b92531f0206cc9ce91e523c20bb4297852b1b22145c4fa87ed090e33d429e853f060e0d3a3f6c42b08721fb4320838b11422a2228bc06124a64e748f282ed1b220a6482b8f810916106c9c185171c6d1fb65478ba300da09843f642998c5e06cc48580611f0218e49c182f31b22494c0d9878d05de4fc48f280e50532030c58a858b14c92a068b68a8c94d72e7c1c58a8693eb44a41c58a8d0a3e279a46bc9f51439186e87f8a8f07022a022fec22101c9149e6618372898b36c478582c91d5111269378449199a18c41b9446fa1563bea219c4b70cd50cee347833a88130dfc1c58c0c80c30184317433b820e0baa14fc41b0cd90a666c38d03054a0a7c6c5429386fe30420d0c55122261552030cde900c245449ce848b0842) (q (ReplayFast.packedGroup 6 0x150c2a4916f0c222884308916f0a861524310826d234601dc03e80db02c62572308c39f0c210c8e71183231c9107a60f48fa08c230e6430845759fc653bc45e85748c23188436f871f22de150c29e854905e6188436f86b10c220ddc361840f13f2019403b807d0b6611f4129915f13c23a4a23ece8d14060c4c23e8b5893f3188436f861104da42a44fc4a21a066036c8c649f9824609b48c6803f01a6258245ec6f9019e015c25088bc93c34cbc52386410c86278459f447d8a3218fc23e871a93c30f5c1f88e4e828f09540a38952935b0b8466049778b9e08c2412caa523f62d8a405ca35050628823afc7810bd1168ea1880b0843f039410f8c588b37186420844f9a0163d2c6e244b388720f7a1e0d01d1b050ef64d684b285d3039401e8ea883bb1ddc7af40b583ba0ef4245839b0902015c91187210e461874380845302c60e541cf869f19361ddc8019005010a188c3168681087e10ec8e2869305de42ac2cd83f1005200dc05a84b70b9a174c26b853922d209e41d182e90782415465583d59ece39421e0d055082632ac4158e792a223852174c9e905d227e44128cab209a03046c043bd83ba0e7c1e081dd0e02114c2459003200a1204911907f257a41241f883950f16015c80a8551025a370c18a93f5010a529c29a883d204200dc27f81ed04060f541de43c18736077215cc20f02e9077615c848b0c3a07740b18ce10cd627149239305246e4f6c333943106360d0419a833f071a400417a83f907ee0e6419d82eb190604b4802848104a215ac46c88671ef609e41748a6114b63c544ff83dd1ca235c432080c124d90ba67068fee8573122c0ee83c1037e020403d81c10b46058c670866b138a120440587710ca213e4948843905d20b8c1f883930ebe20dc4ab82b91242028408a8f211e0e38347f644f989024c6427c91809017122c0ee83c1090233840df808100f607040b182f507263d4c4058027295a12047e18e688b470e640ee83c187e2001a0eec6a103ba1a8c69b81dd06821a8c357848b07821f6c2408057087e18b42d18539073202d68028085006e02d22d1c6a303ba1abc1e087db090210ec21f848b067e0cd41a0854d09ae138c1cc900305de42ac13c925313b225d470643c189160e340ee86a30c3a0cfc19a83410d5e058c8e2866d180650c463d8777090210e42b5839920063e2c10182792706293c70641dd87e2122c24080572446058c1fb83c1006e02140dc81dc8783122c1778d4f07ee120402b86a10d46488c5b0897701020e4c49585a30cc619941e08a4b218613c400e87db087604221e0c1630aaa370c2a8949d078232d418445a3a3a6168a4bbc48b05de353c1fb848108561a84351922316c2019480283a112ee0d843e689e11f062dba4f0d1d3062e44844f0497792ae25dc08a83531df629fc7c88b7683bb4a4c27186d1004e037c0ee822c90170074405899696c3122c1a6838d0f1a0e64801900507ee1a8417790ab0e1213c4240916700ae021401b8b610b462dbe331866522452c8e5bf8b03119e2dba4fccb230a1a27e263dcea30dfe31ea641c38d19054a2604f8108a47b34a425c9392a333381c7214da38e6e466213ccc8d04f12c769d1806b271e3cac1008b1d16060f4c59345a3834215542d18550887b002c00b843c8983368c26051e58eee479290ed129247a334a63ecc7d123937a644b8de923214446888921d18d92ffe03d8960949315f45244a518b92171c5284a05940a4fba504c9fd0b8a28225f7c16b1dc926564908cd88b7726545f785bb17fd488e95f8ee4a3b73dfc97449a3a3b6268a90ed1110b8e2d8a90bcedd1e5a04522d1c5d50b460c2290ac505144d476e2e285bb14bd31f663e8e66a04f409c46a4c578a1a15f462b512d85423a0a6d3c7830efe2d8a6d1cda71b45247e71b8d2b054a3a0a396c91f0e59448e0b1848b090215446e1900522ca485a876ca050ae53ff6244927708a13e268f39288846b0e2411a4f73a2524bda7b6d3cf1ed90b1e05582c69e53078c7fe48c182c623026fcc0d5225933f61f190ec996b194c8ed47ed81fe1fb225ac0ad0969167613f859c980709f465a478f98063e0238cc0150f1d0c9e1c18718851b0c9c1464c8f9f123e024a3c453191d10062008946823f09ec08f4c7d84fe31f2465c51d119530262c28f7296b737e48a840078cd6106c00343bda47e448c7294007800e19ac772930a800f19ac27184dd09ae12dc2e982f519c2271427f848b09024c647729003200a15442b58f2907f20fdc3bb83bd244651ac1a683190746001c5ad8e0d13fe298452d83dd24392d6e6049294800f0c6c78a80071c910ef61d083bd16b63834790921513fe0f5c7294b5b9e2a3b645ad43bda07e30241de8cfc9e530d3c62f8f211e51127604b849ca42f485c2ff50ff887a342a5adca0b254a43fa189c31316c616f45ad52a5a0ae4a94a7f8b7484f33bec13c517f98be47fc79d4cd799ae44e221ec43d24593c5695b917e9c27384c7274a05849e095478a49ff940a147c4ff8a04a573342c22852b1a74e348a7c7cf8f29494ab6490822ea54b2dfc2e48b029e8700347a14dab82de05740134c85a46a4c1a189c5c90b7e32120a0c31502820c4a367c6cf1b554a6e4a9888a8adf15bc0785297a2962d8294ac3b902591d4e3a985150a26286a68dcb991962) (ReplayFast.packedGroup 6 0x317c79d8ccf0ba646225c3c08d00c12dbe27d850104aa2e625b1c12d06c21ee25b0ca4301822cfa597d2db111528465c9851f1421283e28d8a0e964f003c00b808895d30e640464abd80ae49220a3c251028d2a962218f729503154453a84a7025929d62aa8cb50aa128d61b2829694534ac46804a21a6d22cfa4fac4230085095e03a825693c314ac00149078b1640aa45cc785117104ce1318132920b394c3858e5091d748a461c474d8c3e46ca37dcf451fee1d320c9c1930df62e321dbc8eb1ace0eda475cddd1b3e07f478448b98f0e2eb244dc76111351d063a08b088fe701d4179851315ad1d0e03a82f31dd91d0628c8b1281af4a3c2ec81e10e82035c1e2472381462ac237dc51317251ade06d85aa813b338491b809c8b5709a42d541938a22064a2d5d0a10451169e2838c6e832714645ce405f80be064a2c6ca750626163450145a396e22e5c5c08cf3170d130603a82f31501129e2b586310d6e1bfa136c393052d08461129013042103a6074812c83030604808425986da1bec816420ba1563d020f4cf1f167e190459e4183a4160d2a073d1af1fad035e91c87f30c121762069d2b3069d02761d58dd4810738343678ed9160501f61738cdc80ef430c2d140758106047417980750416020c03e807700ea0594136811d1209020e06b8075810604747ce8083023a018404e848b0106045c0f483ab013a09b417980d302d606dc0b4815901ce1b4412c84b711aa01141cf82ed07f211b403a84a70e3e3d2c2d38c11030643045ea8bb30b5a0a0c7534183830613d2253c26d032a0bcc08584c10e46129c2d5923f226a22e472544c1822a43045ea8be71766094c2604723aa1a291c1eb8c2080eb027423680d303d20eac0db826d01061b4446a804502d2039c25b8195021601d22d3cf530f3a169a03ace4300ea348a069c26d038a020c0f483ab21e2034c06c866e89831e144e741e98106047407c4143828617143a1414399a22fca07cc3f100c1020e0a184c10756020c12a80f701f2235408c901e81071c8c0a184c104da020c0c281c702d609b40c281c70756270c0f4890681071c8c03e8083028623ac26083ab04da0bcca2383fb1a4e1dac33589c5003a342c4f0816b068a46d436e81c7063248dc333824f21d127864e29247242e45fc2d64907810601f41d5826d07f60bb43b48de91ff522f645e89dd16820f4c59748bd99022e5a2d1c5d92622292a260c72300fa130404e82f3117a09540c08187036a19ac67089c5012620f4337924d0b4522f61368ae88e47050c0304575865a4702260c143098215d22daca290c8a27d22bad0a105e6024c2da44c1849e09b48c9414382860bcc1cf8399248d11f6a4f8e50828715d41cc8083073e0bcc1c981bf013a0fc480a90c1075615542dc855100fa01dc0dc826d02320bb40788e69232207a40a1874d0982184423e85ad1a1619c43918b7116f62af458147239df639447038469079911f67938e0d08f918465b98bb517ae0a0c4c045b583d20fa211bcb0116122c5411b8b048aeb0fc41d58f7689a3187439187211935129e827829686fb1dbc3b38d8e8307456c1eb84ec813b02740b2818306fa04740e4437d85e6060c04e820b93a2259a102c66f11aa071a04ec9e1023a27840418ebf05e62784041807d00ee060c04e826d0416151426881c704aa06040c381851e2e0df41a782050696243417688bc86fb06140c381810e560df413f8311121a0eb462f85ad242d0df639584a704a62fd495791330e265262105c9e10106109410581b50a7e0df47f1876902c615d21bec9e10416060c04e82f301061cac03b811909a63c5c2da837d094d16d64f080770106046478b8183013a0bcc0da826d01e205ac0f489070b6a271491d45b58e56129c5108252894f1cac73f9133061b52cc71d420b884a0bcc4f0808300fa01dc0c1809d04da071c2a78181030e0614253820506964694186820b1649129e12781630cde184425393db0b6918460c28233030e1cac51a82530c2128d63958ccb1443457ca7b49f9a3ea033c37c8fe293c3060c03049bf8e263cc24a6cf6523c60cea45ec3ad197a4b320c1c8bd023a22f403e818300ee09b40b2890587e224aa45ec18302ca09b40e283f112991d0e2e38b268307060c0df83f1075605a43a1841b1eee06dc13680e68e87060c1f881bf075646847bb447d96e2161c1cf8114858b461c7fa82c50e8616ba0c1c8bd04da0fc41d5847d007e25840698d4d038a060c0c0918b05e6187c8d08993238e3ff247fd117206922f623e8ee8912b4f4428990fc88fb020c23e86d789ba3afa23ec399013a153c04181b905e60e7c1f883ab072611f41198957218204543088e930b0e280a308cccb21823a3a23ec26d0a66225447f409d8c4215242a186110392241423e80db013911f631085490c22072448285430a7a103c45e89bf08fa1b5c1a2862104da071c17981850302093c18c83fb0ece48dc1e249bf917a1524308826d038e06140c389bf0dae0bcc1fa8d8f19c21bfa4dfc8bd0c42152430881c9120a150c29e840f08fb09b40e381c9049e020c03e80650d860bcc82786df137e3e8c26589e124aa11f2265ce3d09963a4a4f0c18706fa457c0f5866e92bb0bcc67048bd8c421524308826d038e06140c086db1dde3b3c7f3824f05e60fa491b83c68c23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c580868316261e0c338877504ca4a645848be1161e15f486e92ca8df7099407786fb0b161d0453246fb84ca1bec7b580ef0ce24b2c43a884d09e610ac3a8806d14c91d4603290ad03522c2a3a0c7850ce21dd42be8b0f1fc642d4295842b22c2213a37dc0ef0ce21dd43d487af109a21ec27992cb24b210ac2be8a65216a2c3a360c9f7161a2c242c4806f218e1e0458b469985e62c4c3c3867116121d0447a86431e91196e1798b131246196c2858b0d0d161a1c65c465b85e62c4c13186710cb62c3c0bd857f296a2c5c1bb893d259e2c2c339c0650c71196e22982f31626042c491818b0b022c2c20d865b00fe01e408e80271af202440658e588cb70bcc58985810c722c2a2c0c671127a2c5a2b1c2630ce2147c86744d196021a3c58644a185e627dc3c2806d218d03663478b0100ea29941798b1301b223c458440d981b203f403f82710245107658487410a3613420d6c4f91616107424f8b110942248c2c0828d16261e1c28f89f700ea50dca418a65085610ec58782630afe05ec2f288790ac61f0c431852325462c544978551029206b40d583770171160627c841b1615107627c8b0b0fae27dc28d851f16122c4c20d828d85e627dc28d8b09199a13e41468a6509f22c2c20e868305e6248c24084390876160458a80b50cc630a22c0cb0f08560bcc4fb8265124615f49eb887910c642ec582878d0726198c3328c7c883b1a0c179823728462fc488f80b503910a361798ccd16122c2c1468b0f06af10e4240428d89020bcc4fb8923085610ec7598b150fb6182405a8c28846f16e4341892322c2127c2728d07251a107439f41a98f0a1c0427c807504de27dc132828d16261e3458b85c50352179c1fd887910ea21ec17783930732204c7dd87af160208dc5828b03053a500c0768b0f161a044c21c806509110a3603a8025162d06a63c285c513ee099427c85e710f61ebc1f880bf85de2c040768113017301940304025827627dc2e2878109f209942f3887b110e21e440987c3124a24f434c87610eba19cc01286c30c2e444c58a944719f229945828f6100da0dfc0bc80bf017206a4953835906ae0a3444e91ac8277171427c813b13ee09941e4906b0eba53f209dc07514ca098c1798b1305da04ea27cc5130a2a2c4c268c2f313ed0d9639a878100ea511c4fb83c904ca1d447fc917c827725a458040f7a1e2004413880750276240407b879e827707741b280750022273404580750022333c0ba813704e21e7c07d80fd20e60efc09d8f43139a43c417983f909a6240c3b78d8f19c23ebc58e4365802209c403a81dd02ea1e7c7a18ccf026e03eca5483651c2633441bac5dd08dd0d9603a801103ba05d409d82710f3e03ec6678cdd21e23e6460884e50a92402a0eec01107e20eac13882f303ba00544e892ac83bb0fc40ae8dd507f20bb41d5801104e20bcc0ee836508de0dd427c8c110b02152c26883951bb9134603a82f309a20e822c0c15d075608442a3869b1b0a402a27cc02700f2272a1bac15d0a8a152467e86d320162404608436587e232041fc82ed04e201d41b285450a921bec1ba83950e4a1bb448084f91c261774668437580ea24048a8436587e20eac008815d004e32041fc82ed05e60dd46c780750e420e84929915106ca01e465e43759baa196a0eec1dd05e627120eec3f119020dd42c087710eea0eac6ea83f900ea0bcc32d84d10c3a45440ee84808cb70bcc4e8854a8b030bcc30f930486eb0fc43b882ed0cb644e43ba83ab0022057401388e51e5232040a4827106ee01d42378375238616042a4900b16ee2dfc4db86c08b03375464083f102920ddc03a85810a96402c2dc8b7716fe1b0682e8a7e8b03320417683f1075600442a386c12a1a4ed481b83950b011b063ba807505e601e4637925b1cfe064c1d084ed216e13921bac15d1baa32041f886c10a92151c7a283748d830bb417986c121ee46f41ca950d00f237762da8e8e86eb01d42a5920d0daa0e841ba90370b01375664083f105e6150429f853b1e52359e4e28f36990305c46ea811d07e209c46b38c811ec5359e6ea82ed04e210c4029805703c24fbc6b34dd580220fc41d5815d04e2375406889ca9bab00441f883ab02ba239413886131f8a03c26b3c07520760e8266ec18b1ee20e82668ce0d0df63d0c85540f7883600441d588e5027603f407b825105e6240c3b787671b1e152a2afc58b04c6157c0d64c8180ea14ec7bf83a10f161bc42a3872498df114c03a808b00ae1152105c6f109a21c92008c3f1007200f4176800d0416459465e801100720bb41059165008201d4a86848b1f310046008800d001601d464086f10dfa31ba640c0410072122c01c82ed0416459403a8c8119833e04a864c8187f23204660948e999716245484cc18a821c9265ac82b10661e443d38f931be9320601e803926dd082e01e803926de082a27cc0751f3213e4608420b99020fc401c803d05da0044006800b00ea082c6378cf50b0232d465ed0ab1ead32d61fc82ed00160bcc63f8faf0bee326a2c0c07505e616d42c08e8e841732041f88039007a0bb4006800b00ea0e549f782952a1a4e3c1058f98990300e4020848298df057c1d04c1180ea0bcc6084c39826a0ae43b64c21a4de0c62483c9070981304653f8b7116ca23c45bd4bf3870a455a5ccc0750636) (ReplayFast.packedGroup 6 0x22643d88f6b161a127c8458f6507d250a40b5821c835306b45328025162a01d434982f5073e01843c5826f01b2248c321872b29623f9c58486d9059a020403d872d0fda0812012c025161202fc0e14025835a29941208237004a06a45878b0b030e1c7c80787da848306b4532820b00ea27dc5898265017e1f4c0128b0d161e4f244008b050e2a2c02105c20b161e06b453280b9017e00941cf8b14817f06b45328075017e27da012c57d0049082e0d68a6504162c241b28b1304822c540c3900f0e3e06a43ed8b0a86cb090458a820b161206b4532806500ea27dc1b2918b07222c34287841f0856311c4268487911e3fa220fc20b16120d940d68a6500ca462c20ed4ef0a7e120a1c8c1ad14ca05a40ac818701b2248c21c897121fe259428189d7106d0d960d6826f14c909061058b09035a29940c3807513ee4fbc378944508562c5c88e8b0d162209045898c47109a21d43734241835a29941058b09030e51149db900f00ca50b429e854104de121a105c1ad14ca01d403889f68387161c01240bf846e147c5894025835a299403a89f704ca00945898b170ebe21d443d8fbb0f5e02fc0e181ad14ca01d44fb8b0101da2c14141940302262c340388b091e9a0a5475241c3804a0bbc58940bf835a299403a89f704ca2c5c3af887b0f5e00945898393017d00960128b15035a299403a89f704ca4a8443d8887222500960d68a6500ea27dc13292a110ea206c43d87af03862c141f6887910c62c5c12086e10de22c3c2b390bb0a4610ac0128b070e6e082a012c1ad14ca01d40128b0b109a27dc1b28735162242f4246849f1e1e2c321b2c78701b21f7c33b8675160244bc5864241962e06b4532878b073e01d44fb8265254221d440d887b0f5e070c582887910c60364096873104163e5c588916106ca1b0ca85420b835a299403a8b17004a2c2c3c5944704de0fb44358787160e0fa41c88b0f0dd242ec3ef842b0cee19d45808b0d1eca123424f8b1122c242720e1c1ad14ca01d44fb826501b206141cb902f05ee09bca23878b079217b43988ceb160e0fa41d48337047a070a0d6c24116262c5c3c0826301b2107c58a81ad041627dc012851f00da2c2c20e8b0d020e222c7a8848d1622458439a859f047a252220ec2411626147c58b878104c603bc33a90c71ed625242bf87a922c22c3c426852b0de213cc215857084170bb40d6c41f162a1074584824116262c5c1318b010cee24f458584a113ee06b4a588b050cb605e41058673259d082e20f8b1504821e2c2bf8b0f04165242250c2411626098c28f806d28da52c458241ad883a2c241208b1301b2142c0d68b0c883f1074584824116262c5c13180d90b16190420f8b011cae19dc3ae89f720fa24f45868b0b035b06b407e8f5122c1107e1208b13083e2c1495d8580883f2c5c1208b130c82098c2c5838b083a2c243c0841f00ca22d4587875d03221bf47cf8b0c883f2c5c1208b130b16107c43c88ab118e1b2c581838d00c1107e1208b131e36160220ecb170f020904589851911ea21ec443909484830bcc4fb806d09f2107458a841f161e1bc43c48237162e098c06c812d0e620904584942d09421b0c6068b0a84831e04499824121bd128620f8b0f083a2c5417984a111f113e620e8b15083e2c3c1bb88f8883f08dc17989f7162e1e04131857f0bd221ec3d7806d05de158a20ec2370d110a360bd858b00da0e2c967423785e60364491841d09f20a346668b0b083e06b47a68d0b246a08da344c2f313ee2c5c3c0858b04c617a443d87af00da0e2c7c692ce848308fc11d82410331196e1bf8b048b2b05ec2c193ae8b030bb44fb45639eaa2c02268c42b19e9036606c8b150ac62c242c384d116261a0c58682f313ee036458a856316121e1403890c689a3165406c8b150ac62c24338877526fe2264428865b13ee134453287410a12160462344d18cb627dc2ca80d9162a19c42b18b0926fe22643d8806f04c2232c7b580ed09a1196e2ca80d9162a19c42b18b0926fe224c31f807514ca1fa4039838b055916562b1841c81b352d406c839f14c91606587842b2169158e4918563162616044898b148b0316042ca8075199a2c3437d89f68ac71a4c2b185810b2a2c3403a89f70a1e1bea2b1c563162916563ba8be10b29160606c8a648ac70364532807519760bd2250c41b016903662508b150e5e2c4c2c089f70a3e158c06c45818cb61a622b1c6870d162c543b589230ac6004c58740d996262c5413189230d8203642c08b0b08361d443468689125e02d449f475184c62c4c36080d913ee158c587858116161dd45808fd51f9e45844be852b243d1b0634c86c08e5f128458a8923122512862c5872f16261a0c2508b0c8e5f098c3389299161203644fb851f0df61d4206cc2630ce21dd449182f30cb62c4c58a858b0c820e2c397875d161a10e483e84f9161633ec06c86131f3d1d763c3850b20da3fa2397cb0f0b2a4eac8ce4595961e19c427386830d1e2c4c58083ef0f0e1cbc27c851f161627dc03a80fd14ca196c58a86e30c820e2c9fc864f0fc222c4454842b10ca1f7c9b991730b2a2c42397cb130e5e1b8c2be875113ee01d4532925910f222ac320838b1b991cbe58a872f13ee01d432d8a648ac715fc2b147518e820984586868f16021a0c589878321ba49623a0ca65161a)) (q (ReplayFast.packedGroup 6 0x29e43cf90f103360a8434b87ff1b02372444c82d503ee07cc122419b83360abc165880305b1066e84880b115e62bb42468af70fc61ecc84f41898efe0f4c45a40f580ea032408e82ed06ee048408c807900fe0bcc1c3838101ea2bf45618ab30e6606241678af503360f9c53d8acd0f062a440b1857d04be42043ae8ae7118e2bba0cdca9115462b3415886410afa066c57790ef0a163eec243419ba83a131207ac07502c6032408e82ed06ee048408c807900fe0bcc07a91d50c3629f4546873303120fbc33b8a83059e1cdc54582f10982144c4638a6a81eb01d4090837704860fec3b587670efa0e040b180c905da01e403f82f303362a5455f86770c8203d434b8ab5111e27c41e28fbb055e198487787d71575066e12181d107ba0f4c167807502420ddc1fd8767070e058c08c807900fe066c4f883c50e660f0c3b9835324a9066e03a816301920474176812100f201fc0cd8ec314d90746121816301920bb41bb8121023201e403f832b033622b40e8432b87f61d9c4f883c507861dcc7d342438efa0e1c03a816301920bb4090811900f201fc179824313e20f841f180f10cba2a4c5578a69032219dc3208697113221f41a988d084870f2403a81630192047417683770242046403c807f05e6066c1f381d10c3600945418a7d151a06241f587370cee19041218a6b118e0b3c54584c105e10b3e17683772505090e39b85cb0e9e1c0c7e941d1870201d40b1811d05da0ddc090811900f201fc17981d1153e29dc5648abf056243644b18189103e2bac3fd88c7059e2b8a0e8c77d070201d4176864103a22a5c53686770d2e2264448887d110a1724468870f0ea9074603a82ed06ee03d454a8a67119e4a0c54e419b870e01d417991d515262abc55380f58f0619dc1e9873701e903261c580c881eb238c383874e819301d4090811900fe0bcc44381f111960e8c06481150f3e0fa419540c986ee221c46583a304b604741768121023201e403f82f302c60dfc1e880c918362ec45e98189056219dc4a08c6d118e31e4877850b101221f4427819b25410326179807f00f201d408c8121023a0ddc17688871196058c1bf83d10746096c064861b16d6062433b80f5127a29aa07ac07505da04745b5861b11960e8c443837700f201fc4638ba301ea1dfc0e883eb06ee236c28582f722363e1c5d340c986fe058c12d83770192201c5dc40c981920e8c0c4836481931dfc0f8911104862fec0648bc886cb0e8c463836512062f2c403c2b11e9d0f461d18bad179e321c60c83d121b20ac40c4881f0ff6201c16790ef18d6231c63a48cb85e6232c5c4837f11e1232e4658b88835706ac3e1887911a10cae923832a91970dfc1bb888700ea0bb403c88cb11be0a5430d8c0507ba0f847d348df910e01e403f82f30cd60464090837705da1ccc0c488cb023a269446f867704b6231c61289038b923d72463d41d118d062600e88e903122d3c470876920c5231e0138d0b09462e7c766488785e6221c5c4837f118e23c661587331831231e17688870232048408e837717120dfc46f88cb02c601e403f867711e22cb41f393f1255a24ac3b3876b0b7204d446348f1910e2e240b18733115a2cca46fcbbb0e662ee2465cc2d0e66306a463c02704c624f49d9850b118e1f5c68591df1845231e60a87331849221e08e812100f201fc0b18b89118e221c01248c79712058c176811d0242221c46342438cee090a463c3a300ea0bcc5af8b1b104a53746d388b585621cdc47182a10596200c4e048ad80fe01e408e8121110f24841f39144909f096c987474f8e6e1e0c8c7888f11761a5c386874e8bd7098c2f547ed8bfe22b43f647e199c2225a3efccb1014d161e3b78769074a28d21b0c76906c2292a038c0ed0f0a161c038907522f11f2e7f394b51e051e1e12a82e918b200dc854475188aa033c2364741a42647da397d1290ae11c56521857d14791bee1bb80608dd318749ed9305196e491a373c05708fe021a334c4d30cd11b8602a888884af095c6424089811201d404546c189c248c234ec8df09c643c234ccc6320051a3603a831b12ae07743cf411b806e49444cc811b0be51a266ed8221037a06dc6d8467396da2dc45bf8a0b1b1629fa32dd26f22ca4d522f3c26900fe01e4495458189f6222c23f90a88ac749642c592fc8a670bcc5c344f989f2475c18b44f9a49608c2279cc431bd608aa250c5931a590d5e20d8356883f1e246c343b787ee03c21dac39304de17621d9cefb02750e4601c81c683df0f840f743658cea19dc5e542418f96526211bc2b117bd08769c7806b1eae4e8c1008024841701d4008879e8387075c94b416d82da010a0d6cbdd0bb106a65f68b7117c62aa451287810b8a40f209dc231076e0092089c2f30169036606082d0817f17b474c4025817e06b4532807513ee099406c8025162a3ee4a23878b04162c5c3c083e902762c4c1778b0101da044c3d7887b0bce16e48b091871f2e422429986f30cc2292c3a3413b835a29940128b15288e03647dc83e9073e01843c580750d260bd409d8675161a041c0d485db075e0ecc1da902f1e7906a60d68a65004a2c541cf80d91f7202fc581878b04de071ca718d85013104ee0d48b17035a29940128b15288e04ec58580750d260bd43c0839f00c202fc4fb82650416480434e85b922c2) (q (ReplayFast.packedGroup 6 0x2462ab81dd023a013c179866b096e0bb4670889703a645bc1f88121023201e403f8453071a0244065861d066a14e491b8667130219248cc8d6303ea104c6b685611af507d61ff827511fa20ac42a8e8904ee18641648e0f1c021ab469040cb875615441a690f515e24692048c39b06360474179866b0ba6135c25b82ed19c2225c1f883ab0242046408583410666057c29d923f0122090c86a80ab014e0f0c0bb873104f21e1415980cb1cfe3a4472e8e4d1d0e0a3c73a40cba47e0bcc0858ca90822032c415882d10aa214c74482770e161c1432083dd03ea07e47428521044e2f42159c3c11af909e691f82790f2a2154417889d082244ec7304279a47e042c13b82791c5a388c6b68e1d1c4a3884147c23907ba40e213cd19b1cb63a2c9d88d7a84ef3844a304243a47e0eac7068981016227c48cc8411105620b441a88550f263a2431382430c8e20942858e6a84873bec1e0870b24360b2470b41dd80ea013c17682f3023a338444b866b138a45bc1f883ab0242046403c84e52862090c1128555071a07740af424385e604740278ce1138a0fc41d5866b22de1394a1882ed0cc201e4090811900fe04fc2a541f780ea0bcc8618c7113e2271490841dd89ca3d6405683031bf603c20e9c075009e45bc0e981dd068248fc03c833307360c6c03f83f10756048408c8135004e024408e82f30216114c240866b096e07dc1218e5d24a6415c21c890684871eac2088d7d0782360c8cb8d6c83ef39644c48d7883bb074402741d385e627140ee81d305e601d408e804f07e2179c1d583f905da048408c807900fe3384335889703ee090c3468225209a2c8c4f883be84870eac8618317019227c486d413f827e2c92112c04f00ea0fe4176812100f201fc9fa88bf074107de0ee81d3023a013c1f8916f0756048408c807900fe0e341a690c32422009c4f894c1016107760e982f300ea047402783f107560fe430e81dd03ee0c6c1c6839b14a63a8c3338ce10cd6326c32a8c7b17b20c0c2b5827920ae241c7f741f785e61ba402741dd866a1ba20e9c2f3249a01d4090804f023a0bb485580a707e2179c012916f023201e403f81d306be077405741d380ea048408e82ed2156029c0bb865721aa198415783f102320bcc1a69449226e1a3453f8b650cd62de43b8825b09ca23dc0e98b751fca26720eed0f50aa1074608e8121023206b60ee820a83371b3c01241838de21c44a2d40c989e206b2057c3ab1d5e1f7c4f8897f2951026e03a8ecb1abe0bcc473404f819201d404d804f1d9638ca027c0c91c6e032471f80c9023a35bc064811d1da202bc3138075009e0324090811900f201fc08584531c3238c41ff80330c32105471d882b106620bc3d388830336380c04a91bb04720b240f88e2f0306390412086a9235a261c6dc831b12f1060e064804f1c32026c71980af04ea060c08e807900fe0bcc30e907b0c921804304860d0caa1f746008bd907ea1ab42288d8f1c725244253419b823a048408c82f3249a09f47188e1900ea0bcc72082410d5246b44c38db906363cec09a89790cd6009c1129098815f060c0648dee8137060c0648def0136032408e8d6e813710ac0c180c9023a048408c807900fe0bcc229809b015e07dc2158d9301d338dc7188033048502be32b827d015e19847fa8dad004e44c426b813f23dd026e21580c905e6114c07481d11c6e026c71a88e7090103a60648e02809f03a403a804f1d9609fc0c180c9023a048408c807900fe0bcc22990c3033609dc4f880f107f63384335809d0ed6187471d8d0b1732114487a8d6f1c6200cc71c8241272a390213bc27f02320484861811d05e60bb44e2866b051e231c18c419b83360bb45ed419b8232047413f81212186009c0cd82f301620bb467089c50cd623b4463926f08a1066e13f89f1075a02c2074c075009e3b2c13f8183023a048408c807900fe195413b90c3004e02b407890f109ae424447782b303360ec417982ed07ea3384074419b85e641ec861936d03350ace86182f3056e0f14147cce1138a3084228427784fe02bc87d42439c7e38cc6f78e350c321ed2027c04f05e612040fbc61f083647aa027c183019201e403f845303a2013c30f82f3156e1954334404f9c6201d408c8121023a38dc08590c304fe009c6b7809105e60ffc0198ab71c7e380c7198def015a186413b8625009e529433d882b106620c43c887e50f4e3e4c066855718e20d4414782b30fb21a942928e39164a19aa0e8c4b721e1066e17982ed07ea44020c4c3450a920d1a0c1c2f305da1f8207ac78b127e33e40c140c986ee03243c5949100f2242c3e592552962066c556837701921e2c03c87cb00ea242c92a82f300fe52440cd8bf9296203d4090872b0daa04642ec81630db21cb41768ab31526062455389f1246e52020cdc075024203241bb872b0daa046448594b10bb23b3c03c807f0f16524461c94b50db2058c179838506f2026455f850b0a262aec55c87d7223241c207ad1d120990326064807505da0ddc090807900fe0bcc0b180f515f62a845478aff0cee062456589f10336197456083e105060fec3b3876b078a0abc33082d90fae3eec576888f0a1622920cdc075024204640b182f315f60bb4550811d151e2bfc0c48acb13e203c40bb867707de1dfc1bb8733022a1a6c1ec832b07c6) (ReplayFast.packedGroup 6 0xf52045c13b096e03d407e84e7009e01d4085925d01162ac4014803923320f5430c846b082a20ac41a81af1c0a35c4735809509ae3c8c11c41af81ea03f403a804f24ba2ac409d919907aa11ac085808b0c3200e40d78d6b1b6a07ec11c80971c16135c0f7c3751c2506be25b919907aa11ac07a84e700ea013c04580290c3210544158835059246dc6bb84d71afd04ee25b80f501fa139c022801500ae2ac422a9199027607bc1648e45035e39420f7ce091c2a06be40786191f1d04ee6c08d7506a2203a07ac04f00ea0bcc7b684b701ea155c09d81af023a0fc492e82ed056e13b485581ef00ae01544c09199058e0d241648d811aea3e4c1a8c7911056166a1a4c4b7109239446b884d70c3200cc65a94a4858f12dc6b58e1500661864163841483df01d40d782ed009e49741798f6d027604741f882b709da42ac07a8557096e022c0f780292332257444b82c7082a18641ea42c7930212dc4158cb50f22135c7c98f6f10910ae63288690856f0bcc027813b08aa015c0f7cce1089906be07a81af0de20bcc3c58d8f0e4d06be07a804f035e112467a41af809e0bcc899813b00ea41441769191035e2e3c1c182b8835f0e2c6f78e3f0c82302c1418bbe8277013c07a803b00ea04ec07a813f00ea3b2c2bb413f81ea1bf437c813f009e033c37882f31eda109401d807504e24f5492e93cd011252ac176811d07e244a4218935112fa06bc0f7853f17d507be8ad91331eda41441a682f7058e13740f784ed0692537c5c741ef9c264f6415b41af807614f45f5413f809e03d417986f1226601d4828838b009e03d437c80cf05e61bc489986f50dfa1da47b68425007601d4085827107f60bb408e811927aa49749e680892252184c2188d6f12fa327447681ab0b5a04fc32a91bf255e38d493a8b910c8a190442141ab87ce07ba09dc18f011503d609d804f05e601d482880f5070a16b207ac04f05e601d482880f5027606ac1c59132835701d4179905103560dfc5c741ab8db633e207ac271009e01d4179905106a2456c12d813b06ee06bc0bd8065070a0e2c2d6913302320f447678c4107c206ac0a486db01e90d4609d804f00ea0bcc8288385071616b49fd9132867b146488541af86a223aa09dc11d02760524179804f076e16b417691f500ea4144032841107360cf492e913322a211bc0d784ed0b6a1f1c1a88f1d116210b44798ba088230bcc02783b70b5a01d4208413b85e6013c1db85ad00ea04ec208ce3b07a3242c8a8413b85e6013c1db85ad05da01d4828839b24ba0fc48a8846f226613b42da813b06a216e4371864e876f0bcc0278f6d076e036c1e8814908220fc49804411876e0bcc0278f6d01b60f440a488c512b601d492e82ed23ea12dc15f82f319c248ac44b82f1156d0f461e88db900ea013c9e6925d27aa0c6c1388039091e04fc76783ffa2a238ea1e8c31b03a20edc179804f1eda0fc498143b7863609c4027807505e6456c3a182ed023a046492e8979076e0f447cc83d71b720fc46dd43d182320bb41e883f11b710f463c5831b04e20bcc767839500ee32321dbd1511bae379c1f8846f0b690d4628c85a68693141c28c8c76815740fc8f4879d01560d8c1db43478db21caa0d1c3030d1613ec31a81a309e907f64f5851f15ad068e1a8868b111613ec94687d7088e110c1818349049607f41a38255038a0404128863503460f441ff8d132a1a181c75c88c914e601ac0fd855c87a318d430085f70cda138ca8685dd2745068e318863503460f421ffc6010bee12dc33643d1854636ca1a8c68b09f60d240fe83470606222c1258255038a110c3eb928d06a237243188635034754340d189eb15b6147c56b87890e4a3e6436d8aa906cb0f642ae4351860634ca0fec68b1116092c1818255038a094427d8443251a11b41a8836508ee11d46ab8d192342344425e8eb909ba08ac6b081fd14e50d9634584fb060618d427a43518d1613ec18186352a190d26181868b1116092c12a81c509f6110c31a928d241d0d1e181806086833a0c30c8e5886071a2c445825506820c0c345928d0fae49e2181c68b111613ec31a87d7251a13fc30185f706060d1c1288b272852023455e83f907e22ba4a698315077e1b7c54043478d16222c12a8341849609443eb928d0be60e440464335869e059e0b3910c8657174c23943038d1618043308b2e85e338fc22f8e3285b3015404442cf85de0e4c8c842b99c6238fc2358e36856f525474942b38e6a16f482c428f8a364d5a145c251049608aa13cc3c91aca08c401242778cca40c43ed4275816a4722121c1630496095404f81051b5636c2113c5a31729089625f85c515f10556111886e825326c48e4876b132e0bd201ac12903fe00d40aa8fdb083107e613381631932452c80c8fe083ef2d4c28a8505142907d67a389de83bb37cc71841d38ade04b209fc1370571032e1a48dd0815f013c31c40918d4e100203fc27107f501e6245804f83a601d48b7804f07e20eac1fc811d05da048408c807900fe0bcc22989c519c219ac44b84b703ba135c2e9809101960e341cd81f7190602bc333813f0c2a18741a6815f0eda090c240828b1df627c48cc84e7082220ac41a8e6b0afa2092065c091009e0bcc33581dd0ba627148b781210232082c37491808123013c17682f319c2225c04886e90449)))) (q (q (ReplayFast.packedGroup 6 0x18e60538d268c57099c3ad4627a44e4daa08bc03b022d185688c9272897f138425f460d84ce24aa303cb27062916ae50885191435166e5528f168adf01e405a4329809e11fc05a431d863a0ca46db41238b6a07a4060812316c10e261c4926a861b09041864521a2c6288211cc6190ec903a603a811d009e0bcc0858e311c6e35bc01984c71c7e1864235856f105620cc417882d0f2220d43d3888310a60abc6f78e03012a46ec11c82c903e23e9c29086410b3616ac52e866b19c2135c06780e88b574f544e3833706860c6c70c91951c81166e1578e03023a013c273862b236e38cc71a802100ae135c044803914b91486263810b0a42139c07a456f882a186471f44eda2ca316a242c055248a013c025445b8d7e2eaa205ca3b083629321ddc95309f90cf61fb888c82a715f49eb4125824a054a15cc5c916b90ade1358228843b3e2c0f2c11d0d3106b69ef8454810b013c042413f8caa199a09dd0d713f5048e3208a40823f0fdc7e58076822f015c23f808881530d8c67840838276383203bd0f1023e045c08c80a903ca01dc15783f107f20bb413882f319c21ba415c80c912ae020c0458c1081070abc179861f09ba326c118813f0105047e0f28077055e0fc413882f302463384185811e8153079403b82b7015204640d6839b043902a617991c704e2048c05493330e9a080c22d8020856f079403b82af07e20fe417981170ade06b42a281190776116c15b8ce10615079603b83f107f20cf4205811703ca15ba205c27100ee013c85082af07e20bb417991c71f9a102c27a433d809e01dc1f8827121420abc17682f3067a02bc205d1c70a0e3f347ab433d809e01dc1f885ab055e383401286cf21e2079626e8078822f045c1f8833d071a0e6c03b84dd00f2087426e82af07560bb41388123214216ac02188e519e207941dd845b117a4e3a1ddc2f319c24cca19ec1170a8a01e41c6839b00ee0fc419e821d81ea087219ec2af05da09c419e4117871a0e6c03b82af07e20bb41388117043a03d419ed0a119e2047a10ec077055e0fc403a8e0d1f0239fa08fc2f3056e3d5c19e84f4822f013c48090a119e2087203bd0f101b6045c138840b04160fe4270811d07e20bb4179807708da047c03c915b0b5a13b41eb938e823f138408e811705e645942c3811f090a479412785ad06fa0eec4ab4077822e01da205c38d21e2138c27080db023a0fc417682f319c20a5c20593a308da01e40ff8d89117907fe2368a0280ef047427a83f105e6392433582f305da0fe42c391e506fa1dc48b2811d09c6036c2708947090a01dc1c6859a80ef09c403b820b1d0237040ff8b1e8bcf4a74402407787e2086c76c83f107560fe4176827100ea0bcc09c801111ca05d40d680d100ed172e92c88791156162c3c290eb0dca51cc8a645a79f76204445b45a3950a2a645688adb14de258c562459b99c20a5a0d6c271035915be07b807e8ac30fc47ab45259f623e02045c08b1c190346068820d0d361592285c7830c95137e26f91fc8a0f225417981f68a0752dc7bf831481c3061c36880e0898b0abc6a7401f803e1fb2121c0fd04850ed61cc83b487731d9c1dc43618eea0d82260c03b0dcd0c2e02c947883cb079418544bf855e456225dc03d01be085c4bd44af8bee377a243c31b1df911ce1d59224889b003438c444786364052216c9091a05106637b8f38800300f400044138c662562134c269124d10460b1875681c301d4070427f8c1249fa0a2c27f02890eee35e83ba87731dc41dc440d83c6173c0b18d51093e2304629876f0ece1dc487c81e708261e0420685230a5610445208c450a060994215841904ce412c56b4419988a148c0b18f7b01e212bc41080d515ae3fc425d85410e4a3142209c1e30b9e101c51d8d51093e1dc40f38f510823092c7bd8952880f175c08c80f51ea21dc46a843d1847a41e21dbc16513350dd628a8513144a0bcc5f4435197ca16b42868ad28587029c161434980da3e3489f42d78d0619fc17982fb131e02d2163c5130a0a2d4215bc4f5273a0fc49c783f71e823f2c27642af855e195c77082ed04e244ac09142af8cae013c03a82ed24bd032e64580ca835f4ff49e340218cd643c451c8021056e30bc1778bbd0cfa06bc059899f220613d45fe87a8835f06bc8788b8d00420bbc5de82b7185e28e4132878d058e26c415790ef10121ec47aa806528120e4c706879d09e90abe5c681af055e3832163ca3901de2e3459a896b186d0ade0108b8d21e206bc1779067238a38344c2899f1f5e13d2010cc3721e20bec0d791d3238a0adca23808d058e03948eb898527f6512c18a829b05de419c5f1802112224e3a163d0f1035e511ca04808d171a0bbc8338a28856f43c40d78c35056e145c8e48acf011a50240728c910716341215bd0f105f61a0c1779067171a06bc15b850111164594163950d1eae4dac61880e5284e514a15bd0f105f6471434183f705de2ef483381af020a51e415b8b8d058e54347ab878726d50b1e5c6808d133e534c75d8980856f2e340d78b6f22ce307415883d31c0907ee158890e835f43c40d78c1d0cd62e3451c83c907e20bbc5de90d501da0ac45c68e150596380c3fb82a11f760b5a0d7c66b171a28e41e483e3166a0394648825d01b21ff41f882ef0f6235bc6c08bbd054a101a09dd19908d6) (ReplayFast.packedGroup 6 0x3eec43d82dd0eb217a2287cf4d00c230a404084a904090dce5a584b102ee2d0c3c4837329223d345a291c50afe47cc17786f316323ebc595837f1f810dce0ca84b10a6505de25880b905e627f4286826516963dac3d48fbb0a1e2cac0bb83af14e105de5a584b105e627f428682651ed61ea47dd850f16561bcc3d687c301de0bbc0128b190cfa0b748778281056249bc1b98b31168a05dc399857f17e62c82287c2f30a1e27f2258c2f313fa2d2c1cf839514e22cac03684b105e627f413286850d062c645a194030a1a43147b544b185e627f45a5839f14e201b41ca8b2b04ca12c42bf8589168a2cd49f98b4313c60bcc4fe87a91f76143ea01850e89632d2c1ca8b2b073e29c40bc82f313fa01b41bb91570f8a1ebc2588b350a36197c076850f85de2c62258c2f313fa2d2c1cf8a7100da0e54595817906ee455c3e188790f7e204413284b10ebe2d32258cb4b072a2cac1cd8b2105e627f42868b4305de4fcc58c829d168911362be8f1a85571d84349906516960e2c2c58dcc80e3146c13282ef00e22c620e5c07b205209bc07085a51696072c1778b191f5e12c4a678b2b07023f420e5c5a5169601ec040902900ea058c0c381cb1f5e229c8f0819f072636fc9e489311f0e23642878edd245e0c1422641cb969216945a58065299e2cac0e583811632169c14187e70555072e1378535169216945a5807513fa01941c081cb129116961cf8d3a8a6b01d44fe807b0102058c07580ef106e2d0c49684391299072e5a5826f00ea27f403d808100ca058c1328535169241943e98b4308724f240e58b2b10822c640838f65067620dc49691e28a6b09bc070902905de225c58c84b125062cac1418ea10bba3a7a258c2ef163200941c983f116560a0c26289808807091c20143c38ece0fd41e1419f84de06140cf44ad84ca19041bd87d3021a3a0a066c07502c6061c7da8fe3038e015c4cc8930812b042c04a80cc894b152c35c8f3688e301649444465806e4f7a231c45305e61194046846288cb11c417984c108a6324c4a5806a88c7118c6d284651a2111c622982f3011a11c46c88d0888e3114c179808d08d211c4686448f82c6342a1dec609243909ce0b1827319450e964d585c90b7e297a168ca5114110afe5428b9521d62e02147c4a50f4908fe147835084770b44369801d057e430a0ccc51f04ca1e14036858b071641f489f90e10ec608fc11d8198858f0b1c83442e3966e27ea170c3a51f5d0afe17082be802f0dac319829b002e1c220efc16522a104a62a4823129ce26148eb80e3234200fc0ef80a30cf6122419e812885a30b8c98e42778b56146c508425780ba0a6a0ffc65505e6513464981ff04ae120413b84f708720b4480190051dca3452168c48100ae058c0408ef30bb6155213bc1ff05e6324c32a848100ae095c8e28163095a12c4228800d2006061c13b85a90ad61f3213bd0e30b65095e32a944d23a6324c24082570caa173c76391f708720ef212bc6550b4a07fc1798c93289a058c1f994a31dca2edc0ac848e83ff324c24541a983fe02fc8f986f10dda0bcc0b18c290cc6475c7f3865501ca06a429a86f30dde52d405991b905de09ac03082970792046c1108d4b00ca15342c086f703ee132c4d182d1178a1ff407687b104ca043a0ffc0bf02c630a4331869d237106a62e790a4817f1e2405f87210eee0bcc37d80b524f20e7c05f86d50e420bcc0b187890eee187433681a904ee1f0436d869f09c6136c37d80b507e20fdc0ff80d508b2000411641ff81e6095c0d1854d089614ac0ff93a283530bcc0b180bf0c3a1e2436a87c10e421ddc33684db14ae0fdca5882ef0e0e06a414a4707815201743bc46fb8c3a329a05fc78905e6058c05f84e12342038c24d93f5130a1cac489942308a2087424440bf8f12058c75e80be8353116407940bfa0fe1cac10e82f3016a475c4c286a10f121f342f6846d07e2511c1cd80bf03520ba424346e78192255a366c0c500491b1e01c80888ceb44a48a3466981fa09a4a1e45e78bce21ca149c29307162282149c29315c919360b284948c571bec1bb82ed05e6338433588970dce49542ee85d30995025604a80971c1518362e78cee892f125c8e145998cd24ed421e43ed83c20f8c1164391801600545ff421584ce01d4a28807b0102316430641b1806e08542f9406f80de098443c887b0f861ebc0d8823f0cbd0d5601b8dce8513061c133862b07223ed20bec6e507da190428f82650f0619d41bd8fe90fa61e8442d802b112622640348813115621440be871720123c3c36686c7012e166432682890f2e0d5439e42918522018a382c073070a3ef2381c0f91d9d1be618191a927211bde3738e368d7f1afc6b741dd83ba397a373d12d1bed1afe6c082a11ad1143e4fe8b430a1e2d22354c11d009e0bcc981808b004a16d46c091f91ca11a9617393c28d2327f45a58b5716851a3601c9243009e406a345cb9301822cf232fc26121a118be03a82f4875f511c1cbcfb9075e0e5c31783e8872f09bc3c58185205e0e5c3b8868b29c518be137878b27ee0e5c2f683a505ce225c32f862e875f09bc3c5818527ee40bc1cb83af19d603c41d2830a8d17351c6cb467b84ce1b443064669a2ca4e64a1b4651820236aa139c76f04e5192e7b682f305f518fe94c863f0a32226a323ce731555)) (q (ReplayFast.packedGroup 6 0x28945ea8be7163e28b4860825d0702467225fc4bf0d960f6c4fd8b3903d22cf42be8694897f0e1c4da8e3a879b488408a43c399160f0a1a8c187019a15da065c0cb00720d421e1cc5514862cfc62885c90a3e234a065c26f07f61da4816944700ea07242018999078612fc1e68fa72002413c06544bf83920eac24a8037182512c603a8f471dde2c9c0e444ad92e2398a0f3c1e72a2911ee76287131e0902160428088885b222c544842c860f01d4183862e88b708c467f8068883b2edc46a4351811201547d342d99f3a0b6481242e9830a454a162c26f033e398c86642b980f602044f84227811a0e341cd804f05da0fc492e811d2322046403b80e11562022c4c0841d1782162c23741ed871a0e6c032837703da089c0278f81150a2e045ca8263117216d47ba4227816a2ba20f6c453011a0fc4157845307360eac08e925d03da01dc25880830b6a0ae426b8227182e057a15cc1931e4d089e1cd82af05da1aa20f6c46d07320e6c1f8808d055e0474258808d023a4f3492e84550766015c0af41bda0ee4a6a073c16b02ca0fc403a81b7037a039c6d88163037e05740f6846d0c3e3e5429f84d30cc64504177828f037e01d42308d43044e13d2147c16312e250e2113c44b1102005465e41ed87e2039c35186a103da511c69b41ed82ba039c0b2815902d20fc403a81b7037a36c435186a102c606fc0f6861f1f2a14fc26986631b2a0a3c7278a0303d6461c7ff82c524ee3e741138b2905723832147c1bf117a0bbc7ce8d89048e32845018e131aa62dc20f6c15d01ce05941f886a30d4206fc2a586b9051e22f41778f9d03da3cdc501826d2746161c85a428f81ce1a840ae81650a9605640b483f11c9e280c29581bf1c9e058c9c78e4908b6428c91683510bba402a073c1bd037e01d40ae89c50dd20fc414780e714763e741cf8f4b04362fa45128115095a2f92073c62f0cd613fc898908f09b63e740738f531fee3faa147cce1138a19ac03a816308da468430f853f11ce01040b281590cce48dc1479277193e38348b0847a82bb01e405a841b02b9091e0db81bd0585057603c866b016a187c8e281630a7e324c123910506521e948e991ed05d2010417783f102ba000c136415d82c6057493b833d89ea3d5c0fb424780f2058c05a861f1926471429f87a50cd619b42a491d323da0ba40208489272243b40df833d07e2012c3518247097e273474a85091c26141c74045098b76402c2ee821a897f0e6c64142e980f202d4020861f02c61a2425f84e101c65084360853f23a619ac8e2866d12860ba40b28cd7247602fc2548041067a0e84457874d06ce476a03cd16f00f104be7288e051c8a391c0978d228187030c36644c38c3e468c03044b188a601d415780831f01113660385131815107603a87f3159d0fb61568a4c872f16f450c43739a82366216ec11d10cd056e0ad822a858f08c40018e12855b239c97c84fa85570c448e78314854f04b41d886d2850b0c6c3738c5e84db45949d14261a34617dc8d441db866e47fa0e5c33f1fb905fe3358ce1138a37820becee50aa105e6664912919a905de13583ec825f473427487d11071043e8e98fdc81d70a5c67894d51ef900be019802f1a0103861578e0c81733a6c3e6407198ca4f243134069804a01a453880b900e22d142c2817705e627f403680e104c2429c3df886122e61f0c43c87c50f5e4aa4215817b0dc61c0449b893b0d224f5c803895f01d62c6408783ef016e1e8c3c2933b025e48642cb86a728ca18ec31e885f0f2a076c2fa8b4d0cf2463a034c17705e605e407080b900e22d14380893904de1e341778b1902fa191459a80690d221a0c0488b2b07260fec0ff888b12e2067a048c28322ee20543f582a680d302e40be863d0c7619140bb82ef16320bcc072817913fa03840388b450dc624dc03482a303962cac0bf91770bce205c408867d0cf2219445485672176024426141cb80ca0e4c6b7810d123d05f60bb82ef163202e43c2817900e22d144e78b2b02fa01947ce417d81721e140388b4502f20384371871d11661fbc156417980e22d142be80b882ef01c45a280b90afa02e43809065169203840388b450dc63734458887d02ee11344fe41779692038405c8071168a1b8c38090651b9a22c4432887d00ea09c453892a3085605dc0279259058e0a146af41779692038405c8071168a1b8c38090651b9a22c4432807514e24a8c2158b350a122d0ca1b867122e903860bb80e1165505de1c080b881c302e40708a71070e2c840b5819e81c30e2c05c407180e243c44fe407181c202e43358071166903860be817713fa02e438080e114e2162c0368691087220048038b1904aa05e459586fd1f3d05e61c586e5298a05e4141929e81c305f40c39029039609bc07082ef1f3a3ed40128b1904da0fc459582831302195c161417d82ee27f405c893712762d241558a71030e072c1378f9d1f6a0714595837707322c840be8b4308721072155cb4902ee27f405c870120ca06620bbc17705e60b1c07e90870872013c13882859f963534241417781720bcc5a4807514e21c040bb925910f222ac155850a82ef01d453880b9113221f492c40b98cd62d2c49c82f313fa09942588177168602e41b98a7104de511c177839716322cac07682830a1e2cd4142851b168a3d542bd87a90f5e) (q (ReplayFast.packedGroup 6 0x114ca42878100de047c9378281024e09dc50d88f50c86263443c41278f1a0bbc305865a823f065422994850f02098c2c48a170b2a05ec86587c3107e144413b888110f2034606888c1072e179206dc58908a6036a045c589070a114c04580db805a38ea045c589070a209c012878100de098c2298a0d01b6144428c80d1011628642de8ce920b6183a06dc385032a114ca4292d080df162428d806f250d022e0b184070116286a068cb9d05e6284a045c8c1110101de13b88011e2900b606880750116049c03b80fd05da0fc40168395073603dc608807505e613d40c980db004a54349c783db19962e5a045c11f01a20e6c1ca808b00ea4f5403b80fd07e20eac17683f9005a09c460881d1090e05443908f990cb2510c009415187360e540e88c8d219a121a068c075005a0bcc2da8f811d1d022e08f807705da0fe41f8802d0fae357c1818c170d0e46a4044803901a2022c1c6807505e63e0460892471b8903461d580128117047c03b8d5f022e01d401682f303da0e82016c07501160bb403b866101fa1c8c016925d023d022e138807505e60fc41768077075603f406880f702a2047470689810136020c04582270042471c4c9844d03a2080c2ec82832862255c5d94151823e0bb403b80fd01a203dc27a91a108da4e4c0a88d5f1a5212e401084e304da1774a86415185e6133a07bd165276a1402068c07701fa0bb41f8807505e60e341ca80f7023e468423680d102a243040cb81e907ae13ac3a5419785e61adc33540d1871a0fc41d5827100220344105415182a211f41ae938f1b920cbc82f8e9682a30bcc03a8377022a2ecc5548be90cee1e0c34b889311321fa445593f917ce06442b281cf07de34cc70a8dc90552065c0ce82d5048903de1798395071a01dc07e82ed07e201d492e93d5023a03dc0a890c107a9054608e83d5023a13b407e827105e6054401d8199248e022c4ab8993073a125a0ccc2f30331054608e807527aa49741d582f30d36009c48b8057182e05440ccc1e907ae01420a8c23109ae262a07bc38d075609c4008820b01ee1a6c1084127823a023204ad0c1022a2fa45548199144901467248fa7017e115c04a8037023a1a64444821d08ca023406f805109c606fc0e08307080a10440f18ff2812b02fc7d384571be2390c7268d710066131c1f682d900ae022401c8dbb035a20a426b85d310661ef43d38127012a177c0a84095811a0f34157809482a3135c1d580750b9a05444408a1106061be433186651ee5054603a8dbb03e616e405f80c1148a28fc4d7852307f2511c1cc855113f2491c3418d36824f16e405f8025079a177c2e6819516762d040a8812b024e26ba16cc2d909ae02fc22b847b060e0d446af808c88f70fe417993910d4249e457491271a6e241222bc32909010fb605f8df100410f3604682af05da022a1e2c41b0a0d0f0e27e90b70a010eee27d83bb027241da1aac4ad121a222c78b852d12110d4607a8a3a866b27e426040bf817e1b5c16cce491c9a06b62ee8e4e817f187c01d804f083611fc0d68cb3030202fc2a185490a7a0cd41a8825d1dea3bfc2ac835528420b648e4435584621b3c6ce8069004a0314500425d8a7a106c2a4861f0756141c12681a9192647148f6825c86a300ec30f804f083611fc6598181017e150c2a4853d066a06b438082d908f6145c1094335875612ac2b98beb0e5e47dc127825529ce195c07280b085b3106c05f85490a8611fc0278cb30302187c10e823123da0b640fb819a85b314f42a4861f0756324c8e2825d8f4a0b1a05fc47f009e32cc0c081ad0836392405f8905049902fe20d8e4908fe32cc229861f0e560e5405f87890936400464991ed1ae2391c25e8848835b11fc20d804f1e020fb4027841b08fe3c0430f81810a0e19b432b8efb01ca08748e4418199264e420b0c3df09fa1acc35a8146824736ec717831f1c35032e13783fb0ed6145c1d5812302c2097406588890245032e13783fb0756048c0b0876b0a2e01d448a9423147639fc03a851704de0fec3b581230756058448a9423147607247db944703be032c0b5846d04a615247964161801a0d52091c26f05b205840c0826f288e06b464781ad21e6048a0d6c2d9030201d41a8833503590d4616c826f288e398c20181c7073a20dc9738122866b060413783fb0ed2511c0b2853f02463f8c523418185b209bc0c0816182c2048c19a8039008211b219ac1c91cc6100c01d883708aa428c37b846903b905860b084948303145c16c826f07f61dac1d5825d03010b6632680ca84bb01d400a891500aa4f8c51d86f6830309bc28b80750756060412e85f9040a12a451d92371c19097628b917a83030224236412380c238ec065826f07f61da403a83510246428c92a412388aa1bac92a40cb81960cd428b944700ea018478589990246447c6cf40cb866a09bc1fd8769288e0d440c0825300c20cd413783fb0ed2032c1e1803904ba0b6425843c3858a317a0c0c26f030205ac0e4819f1f4e115c634919105be0f1418c433587863b5c03a89990a2e0f0c13783ab117a0f3421883350dba02721e2c26f07f61d9c1e283cd82d6100a1e1d447079a09bc1fd87690a2e511c1e1807506a212fa1e1cbed163e0f745b8425da88e145c0a4826f07f61da43bd807500724f7c2f982d9216a073c1e183cd097e) (ReplayFast.packedGroup 6 0x27b4543816f00d2039406084631eb62b3c56e819915ca2e1436580710742366a0b7c3e3158e2a1c1e48ae702de16e42e78ae103b2072c1ad8523009a3b1a0e5c73702a22aac438886b104622ec1d4893503a22b920b7c1cb02de083c179888d01f1072e026855481b30f24573815101b20f8c5438ac7039e16e411281e30396074c0f481d1170a0fc472041e984d60bcc0f4816f28ae223475641d385e6054413583e32516074c71341e987c62b1c543826b02a20bcc11589850352413c8df84f305de352c54d8faf03f5074e91d84f883972a1c0a88aab0d861b2c57281d103960b2c40e92d483a30544555878d03a1073e39b82f313da09940a88aab0f1a42cc36186cb15ca073c0e8c2f705f22ae41ca82ef0319073e17989ed04ca1e042f2887510364b540e5c2b11a7903661e48ae700d22a1c46888770ff20bcc06c89ec82a30bcc4f6815103960f241f383e1150e2b9c03487f1158d072e17981cb039e2b944f6838d157217c405a8ace83972b9c0a8878d05e627b49f88a8701ca072c03441cf82a20bcc4f693fb073601a48dc8a8715ce072e06083dd1b3d02d602680b482a31e340a88eb90c4e0e6c15a415183962b740a882f313da1434077878d27e22a1c034896b15cd072e179804d016a120421c890b22910706026848083331cac0a8c04d022504a602682f3011a11b456740519212068c216404d825206643958151025219ac17986a102c606648e285490c3e47b464988f903521c0402680510a8614f412e87a5076616041638de4833304a433586a30c3e06643908c88833319ac09481a9009a01440a881630d461a8430f8e9b1b2a23ec093818309123d4c1cd86571e1a09fc4ab8f5716e504a6028866b05e606640e081cb03020934355824102a219ac17981990382122402680bf0396150c09484cb00d2508410086be839719ac17981510332070402684890076015428b8084838350a403041998cd61a8c30f8199038201f68b28f531d3601f20e0c151033219ac1799429009a01440b186a30d42187c64991ed0cda474c8e281270ca607047ab80e5007e32fc4c289212846027c228826b03a507060fb950d096616046f24199809a014433582f302a2187c24480bf043a06040fb824d23da19b40938efb07aa1c2c0cc8e1705920f020ccc5430a7a50cc163404d838219ac0a8805103320bcc30f8e9b0f9a47641f88061022e4e44126804d0d56072c37a8fdd0619072e1268c571491013633582f302a2014430f91d907e2018408b939103ee00ec0e08163033247b402683e707c201a4a108ee30d7e0cdc060819f1352293c4f282d11b4628da026c61f0cd61a8435181c107e2018408b8e9b0f9a47640e5816b0806398c0e783e704de405c2ea899b009a2d1a0e7d44d0d5e14f430094ef0dfd072e30f866b05e607041f88061022e01448ec93910526293c71d41c18cd6054430f8e9b0f9a1bbc3768c0307e201440cc91d908a6018439581170a86132c2ee8cac8333187c74d87cd23b2066424491050ad6472a0ccc63305de225a0b0c6cf04623834012405182a2014433586a305e6187c33687770332049c8e991ed19261a840e581c1039e17541f887770ca605841a68f89227249f400b81f90632401427a41cf8ca6474c78c83f102c20d3493e8330838319ac179815103321a8c30f866d0eee072c329812719260704852806907e21b3a0e0c2f30d46187c33687770396049c0e041cb930a087463f84f483833a0400181ad87e208c2028c66b0d46054430f866d0eee066409391d323da1c842a181cb0a7a104c27a8e8100a208749e282788333054421191c50332018437b8055053606760cf80848333187c336853f0a92151476e872b286631b463385bd1d0105867068ed916e50546261861f0852002c8d1866b0d460bcc177802107ee054417084f505f60fc430f8f791f2a19ac0b091e7045225dc4eb943882c30fc40a88cc70c3e3de47ca91a30cd61a840b08537101a50fc2ea416188b611dc1d941518c3e3a6a093c54502b900be1908d6c80571bbc8694019803200bc093854502a200ac6bf4151803200bc09385451a5634bc2ee8d30805f00bc692802b1ae502b6065808c8053254c01380ad1115006600c804f024e00a404386830d1e0bd2043c163087a021420e92708033049c014808701fa054400c8057078505460148088810f058c0a8810512e2021a0a8c16302a2015c55e80870e56409c20e86d906a905460b183c2824f414c6b1812702a21cac2a18161006235fa0b0cd63024e0544395854310fd054679a8029033202246b181271e6a374c0a888e70c3e00a4027847f02c6102c0b090968333358c0938f351ba605444738c1706a2013c2054197a86e03d20a8cd63024e3cd40cb867f02a2058c65c41979e6a358c093815102c61e24014861f1ba6060c214869f14c5060e17994290c3e0e541cd81512002058c3c4841b03063a6c34f81811b2a0f1432b819716c60fc477d8957073e0bbc4f485150c21065e3c4839507e23c320a8c2f30bee1804340829f0dd650a439c41279ae600c46de411f944614545ef40ad815a03c206dc6f31231034664b939105f5022e3428683258d01be3c083850b12209c012808b01b601bc131831b08a6047c1ca8a1d0d9618fc322871b0ac6286c4588511110221f4068411f832a))))) (q (q (q (ReplayFast.packedGroup 6 0x28c04082f505b60aec337406380222e945c9857b00c501ce30a9070809705940b5802516f6012c1ed8bae809709bc0b58b7b02ca00940ac814900ea286c1328011174a058c0258baf0b9201cc031829f0afa2e0c5d6933d0f16511c0fa80a317161d1403081cb05e901ce03a8a1b04ca00445d28377073e2eb42be92dc80c70a9c71d404b80961e045d7404b80222e945c9857b00ea09dc0b280250292286c8bc89db10ee2ea43e7804b0b7217340618208809701d40b28025175e00445d28b930af609dc2e48f2480232ebc025802500222a3403185a51759018e0088a8d04de018c37e8cf51efe0e4c0cf80cd0a8202bc76e406380222a3438f826f175e01d450d8265170617c45c9806313363ed40a4816b23fe01ec5bd821119e642c45c587471751018e0088a8d00ea286c5c18baf07322dec365829319e62e745c589b31752421403b862e8097004454680751436061c0b2804b073e0e641c98bad16f62e0c67985f117162e4c0bb83e30ba60852025c011151a099c1db40118096004403b82f48097004450d804b175a098c92c887b0f5e0e2c1a4401180962eb40088063172600b45d7806f16f60f9c2da838b00e63b6c1b9819301664d42031c04b0022058c02780fb05da05d40a780fd0cd2166403141759706172c5d6414f809e00440b1814e81f7013c0258bad0022058c0c882b124b221d442682b902ea2e8415a8b6901f60a4413442b9809e0bb45b482b5287a2e8215ac4d1217d0ac60088163009e06440a78175809e2b54a37843913164aaa0a7c5d70a0d012e0258b9300224fec5bd806f175d012e378818b015e1e2ca4887250db61b545bd83f1029e122c240804f00ae0e5402583150645053e36a86db0a7a1524281832280232ebc01281950f0200440238bad20ae206443c87c3102622ac0a7838d02e9053e5d780250022011c5d6881910ea206c43c88ab10261f0c0ca90570f02053c0bac42f1705053e1568f86808f1bc436d878b008d00460128baf032a2dec1ed814f269a2eb40c5838505620fc46dd8175138e004450d82f500da01dc6a242b19b72271c03042ad85ee0c147898b8a815f02bc3a983571e2902be02780af091210e4283429f8afa15fc14f8bac85533cfc8b58152854f0e1c1bc8385175a2e0c14fc3af15190a4e1ed805e8187030c0608b9c84ff0a94151835884fb145490a4279a4ae38da113c227090107e6673820703f1089e20d82ac8447021403042218cd606a4087421782e209e2106c26b03c60f2c000822c814b4014801803b00aa009a043c039010d028e3c5839f044d017e3c083d1224900f619c8552805728ec20584828003088410b822321ce05c41d5820d02ca00f416e802b00be027c494895311ca0004238848909ea08fc51d950d1e561e3405183610e49028e1d08eab19ea120c20d821280bf00ac10b820d02ca0b740b8822101e2017c1d0819106c60d7c79583532a19017e10b820d01e200ac0b282dd0442088c873944b0f16028c9fa805f1321028e110878b2896085c10680f10056059405193f51961028e110878b042e0834078802b075600f40008613044608841d592bd20fe0f0c2528fad214900ae10b820d02ca0b74110822321ce05c41d5803d0a92150413f80f10526512c3c586d50db21c847a3848b014636ac000805d04fa00ac37440a38756005405280a3196243e493b94e90ae22f347ec8cc485270eac1d0869b01aa043a13fc5410a92085c106816505ba088411190e7075600f404f892912a62394000847117d6120c13f81df2a1909fe10b82210756027c000803d0446439c472892912a611c413e802b05e909f61d5869e84f3058c13e826704f22484903427d810227d4040803f091509ee2be914f1a1e054a13cc1630721093e23f853729dd063e341848e802f1da400b4063831e018a054c24f015109d628883748157195c055422f80ea08ba130c47f04c109b60168ae884bb00b493c408b85e6022a12cc603095d070e13581c2848b1cac90b42418b7209e211bd2690b61059e0b18166845f092c3c3422b88a61d42114c18504b1089e1a3872c844b04746a5421184fa409a107ca4b06d60a9a105c3f527e2182c36983170d4217ec982420786420cb46db41fb9b7237241508db283f3372c716831f19cd07de016808c83e70e94501851d16b107b613d86030536182435a8e6683d3058c51d849f16fa07a42fb842509ca07b43b88d510b5e03cc4b641ed893e3d449f08251289d07a6298890905fe338439f41d391161dc485241d18d5e50c20e7c22f045a508ca12402f9ade00bc6c141cb82c60ae404089ad078d06665da823716e505be4b58d55047a081c43b415185723f7a094c78126bd0366a0a9418812310c4042406980d219aa038cf9b069901a60a88aab05e627b4573807100d22a1c1ec82ef00ca0bcc9c7916d130a3182034c12900e22b9c0a88aab05e627b404890031f162a1c1ec80bf1ae2030413a8068812301c4573815115562a1c1ec8d2280e301c417983f1170d01c60388ae7150e03640a882f313da024456e80ef0a1a25ac03483e302de452432382ef207505be5638151155652c455c919f06f20be41f88e18812301c40a88aab0f1a1a0c7a686af0c3a1b7c74d93f31de217b47818adf05de2ae49cd8a9b06f20242038c3f301b22b9c0a88aab05e6) (ReplayFast.packedGroup 6 0x36c4350814301aa11b404782971ea602ac14a8059238a504428080e70b9a0344041941311023a12041ce0d01060f6489386cb1ca5023e01b81bf01aa11b40a183930f1a1a84650816504de01d40db8db1073201fc17783f1073e023c06b8663048e3d5a06bcc9100d5035601b854501cd023e795814a806f050c01b40839c1a08fc7ab807b852a016407b4037873201fc17783f10f1a0e7c1378037038a42a48c580a90d42023a01bc26f073e0e4c1cc83f100fe00dc053808300f60bbc3c68075133217cc9ef846f04a21a84208828504a5029e03a814d0296255c6e28233148e53bc08b918a81070e6401b807f07e20e4c1cf826f00ea020c0a6814b0852255c2fd86072069020e03d839900fe0bbc1f8878d073e09bc3508083038a42a48c580a9011f0a14089408380fe0fc41cc8393073e01d41678b271d7e020a03dc39900fe0bbc1f88393073e09bc03a807b134203944c2822f23160a5406b8957022501ee1cc803700fe0fc41c9839f04de01d4053807b246a03cc050808f2316063c47f895704a608fc73f40a780ea058c6ec80d51f6606c40718554806f01fc17783f107320e4c1cf80750016003c14a80a7037e00dc01d808302860536223814b93aa04520a1c39f0732050a041c2ef0f1a020c0a1c78d0295020e35084c51496020c4c08957249d029e0538143007e05a43c68399073e052c271855482971a8469b4143814e0e6411083f1014e00fc137816923160bbc1c9800b052a01fc1cc839f088e044e129950c81a3303c62a8c4f148a2f0c62490411681029e0b48043084e09bc8c582ef0726002c14a807f00ea324c8e284f5089e034203fc1130842106c0a5839905de0fc43c68393073e09bc05381bf0372085435084c501721dbc786807f017e106c08791c523a6255c37f81431fda093c70940a78842106c0a583f10f1a0e4c1cf826f0d423da424480a708723a6c8e98308814f108c0b1814d014e05744b040a7883601d40a781b7014e0cf20a7c41b238a34720a6c4890842106c2a28c890c6234720a5c3f10f1a01d42b794210c3e038c350841b02ca08540f29423091223bc6444149807649ea015c02b16b61eda07ec33f1de2043a07dc2510496398c44640c385de0b0205dc26b02ee00047fb407f80fe1ee2057c5bd184d028e2e4816e811717e4304865507bd01fe188808b251d01ee0f2911e80ef146c28c89f280c7018404080610f1601ec3e58163296a265c175801d04960812025c2292321012601c80850432273200dd241221a08644e3401180ea0bcc6c64009803607c403180091436030c5ce804b151a00445d281f101ca15fc28a8da8801300241bb8049009e1c0c0258298809300240258a8d0366018c5ce801b0b8e012c546825b00222e945c985830326178c43a881b10f21f0c00483770f160bb403f8b7b06fe1b6c5c18baf055a0632004c04b151a006c0318b9d00222e944aa89510afe171c5d788d10f0221dc4428009175a53ac03b400984b615fc46888790f86429c43b884b10ea21ac455886319ca052c0a687810b8e1b8c46186c50d9245cc95193f90092119c31280a3128a217c42b879500121fd441785f5017610d420b84930a0a1332051d09f0b821244200401b975e02bc012801b175a4fec5bd804b151a00445d282630afe183c43c87c3102603ec05190a7072a2e0c036829d14360bb45b440fb804a006c5d693fb054e2dea057c0630b8a2e7200dc025175e1e140258a8d04c600445d2858500c62e740bd801b0b8a21e4455838916f60f9c0578b8307060aa42af883b04f502be0258a8d00c62e7400d8011174a16143c2887911560e245bd8863254610ac43a886b0b8a098c0bd873303ae2e2c3b583eb015e2ea42f0873b03b22e8424686290f3502be0088ba500962a342c2878500c62e7400d887911560e245bd81d70ece218c8b985230c19018e5d7806300222e940258a8d0afe098c05785b90ba64f5c0128879269a1f0c40988ab16f603ec5c18733119e2e2a07dc57f070653148aa82a310d902be5d78011174a018c371804b151a05ec05780fd01f60e345c18149004a20642e488790c9e1f0c409827f2989052607e80fb071a2e0c5d780630f0a00445d2804b151a15fc13189a707ce078c1938ba910f216f40a940fb815e2ebc031878500222e940258a8d04c62dec365806f0ad2302407d8b9281fb02bc05140fb885642ba057c06300960e2c546406380c62eba03fc04b151a00445d2857f0e09018e5d68063004a00445d2804b151a15fc467807780222e940258a8d0afe234443c87c30f1605ec5c5807716f60e6c1f0873300fe2e0c50d837f00da455a03bc011174a012c546857f070a209a031c78b00ee2e2c031860a80ef4fec5bd804b151a01dc1c280a380962a340088ba50afe38ea03bcbaf27f62dec0088ba506ee0e545c1917107e2174c1068ba880c7174c0bb800119f9012e0318b7b0732012c4858bac8097012c03b819f170501de0088ba50afa018c5bd8399070238ea031c04b00ea00445d28063175a22e42be86e300ee0ddc1c98b83014620444549261175d028e0088ba50afa286c14e8b69014622c443e8865259642ec9ff8f1481470ddc79f82f7229e0fc4192407780222e940318bad0afa0c6c025819f0a5e38ea031c26f009601d40b183af073e398c0e481c700c6)) (q (ReplayFast.packedGroup 6 0x15dc7cc9151035241fc07e8e0c80fb0084351805909ea01ac086941680d73bac03e848880b3014c0108027006e035c04683f108ae400c05f821d05de42ac9e2815d0481014e01380211d01010e118819a804f035c01b80210d42009c2a2856f011a010ca428d591f323e042a3942c80870084350802707e2035c01b85450ade02340aa8e0d015613d2013c0370042035c029808d09ea035c01b8053011a009c0d486a302c602ac03586f10eee0164021807f1912135c4a58a0480ff1a8c378877702c617dc009406b80a6428c01080ab004e06a401b86a301ae01ac3e687770e62016422a83950b720ddc03f839b07e23b64706867280ff1b0c1f88e0d150a2e5c7cc813280d70bbc2c34053804e06a401b80210d4615bc30f84dd00b2474c64491ed0ca636bc37887211cfe014c1f8839b0281014e95a83f11c1a0d348264027804200dc35180d7004e014c2b7861f09ba32248f686fd06ce108c10f83f100d5014e06b8037011a008427a83f10042009c1ae803701ae0c8c046838d022a0364a6c8d58804f008401b86a301ae0e8417783f707e23a8c01380530ede194c02c856f08da13d414080ab052a33c415f800b002a116406f8e0c80b3187c830405380420bbc3518f7d09ea009e01083f105de00dc06b8163011a0ca422b9003200a00ec26280e3004e14dc70680530ae60162035ce0d00b3494c73f4021804215bc21180a1004215bc30f80d700d6020c74d805905ae474c2e78543013e151405a83f707e21a8c3e6807f118a070c49591e7050a52ac7a6811f0a2a28ac51889e90bc2289a04fc56f0c3e035c26a8cbf007e087c04f81e52872122474d88ef0f99020e050806b01ae00842b781630106261401f800112420fdc1f8822c810700842b7806b024e06b202cc05901ae0bd2035c0210ade106c1f880d7004215bca10805905ea1a840358329098a06042838efb00fe15bc19481630076060428394210c3e049c0c182130956020a035c0d7004215bca1080b501a201ac25e8c931a51034601080591da50286010806f883615ba02ec6b90fb5016e25e84c91ced016606b80210ade0bbc47384ff0815008602c82ef01ae0284046806f0042016c26d86610ac2016c330805901a2035c050808d00de008426d941701aa1e347be8295096a0fdc02e40d5872a3b9c07c8efa81a3008402d84a300de135c26d805907e20bbc83381ee814300dc02c406f8042016c02c80d7110200dc24f868309ae136c33180d7011a1a8c05083f107ee0bbc03d93a322c202ec9a983a122d201ba050c0d7011a19940b186630d0633b424f84d707e20fdc177838d072a419c69b806f1a860d742808259061501be9d19161136e02ec87386d31e55016e02c80d1006e028452b80d500b60e54660405b81ae035405083f100b21a8c01b86a100420ddc03786730736016a037c0d1014213fc1f88a5701ae03549c7802100b2198c4b9890f006e521427384b70226146c50f806f13cd044e5cb8b6717020f3c14187991a71035605083f100b21a8c010866312e6295c06880370d42035402d81a91ead016e1d0943902024e4402d816302be11cc0d187da81ab50e4080939109fe10641ca87db0886454423782430345028606b8021096e016435186a101a200dc06a89d3022602ac097894b11020fc41fb82ef071a0e6c0548cf10b0e0a5414b93790016180c22c80a11df504be4a58881047e0f641f8812e8227035c02c80d513a6034435086a30226449c09d823f1a6e1b2c6ff413b81ae044c010805901aa274c44080d1006e1a8435186650cc60fc49c783dd02c654348a885210ba605c489489a71d461162089c39b01ae03544e9888101a20d9411f40d581ae22040688b5501aa08fc1ec8461282e157206ac0d701aa19141cd912681ab035c010888101a20fc406a80ab1a6611dca8640d180b2035c01b808c80b3035c51d908301ae008426980d08043192c06b8c9700b200dc0868113011a11b4046923d0041044e06b8c970c96016401b810d05de419c04683f1271e0fdc34181130e82140422a916704a222f42e781ce8227058c8e991c5286219543258c9705de419c1fb83f10d4613dc09d838d0286459c0898fa51a360ccc89e81a08287058c8e991c528624e3c908834d284e05c47ab8a0f117904ee4878c970c961a0c0648f2b022609d40cc4113a2ce275c1df410da38a1a0c1858d430a01016675f861f1f2a468432580d7192e324ca1c825107e20adc02c40c383d207ca02cc0d70c3e46846498059192e192c8f6866d006e1e3452b87771eae1494a8640599926035c8d084dd00b222040128a572305016664980d70c3e468402c8a3b246e295c7ab405989ba324c06b91a10cc6030c02c8973027601641fb82ef01560b0485582c300d6422400a8a55074a1184694810d089615b425040c38cc600dc26e8c9301ae468408980c3027702ac9d140c3940642240614113896e3d5c5148e1312960bbc09d8a03025e36244ee40f786fa32da06bc0790059035623684e100b23832068c56f02c628ec13b82f509fe041c898908f07ee0fc426b865509b627140bf80d508da03445018e13286a4e8a06ac1f7157a09b41da8957145903468a18e130bba3bea047c3db09d5020e2ea82c680b328a423c83d4806f01d4137839f07260e641f882ef00fe00dc0df81b702ca) (q (ReplayFast.packedGroup 6 0x152461480990cc61954a198daf009a016c118812300060c740d3405b809a1a8c00582ef07e603ac018c05b0d7d00be179800b03f209e42a2853f012a53dc25b84d309c200bc031803106423a5c7458e7b0d5a04c42c98097013614a442c8845093213a473782a51a6a11fc19a409b9cf612dc2738499108e1e548ee406380c6002c6a181172739018e0058f3b03f2151418d853f05e609e404a84d3046e107c33194f702c6187c031816508361cbc1ff406385e2018a04ac00b03f21514a7b8f3b009a17f4264802e808b1a8c350831b1a6d00fe0058c28806300c4715403394a61f5a018ce23013e00fc0198ce10126002c70c8031012a02a470e846b0136135c2718e211ada08e44158791054237b44a58e1f054a13a44078d1f008a1b1a055cc5d09f502a60058e191c5a1c3404a861f09ba134c29f87a51c5238847128e270e56164c23a8c4c813f00c404f40a780161caa01fc095007e106c70e409f9c5a002c04f403f806238b40058e19007e00c4716800b1c3200cc1508ded081e1c34711807900161cac2458a610d4a021a04fce19007f36dc1a5872b0ae900c604a8e23006235b4271809a806300c46db8547007e00c46db80b30faa025201fc61d006604fa018c61d006604fc7118031014e347c04f8e1d047220bc434882b106a11ac02b803f0066002c70c8e21249a38048db84e719c211442ab8e270e2606942c7409f813e0252053c00b054a3862018c0311c46025471380a709ba177471440a78016386471381a50e26388c70f845f007e38741fe85590bba389429c8e28812b00cc335403f886600ce711809b00660bcc0b1800b014e387430f804d012a35b426a81a90a8600fc8eb8537061a06f452c40a780660bcc0058e190c3211ac05384b9098e38846b686551f4a13642d0869d1b6e389470d812b063a272471340a788d6103c019800b1c321a8c00b8e270e260a846f680550f9630d4050cd43090100ce0198e23013f137404dc09b1c5100ce04f8d6d1c461a8c35086630cca12dc0b186930016386470e803308d60a941508d1f1bda01547d58e2719be1c4c0e686230bde1f6c80086b1205a38b434682072089027e005806109c2198c3328163001638641508ded0dc2002c8f88e671d6d026e2ee8e26812b324c71084bd1c45024647b80ce810b00ec0484083a2ca1bda037d04710ba5192035c09b01e9018e001841b1405008e0118e590016247c37b868d00c615240b5824480c7247c02086f700aa02243468165037601ac128830b05ca33c4301863300de432491d853f0a921514395841b230e018a035c91f00821bdc02a80890d1a05940b185db125a15242a2872b0836018e76e92091d01008e0358e59002e002c37b80830c4200ec02a808503da022420182e505be0b4c011854300c602540b08e65192614f4058890d19b1025631080752842085c36f408380761bdc02a80850112100c03a82e505be0b4c0118bf50e563b7408a834f192601fc058942109be085a03fc3f31a4d01f61f886f680d7005c0358e5880df1bdc0258055010901ae00586f70076464402a819c80cb051c939405d86aa12b4558941d057a166a02cc07505e6314456c85eb187d014e1a7834b07c24692021c163020e18e419d40378e563b7413c81148003000498340359c761ca432e401583b6398c2ec400d802a0034042402780d20e141bf8bd6804b27bc1c58a6080431e042e28110802f002c0304013820a1944145400b8042004c013800b0ade0fc4055866b024e137427081608017035c00983f107ee0fe401380ab0042002c04686e1090a015412e826d07263834053837d19c5002e013801301ae0bd417382e507e20fdc1fc80ab0042002c00b8e0d006e0e7c1c98399248e052c064821a802f009c00980d705ea0b94271886f238e22bc639400b8016009c00980d705ea0b941f883f700420094059846d0086005c1c6836306ba0e5436884bb0646025200bc0210026009c06b83f1001600941a082f505ce0b941fb83f90cd633844e284b7115e0a6c12b86d1097603cc22c80bb002e0c8c7248e591d02388c01a8dc08087009c00980d705ea0b9c17283f107ee0fe40558021073e0e4c1cc80e71fae032419190c117d228941bd8be4806f009c00980d705ea0b9c17283f107ee0fe40108377290a35742da839b072a03dc0648052804b009c00980d705ea0b9c17283f107ee02ac01083771c1a3924021813501ce52146ae80370b6a00941cd839501ee0aac029c21b0ce500de68682011ab5002e0b180270156004c1fb91a111ce00841f88e0d0c3e0fe464d866b09ba31fc0058e7f0a4a039c90240278026009c037866a804f004c06b8027006e0fc4010808d04da09740df8ed921823a0a01bc0130cd6004c013806f04da1ba2013c02109e9004e01080d7006e016400984f5011a106c22b401380b21a84351806b00ca004c2b78c930912227c31a805c8027008400980ab004e0fc47064027804239fc02c86650cc6014c01386a1006e1a8c0b181a909b645444a58cd30cea0ef41f8858d01761d22035c021006e035c035856f011a34aa035c163014a34aa009c0590cc6014c0138037004201bc35181631cfe3e647c091e1002606a4a16852b0c6a50442a08caf22c1016601086a1006e1a8c02c84f5015601ac03e8e7f05de161c1fb87cd0152) (ReplayFast.packedGroup 6 0x58c00584c10aa2153430e810f2862173c8f68e9b294225bc1a2401d80320bcc0058517170d0066179800b00c2045c00c801d004e26648d393de803b1a8c005806100ae0bcc0178b8727be00e47319439198a47d43b7801d1fc500be00580190e56018408b82f3001e474c17783f3005e1f340198ee5200a08940209283007e0c5432e803503f23ac2020c06105e60752019c02f07e6003c8e28d430016018402b81630066114425694388067061c7f181c70a7605944f084ca805f0fcc005806105de003c8e291d30032045c02b82f3005e00cc22888ef250600fc5f781c6807f3b9480280d28067003c179802f07ce03943b791d31a86002c00c872b0d461a84030811702c610e4a1c830911d2254c040820322921aaa017c76f07e6002c030800f238a474c6a180190e561a8c350811700ae0bcc017843928720c2412a810106da3e2c01480810b3a067a014c02904062e12017c76f00c2045c02b845111de15ac0be81630102071c88381651df1009e00781fe80331a8c350800b00c2015c0b18019050218d48b287cb194a074427f8cda80331a8c350800b00c2045c02b82f302c61a4c0178701035247cc6148fe711f217b4a6594a70c92198c32a845309ce13fc00c83f30a1e00cc35586bf03ba080c8ae8b9b11fa009c03480b7105638fc5e3883519560e9c1438e9c8067002c485402f8d461a84357861d0016018408b805705e639940178b872006003c0ff8f8b1d3600cc12a836d061210e4177810880670bcca1c86f70d56080c527402f8d421a8c69b83430c3a3994357800b00c2045c02b81631a2e398c201802f0c62129c37f81d10fb616dc2a682890ba900be00583431cc61a8c35086af0c3a01843e687771d36003c1f983e1019a1d2483791f48053364c8a48e3a803b002c2b582f3170e09bc066400f883612046a186630cca0bcc0b1800f007e1a8c3508d370836002c00e84f10fb633246f18ee5123a47fa00ec41b0902198c33282f302c6003c01f86a30d4234dc00e9129087e05e466985ff0d763f8c7728a74803b106c005866302c6003c01f86a30d4234dc22984b7003a07e408a86ab246606546e1883d03ba04940fd401d85e6058c33286630016371c007841b0902018401f86a30d4234dc01b805708a612dc01c8ee5037605940da8db1003a188c21d81590422265c18682f30d26281c46b81dd0d7e031c0e680c1101637f200ec00b0836018424082f31dca06d40b281bb0072015c331866502c6003c01f86a30d424c6495c8043026e419c13983e90a2d003e20d84810d461a84331866505e6058c005806100ae003c30184f10d721abc1a580391dca06ec8a081b502ae00a498c400f85e61994331841b0d421a8c017800b00c2058c2408c290066015c3ed862d001e2fbc00e83b9008242344b740418cca002c33182f302c6106c240802f00c230a435086a300ae00cc3ed8cc90c5a003c00e8e6507722fbc21d8fc90a9a138c28b80411c763bec30d4041801627644ba86f6803b0bcc20d800b17de0d141f0800b083600bc24086630d461f6c31687490d5600bc2e6800b0dee1774265400f97de058c1a5834f07621c24007801d200a03ec03f403382c6002c6618527071e0dbc93782491dca0fec7328de2805f106c050401380ee07f2001c8e70c3e4c146598ce114764f843358427138a058c93b818b09ba004c0618277246e46840018e130a92399400240139966468447381630c3e19ac98284dd0816004c44540038c3e239c4e2866b09ba000c0178427081605142a7402f82c6010409c92770815000e335841b006600bc001861f00163e542698045145a08fc147814900c10116017803302d6002c5c34033805e187c207800b05e601e47ca802309a6294c3eb835100c100be005802b0696000c01782f30066324c00b847f272200dc20d827d009900ce017803309a60bcc005802b0696000c01b823f2872398c5c34033801600ac1a58003009a09d401b402f91ce002c015834b0006187c2078093138a32cc0178bd90b5a008a017ccb3001600ac1a5802e80570014659801b8d461a8400281630006002c20d80610a8614f400d890b18523f9c2f69433059a16ec265401b800a187c20d800b00c2045c29e803b0d421a8c3578c9323da47143368fdd0eee0d14177800b00c201e40b1889707ce03948768c010dfd001664980050d461a8435782f302c6150c8d0800b0036198c3ed8c29034614f403083350dd63b2431b876f0b5e14cc4b386ab22be132a00dc00b0985001629e801b0a8600cc923800b0312187c0b188e7138a19ac2138065096e338491b91a100060fd41f98c9b008a001487686ff129e3004375802a808b100c5c3403380361b6c017c40f000628b4011401b8a86000c005853d00360624473837d0b5e01d4005806104e2497404293d50355006e2a182af2342187c473801b075627140b08bd90b59006e473861f00160df49238093138a2f6403083f5296216b4166807c8007187c00580030036239c0178099012627145ec80f500c100be0b1800b003607e418d8003196614f4473861f248e27140288a3b0131006e2a4840f003601e4011841b0129006e0058f3b063614fc02080030c3e103c8d08f950046134c00b83510066305c27f8163003601741dd400382c60c6c00586a3005e01140d4853d0a86)))) (q (q (ReplayFast.packedGroup 6 0x17e0188b6080bb00c45c340078062001a02dc16312a5016601889ee80af00c452d4051806227fa027c031200901360188998808f058c180404580623c52021c163286101060b1940e807f058c48d403b806228ea01ac03114c100be0b1866e805b00c417a40218062290a00cc29b0dfa2382008c02f011900262e9909302362372000c00b1726008400c8001250a2cf40048c5307ba00d4008802d019629045f48ad70d16023c6428da0806b2e4c0008b3d18a60f7412f80190566312a016c021005a032c56b402da4ca15fc0238c44804300040108a410d16314c00c8c4b00022cf41e4825f0f024a02010c02f01f100063358c5302c600845c9826b001200040b2882102ee307c0168be9134e0e64201402d838e0e7c1c98cf6804300bc2eb400195ae098c00c8c4b0b7a1cd41358009148200045f4817127f60f9c2779265183e02bc1e988752166206c361807080032b5c00c8c4b0b7a09ac004831b07b208d4628878b0042307c1f18cfd02ee182c873800080432b5c00c8c4b0b7a0f6411a8c511482002401083f1011a01b41c28d3e80430e8c18d826b0012439ca258eb5181500260188008802300b401787030021002600c8c4b18a61cd43c085b91482099401a8c33192e0084821859f187a123427f8bbf01da0022010c265047a002601080c5001100d600c8c4b0ba62cf45208c530f02170c5c940339f8e067a00cc03518a600cc0218019007e30f47ad83f100762cf2019cc530f02010401a803304ca30cc09485c500be21dc59e888500760f8c8118c1e807f314c01a8033021600fc59e803b003235e408d8060803300d40198c530b9a010c01f8b3d00760f8c60f81e3134e2fa45c9826b187a12dc3c089b9137602cc05e80b726b2442400c8ad7221e431c0118ec100ce0bf447e40438b9a314c01a8033081a422c59e90b9183d010662983c9006a00cc01d8b3d007f028c004403b806a00cc2e787c9041a26c456b91b10ece314461d828d188900d60188a408067042c64a85cd03d100c60058061005f013c016802f009e00cc0188075279a0474179872b296a19ac0bf8ce1012100ce01782f3296a33840cb86f700aa52c414d403180ea048408c804f001a00bc01d843701b600c42a486db219a0012018c72b005f00c401780f505da13b401981dd08d611a47474033805e01d4027803301ea0bb4276926f006203a42048368806700bc07a804f00ea0ffc8a882ed09da4952017c02f00660bb40414033a26213b437b402f805e0bb48c886f6805f013c017803100ea112422a8eab00b2190476d862b0716480c17687330b4500c6207806b004500be1798009005e008c20782ed01c2047448f84f51f7e00b2017c2ed07e20bcc48f87e10ded00a60078002804f05c41a7834b07ca00f200ec26f075a08ea00dc00f0cd5006600c85d103c6006c8728c3b0a5609243b781eb1ef626f48a3401b8ba24d64788915100361b640078666803717449ac80a722a100662e8849f21f2074c272853f0515003e00c801d001e0704014801d001e006c00c82f302c6002c01780271926122477b80a520063e2c018402f803a0064240800b0a2e00a42a4800b00560ce41624029803a003c00d801905e6002c240872b030200fa013c01d0032120200ec01b05e6058c005801d185200cc3328035004e38ec0179127070228cc5c38061123a01540448039033d009e01986650016058c00e8c290d461a8400c80270a020954256857922a1009e179816300321a84351801d001630a401986650f1e00d400d912716ba1df4021802909b6135c0138ed5002e259c38a82e30b862954020805519be107484d402980160bcc5c3804300660bcc00d8b5d0016058c00e8c29224e1df400c86a10d4619943c780351daa005c38a804503be099c014404585c6170c52a85cd09ca266488f40438016018401984dd2342002c1798163003a30a400d86a30cca006435080350dd601060b1878f170e259c76a86bf05c6030438a40358036006401a845d08ea39b201ac01908aa002c1798d490dd61aaa019c01b0c9600be00c86a10a02058c00584ad004f002c299401d803600640b186630116192a00dc6a3003a006c00c86830a020954125913102c6022c9c880270cca127c03d800b19da0dc435e8e5519d60fea013c01b00321a0c00e8501020a44c4630401d80161bda00dc00b002e006c3c491f31fce1bcc16686f68037007430e801905e6002c013800f090247b408785490a86006c73281610ab65082013c01d002e002c35186a1004e34da014c821038d009e17982ef170e02b419c804b0ded0076013800b1dba1cac00e802918a9007600c801d090100a6179800b0e56009c76e8a43187e03bc5ca801705de2e1c59380ad12d61bdc59f820b0095009e00c8455003b103c0114019805e009c00e800f0016471400c845100ae018200cc00b00c20074007802704c21a8400c8163001600cc2fc861d18520bcc0728087069e1554a518517005100ce00e800f0d460064005866d0caa50e412583fa804f007421c80270032003c01982f30882002c47c8035021e091401fc30d049900d60b982228067002c28b40278016006428b801d001e009c1798017098200bc2ea81a10a9a18742b580b8805f002c00c91c8804f007421f800b11f2003c00c82f3145e14ac28b806123a6) (ReplayFast.packedGroup 5 0x340239114803b106c007800b02d6398c137802d00c2067c00a918120020204017861d003d004606e816c800b01f4004800500161cac008800f006e00740028011001600dc00d8801211e13fc26b8029001e359a00ec30d00690016008800f000a41ec92683f5248e363c670865529621bc4004801d00fa3ea498c400580160014008801d001e006c30e800b248e33844e2878b29220fec1258067263100762a4802a8023004400e80130629007609c813d001600540278060802b002c13781c68023002400789c5002252c47ee4011801e00440058061002a49bc00d8cf9000e0fcc9338049010a378a00ac01100160184027800f0d4a52c482f800707ea083a009c00f13890046007800b1f3a061413781c7010204e401688d901e201cc4e283168013002c002c06100030044031801b001600040b2840300110006000800f138a018c00583e907e6004c9238021002a001401d8036800b018c00083f3001e27140058021002a007400283e90026491c00d908b00e200da010c0630002003c4e283e907e6002c0cf8039004201b47c285db00aa0192010c01d000a018c000800f138a0fa4009924707e6002c01d80371dba499c189843100d601e200ec00500c6000400789c507d2004c92383f507e6002c03d811529ee00741749267076200540e380f1061e00e402d803b1d0100160318001001e33844e283e90026491c00d84e309ae001402f401387e6003c005872b2962493483d80152902094416d802c8003003c0008031002605ac000800f0062004c025802100521542025c02102d6067c03f4031832a0042010c00f000200ec67089c50086001627f802c8003003c031800b00023b74926833920f60d0c37b801100960b9420182db07e6270a000c00f19c2271400580310c3a010c982800101561bda000c06300620d0c19c80051cb24ee40078ce1068241ec32483c9003612dc005822b000210544158835121631540108c3f17ee16f4302849d201900c6005804d0016006c02e807f00610176005819f00b900c601884dd0aa101fe005805280fb003c01640638016032c02e405f801e006c26e800b0e5600ec1158d791dba017a026c91f0dee013402a806280f73b7c4df8f330e1e3cba013c5d3004d017e02f8b9480f323340f3406f80461bdc2078eb680632fd46e08e811d0a39f47418617208e04ac451806f0f7616442c989831ce246ac6bc400982c600c40044029806200a2001c031000501de0188bee802700c4009407582c62652012c031004901ce0b1815080e300c40f9406d82c612b2035c163083901a60b1815a80cf058c039406582c627c2031c03102cd)) (q (ReplayFast.packedGroup 3 0x4b2000c005001a006c007800b00020f940f092c5013a187c30e80268003003c016801b0ba60014000821700360074007800b00064c140b8826b07ce5394118918500c1000e30e800b0e56001400783e7000d000600d801d002e0b941738001001e3384002800d0016000c008801f0a0211146fc8018803f0004007800b0076247a001c00f081e000c011401d801e48dc30f81ae802f001400580170ed64fc200bc00d001649bc002801b05d60944125810301fe00fc034832b09c2037401f80ff02060954020803d00e9004e21c8226801b001400b801b0012003420d8076801b0024007801b0026338400e802d0836) (q (ReplayFast.packedGroup 2 0x14402b8045006a01641ee92c080233dfc937853923e21392003c16b030e0052001c0090036106c2458007001a498c00580051216003c4e28077000615542a880250066014a003c01b0012106c006926300160014485800f138a38ec0308003293200d2001c00b00de01dc37b92c50dfa0d3c3528e5507ea) (ReplayFast.packedGroup 1 0x6800f0012004c00680050012001c00d841b001e33844e280010016242c00186c30086122c00890010dee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33562 : (runProg 6 (evenMask 217) (s33562,get4 s33562 0) p33562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h48 h82 h84 h86 h88 h96 h104 h106 h108 h116 h118 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33562 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z691,Z4762,Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5584,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z7189 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z182,Z3764,Z182,Z182⟩,⟨Z917,(R Z4939 u86 86),Z917,Z917⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5862 u126 126),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2837 127),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4060 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1259,(R Z5073 u86 86),Z1259,Z1259⟩,⟨(R Z2028 u104 104),(R (R Z6714 u18 18) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3071,(R (R Z7713 u104 104) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z539 79),Z4392,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u20 Z1403 20),(R Z5342 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2250,(R (R (R Z6914 u18 18) u82 82) u116 116),Z2250,Z2250⟩,(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z714,Z4811,Z714,Z714⟩,⟨(R u106 Z1752 106),(R Z5671 u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2575 113),(R (R Z7219 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z979 20),Z4964,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1900,(R (R Z6104 u18 18) u82 82),Z1900,Z1900⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7338 u108 108),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4118 u126 126),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1292,Z5106,Z1292,Z1292⟩,⟨Z2053,(R (R Z6752 u18 18) u82 82),Z2053,Z2053⟩,⟨Z3101,(R (R Z7800 u104 104) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z579,(R Z4468 u126 126),Z579,Z579⟩,⟨(R Z1444 u84 84),(R Z5394 u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2326,Z6988,Z2326,Z2326⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z736 15),Z4865,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1800,(R Z5767 u126 126),Z1800,Z1800⟩,⟨(R u20 Z2665 20),(R (R Z7237 u18 18) u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z261,Z3876,Z261,Z261⟩,⟨(R Z1071 u86 86),Z4989,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1931,(R (R Z6212 u18 18) u82 82),Z1931,Z1931⟩,⟨Z2961,(R (R Z7613 u104 104) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),Z4184,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1330,(R Z5156 u126 126),Z1330,Z1330⟩,⟨(R u106 Z2172 106),(R Z6826 u116 116),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3163 127)⟩,⟨⟨Z608,Z4584,Z608,Z608⟩,⟨(R Z1495 u95 95),Z5471,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2356,(R (R (R Z7046 u18 18) u82 82) u104 104),Z2356,Z2356⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u15 Z763 15),Z4901,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1825,Z5802,Z1825,Z1825⟩,⟨(R u113 Z2745 113),(R (R Z7256 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z295,Z3994,Z295,Z295⟩,⟨(R u88 Z1158 88),Z5024,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u118 Z1969 118),Z6580,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3018,(R (R Z7679 u108 108) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z496,Z4318,Z496,Z496⟩,⟨Z1371,(R Z5191 u126 126),Z1371,Z1371⟩,⟨Z2204,(R Z6878 u116 116),Z2204,Z2204⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z647 79),(R Z4728 u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1527 96),Z5530,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u48 (R Z2475 u47 47) 48),(R (R Z7153 u104 104) u108 108),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z696,(R Z4767 u126 126),Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5609,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z7193 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3793,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z925 20),(R Z4944 u86 86),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z5886 u18 18) u82 82),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),(R (R (R Z7280 u18 18) u82 82) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z4074,Z349,Z349⟩,⟨Z1265,(R Z5078 u86 86),Z1265,Z1265⟩,⟨Z2036,Z6721,Z2036,Z2036⟩,⟨Z3083,(R Z7723 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z550 79),Z4414,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1410,(R Z5354 u86 86),Z1410,Z1410⟩,⟨(R u48 Z2260 48),Z6921,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z718,Z4820,Z718,Z718⟩,⟨Z1761,Z5700,Z1761,Z1761⟩,⟨(R u49 Z2608 49),(R (R Z7223 u18 18) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z4969,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z1913,(R Z6152 u108 108),Z1913,Z1913⟩,⟨(R u49 Z2921 49),(R (R Z7480 u108 108) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4132,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1300,Z5117,Z1300,Z1300⟩,⟨(R Z2108 u42 42),(R (R Z6756 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3120 u108 108),(R (R Z7826 u104 104) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z586,(R Z4510 u126 126),Z586,Z586⟩,⟨Z1470,(R Z5409 u86 86),Z1470,Z1470⟩,⟨Z2338,(R (R Z7017 u104 104) u108 108),Z2338,Z2338⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z743 79),Z4870,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,(R Z5778 u126 126),Z1812,Z1812⟩,⟨Z2700,(R (R (R Z7241 u18 18) u82 82) u104 104),Z2700,Z2700⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z1084,Z4999,Z1084,Z1084⟩,⟨Z1939,(R (R Z6232 u18 18) u82 82),Z1939,Z1939⟩,⟨Z2976,(R Z7640 u116 116),Z2976,Z2976⟩⟩,⟨⟨Z459,(R Z4262 u86 86),Z459,Z459⟩,⟨Z1337,Z5162,Z1337,Z1337⟩,⟨(R u106 Z2182 106),(R Z6836 u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3175 u126 126)⟩,⟨⟨(R Z615 u108 108),Z4628,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1500,Z5479,Z1500,Z1500⟩,⟨(R u48 Z2364 48),(R (R (R Z7050 u18 18) u82 82) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3439⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3729,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u79 Z786 79),Z4907,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1829,(R Z5810 u126 126),Z1829,Z1829⟩,⟨(R u118 (R Z2802 u86 86) 118),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R Z299 u86 86),Z4002,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u88 Z1165 88),Z5030,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1978,(R Z6612 u108 108),Z1978,Z1978⟩,⟨(R u63 Z3037 63),Z7688,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4334,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1381,(R Z5324 u86 86),Z1381,Z1381⟩,⟨(R Z2214 u47 47),(R (R Z6901 u18 18) u82 82),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z658 79),Z4737,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5548,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z7171 u116 116),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z704,(R Z4789 u86 86),Z704,Z704⟩,⟨(R Z1733 u42 42),Z5623,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2538 113),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨Z960,(R (R Z4951 u86 86) u126 126),Z960,Z960⟩,⟨Z1879,(R (R Z5964 u18 18) u82 82),Z1879,Z1879⟩,⟨Z2855,(R (R (R Z7286 u18 18) u82 82) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z377 u24 24),Z4088,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1282,(R Z5083 u86 86),Z1282,Z1282⟩,⟨(R u48 Z2041 48),(R Z6728 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3088,(R Z7734 u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z557 79),(R Z4420 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1424,(R Z5376 u86 86),Z1424,Z1424⟩,⟨Z2295,Z6972,Z2295,Z2295⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z722,(R Z4825 u126 126),Z722,Z722⟩,⟨Z1786,Z5755,Z1786,Z1786⟩,⟨(R u113 Z2634 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3863,Z244,Z244⟩,⟨Z1025,Z4977,Z1025,Z1025⟩,⟨Z1920,(R (R Z6176 u18 18) u82 82),Z1920,Z1920⟩,⟨(R u113 Z2943 113),Z7577,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1315,Z5129,Z1315,Z1315⟩,⟨(R u106 Z2115 106),(R (R Z6760 u18 18) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3124,(R Z7845 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z590,Z4565,Z590,Z590⟩,⟨Z1480,(R (R Z5417 u86 86) u126 126),Z1480,Z1480⟩,⟨Z2343,(R (R Z7028 u108 108) u116 116),Z2343,Z2343⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z748 79),(R Z4875 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5786,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R (R Z7245 u18 18) u82 82) u116 116),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z275,Z3886,Z275,Z275⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),Z5013,(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨Z1955,Z6492,Z1955,Z1955⟩,⟨(R Z2989 u42 42),Z7648,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4301 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1341,Z5169,Z1341,Z1341⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6849 u104 104),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3200⟩,⟨⟨(R u15 Z621 15),Z4684,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,(R Z5507 u126 126),Z1508,Z1508⟩,⟨Z2383,Z7096,Z2383,Z2383⟩,Z3454⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3741,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4912,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1833,Z5826,Z1833,Z1833⟩,⟨Z2806,(R (R (R Z7265 u18 18) u82 82) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z315 15),Z4032,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 Z1218 88),Z5042,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2001 u47 47),(R Z6652 u104 104),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3050 127),Z7696,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4350,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1390 u95 95),(R Z5330 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2236 u108 108),(R (R Z6906 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3254 127)⟩,⟨⟨Z671,Z4745,Z671,Z671⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5557,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2518 49),(R (R Z7177 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z709,(R Z4794 u86 86),Z709,Z709⟩,⟨(R Z1737 u42 42),Z5650,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2544 49),(R (R Z7215 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3831,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z966 u84 84),Z4956,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,(R Z6012 u108 108),Z1893,Z1893⟩,⟨(R (R Z2882 u24 24) u54 54),Z7322,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z385 88),Z4104,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1287,Z5093,Z1287,Z1287⟩,⟨(R u48 Z2047 48),(R Z6745 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3094,(R (R Z7777 u104 104) u108 108),Z3094,Z3094⟩⟩,⟨⟨Z569,Z4450,Z569,Z569⟩,⟨(R u96 Z1432 96),(R Z5382 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2303,(R Z6979 u116 116),Z2303,Z2303⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z728 15),Z4859,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1796,Z5762,Z1796,Z1796⟩,⟨(R u20 Z2654 20),(R (R Z7232 u18 18) u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z251,Z3871,Z251,Z251⟩,⟨Z1063,Z4982,Z1063,Z1063⟩,⟨Z1925,(R (R Z6196 u18 18) u82 82),Z1925,Z1925⟩,⟨(R u113 Z2953 113),Z7588,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,Z5151,Z1321,Z1321⟩,⟨(R u106 Z2168 106),Z6771,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3136 63)⟩,⟨⟨Z599,Z4577,Z599,Z599⟩,⟨Z1491,Z5441,Z1491,Z1491⟩,⟨Z2348,(R (R Z7041 u18 18) u82 82),Z2348,Z2348⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4881,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1821,Z5791,Z1821,Z1821⟩,⟨(R u113 Z2738 113),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z286,Z3978,Z286,Z286⟩,⟨(R Z1151 u24 24),Z5019,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1959,Z6548,Z1959,Z1959⟩,⟨(R u106 Z3005 106),(R Z7669 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4308 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1366,Z5184,Z1366,Z1366⟩,⟨Z2191,(R (R Z6864 u104 104) u108 108),Z2191,Z2191⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z634 15),Z4700,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1518,Z5515,Z1518,Z1518⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7119,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3460⟩⟩,⟨⟨⟨Z174,Z3760,Z174,Z174⟩,⟨(R u49 (R u1 Z831 1) 49),Z4919,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1837,(R Z5837 u126 126),Z1837,Z1837⟩,⟨(R u63 Z2821 63),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4048 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1236,(R Z5050 u126 126),Z1236,Z1236⟩,⟨Z2022,Z6672,Z2022,Z2022⟩,⟨(R u127 Z3061 127),Z7704,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4366 u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1396 20),(R Z5335 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2241,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2241,Z2241⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z685,Z4754,Z685,Z685⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5574,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2526 113),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3538,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z692,Z4763,Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5586 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z185,Z3765,Z185,Z185⟩,⟨(R u20 Z922 20),(R Z4940 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5867 u126 126),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z2840 127),(R (R (R (R Z7275 u18 18) u82 82) u104 104) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4062,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1260,(R Z5074 u86 86),Z1260,Z1260⟩,⟨Z2029,Z6715,Z2029,Z2029⟩,⟨Z3075,(R Z7714 u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z543 79),Z4400,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1404,(R Z5349 u86 86),Z1404,Z1404⟩,⟨Z2251,(R (R Z6916 u18 18) u82 82),Z2251,Z2251⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z715,Z4814,Z715,Z715⟩,⟨(R u106 Z1753 106),Z5678,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2594,(R (R (R Z7220 u18 18) u82 82) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z980 20),(R Z4965 u126 126),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1901,Z6132,Z1901,Z1901⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7340 u116 116),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4126 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1294,Z5107,Z1294,Z1294⟩,⟨Z2083,(R (R Z6753 u18 18) u82 82),Z2083,Z2083⟩,⟨Z3110,(R (R Z7818 u104 104) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z580,Z4492,Z580,Z580⟩,⟨Z1447,(R Z5395 u86 86),Z1447,Z1447⟩,⟨Z2327,(R Z6998 u116 116),Z2327,Z2327⟩,Z3370⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3663,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z738 15),Z4866,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1808,Z5774,Z1808,Z1808⟩,⟨(R u20 Z2666 20),(R (R Z7238 u18 18) u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z262,Z3877,Z262,Z262⟩,⟨(R Z1072 u86 86),(R Z4990 u126 126),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1933,(R (R (R Z6216 u18 18) u82 82) u108 108),Z1933,Z1933⟩,⟨Z2965,Z7622,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R Z4186 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1333,Z5157,Z1333,Z1333⟩,⟨(R u106 Z2179 106),Z6829,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 Z3164 127)⟩,⟨⟨Z612,(R Z4588 u126 126),Z612,Z612⟩,⟨(R Z1496 u95 95),(R Z5472 u126 126),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2358,(R (R Z7047 u18 18) u82 82),Z2358,Z2358⟩,Z3434⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4902 u126 126),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1826,Z5805,Z1826,Z1826⟩,⟨(R u118 Z2782 118),(R (R Z7257 u18 18) u82 82),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R Z296 u86 86),Z3996,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u88 Z1159 88),Z5026,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u118 Z1970 118),(R Z6584 u108 108),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u63 Z3024 63),(R Z7682 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z497,Z4322,Z497,Z497⟩,⟨Z1375,(R Z5192 u126 126),Z1375,Z1375⟩,⟨(R Z2210 u47 47),(R (R Z6884 u18 18) u82 82),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u63 Z3245 63)⟩,⟨⟨(R u79 Z648 79),(R Z4732 u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1529 96),Z5542,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z7154 u104 104),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z697,(R Z4785 u86 86),Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5614,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z7194 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3794,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z926 20),(R Z4946 u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5930,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2849 127),(R (R Z7282 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z4081,Z353,Z353⟩,⟨Z1267,(R Z5079 u86 86),Z1267,Z1267⟩,⟨(R u48 Z2038 48),Z6722,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3085,(R (R Z7724 u108 108) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),Z4415,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u20 Z1414 20),(R Z5360 u86 86),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u48 Z2261 48),(R Z6929 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z719,Z4821,Z719,Z719⟩,⟨Z1765,Z5705,Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4970,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1917,Z6156,Z1917,Z1917⟩,⟨(R u49 Z2926 49),Z7567,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4134,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1301,Z5118,Z1301,Z1301⟩,⟨(R u106 Z2110 106),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7827 u104 104) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z587,(R Z4512 u126 126),Z587,Z587⟩,⟨Z1471,(R (R Z5411 u86 86) u126 126),Z1471,Z1471⟩,⟨Z2339,(R Z7018 u104 104),Z2339,Z2339⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u79 Z744 79),Z4871,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,Z5780,Z1813,Z1813⟩,⟨(R u49 Z2712 49),(R (R Z7242 u18 18) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z269,Z3881,Z269,Z269⟩,⟨(R (R (R Z1098 u18 18) u24 24) u54 54),Z5000,(R (R (R Z1098 u18 18) u24 24) u54 54),(R (R (R Z1098 u18 18) u24 24) u54 54)⟩,⟨Z1942,Z6412,Z1942,Z1942⟩,⟨Z2978,Z7642,Z2978,Z2978⟩⟩,⟨⟨Z460,(R Z4266 u86 86),Z460,Z460⟩,⟨(R Z1338 u82 82),Z5163,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6839,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3196⟩,⟨⟨(R Z616 u108 108),Z4640,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1505,Z5486,Z1505,Z1505⟩,⟨Z2368,(R (R Z7052 u18 18) u82 82),Z2368,Z2368⟩,Z3449⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3733,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4908,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1830,Z5814,Z1830,Z1830⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R Z7261 u18 18) u82 82),(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,⟨(R Z1181 u95 95),Z5033,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1980,(R Z6632 u104 104),Z1980,Z1980⟩,⟨Z3042,Z7691,Z3042,Z3042⟩⟩,⟨⟨(R u106 Z501 106),Z4338,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1382,(R Z5325 u86 86),Z1382,Z1382⟩,⟨Z2229,(R (R Z6902 u18 18) u82 82),Z2229,Z2229⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z659 79),Z4741,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5549,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z7173 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z705,(R Z4790 u86 86),Z705,Z705⟩,⟨(R Z1734 u42 42),Z5629,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2540 113),(R (R Z7198 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z961,Z4952,Z961,Z961⟩,⟨Z1881,Z5992,Z1881,Z1881⟩,⟨Z2859,(R (R (R Z7287 u18 18) u82 82) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R Z378 u24 24),Z4092,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1283,(R Z5085 u86 86),Z1283,Z1283⟩,⟨(R u48 Z2044 48),(R (R Z6731 u18 18) u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3091,(R Z7738 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z562,Z4422,Z562,Z562⟩,⟨(R u96 Z1426 96),(R Z5379 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2300,Z6974,Z2300,Z2300⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z723,Z4828,Z723,Z723⟩,⟨Z1787,Z5758,Z1787,Z1787⟩,⟨(R u113 Z2635 113),(R (R Z7229 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1027,(R Z4978 u126 126),Z1027,Z1027⟩,⟨Z1922,(R (R Z6184 u18 18) u82 82),Z1922,Z1922⟩,⟨(R u113 Z2946 113),(R Z7583 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z429,Z4142,Z429,Z429⟩,⟨Z1317,Z5136,Z1317,Z1317⟩,⟨(R u106 Z2116 106),(R (R (R Z6761 u18 18) u82 82) u116 116),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3125 63),(R Z7850 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z591,Z4566,Z591,Z591⟩,⟨Z1481,Z5421,Z1481,Z1481⟩,⟨Z2344,(R (R Z7037 u18 18) u82 82),Z2344,Z2344⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z750 79),Z4877,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,(R Z5787 u126 126),Z1818,Z1818⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7247 u18 18) u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z277,Z3915,Z277,Z277⟩,⟨Z1129,Z5015,Z1129,Z1129⟩,⟨(R u118 Z1956 118),Z6497,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2990 u42 42),(R Z7660 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4302 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1343,Z5170,Z1343,Z1343⟩,⟨(R u106 Z2187 106),(R Z6851 u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3201 u54 54)⟩,⟨⟨(R u15 Z622 15),Z4686,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,(R Z5508 u126 126),Z1509,Z1509⟩,⟨(R u106 Z2392 106),(R Z7102 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3455⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3756,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z811,Z4915,Z811,Z811⟩,⟨Z1834,Z5830,Z1834,Z1834⟩,⟨(R u63 Z2808 63),(R (R Z7266 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4040,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5045,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2002 u47 47),(R Z6656 u108 108),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3051 127),Z7697,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4358,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1392 u95 95),(R Z5331 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2237 u108 108),(R (R Z6907 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3255 127)⟩,⟨⟨Z676,Z4748,Z676,Z676⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5558 u126 126),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2520 49),(R (R Z7178 u18 18) u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z710,(R Z4796 u86 86),Z710,Z710⟩,⟨(R u106 Z1749 106),(R Z5652 u126 126),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2549 49),(R (R Z7216 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3832,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z967 u84 84),Z4957,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z6016,Z1894,Z1894⟩,⟨(R (R Z2883 u24 24) u54 54),Z7324,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z390,Z4112,Z390,Z390⟩,⟨Z1288,Z5100,Z1288,Z1288⟩,⟨(R u48 Z2048 48),(R (R Z6748 u18 18) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3095,(R (R Z7779 u104 104) u116 116),Z3095,Z3095⟩⟩,⟨⟨Z575,Z4460,Z575,Z575⟩,⟨(R u96 Z1433 96),(R Z5384 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2317 u47 47),Z6981,(R Z2317 u47 47),(R Z2317 u47 47)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z731 15),Z4860,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,Z5763,Z1797,Z1797⟩,⟨(R u20 Z2656 20),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z256,Z3873,Z256,Z256⟩,⟨Z1065,Z4983,Z1065,Z1065⟩,⟨Z1926,(R (R Z6200 u18 18) u82 82),Z1926,Z1926⟩,⟨(R u113 Z2955 113),(R Z7590 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1324,Z5152,Z1324,Z1324⟩,⟨(R u106 Z2169 106),Z6809,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 Z3140 63)⟩,⟨⟨Z602,Z4579,Z602,Z602⟩,⟨Z1492,Z5452,Z1492,Z1492⟩,⟨(R u48 Z2350 48),(R (R Z7042 u18 18) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z759 15),(R Z4882 u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1822,Z5793,Z1822,Z1822⟩,⟨(R u113 Z2739 113),(R (R Z7251 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z288,Z3980,Z288,Z288⟩,⟨(R Z1153 u24 24),(R Z5020 u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u118 Z1960 118),(R Z6552 u108 108),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u106 Z3007 106),(R (R Z7670 u104 104) u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z491,(R (R Z4310 u86 86) u126 126),Z491,Z491⟩,⟨Z1367,Z5185,Z1367,Z1367⟩,⟨Z2192,(R Z6865 u104 104),Z2192,Z2192⟩,(R u63 Z3237 63)⟩,⟨⟨Z643,Z4704,Z643,Z643⟩,⟨Z1519,Z5519,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7121 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3462⟩⟩,⟨⟨⟨Z176,Z3761,Z176,Z176⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4920 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1838,Z5855,Z1838,Z1838⟩,⟨(R u63 Z2824 63),(R (R Z7271 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4050,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1238,Z5054,Z1238,Z1238⟩,⟨(R Z2024 u104 104),(R Z6676 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),Z7706,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4370,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1397,(R Z5337 u86 86),Z1397,Z1397⟩,⟨(R u48 Z2247 48),(R (R Z6911 u18 18) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3264⟩,⟨⟨Z688,Z4758,Z688,Z688⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5575,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2527 113),(R (R Z7184 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3539,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z694,Z4765,Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5596,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z7191 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3771,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z923 20),(R Z4942 u86 86),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5868 u126 126),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z2841 127),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4064,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1262,(R Z5075 u86 86),Z1262,Z1262⟩,⟨(R u48 Z2032 48),Z6719,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3079,(R (R Z7715 u104 104) u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z544 79),Z4404,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u20 Z1408 20),(R Z5350 u86 86),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2252,Z6919,Z2252,Z2252⟩,(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z716,Z4816,Z716,Z716⟩,⟨(R u106 Z1755 106),Z5685,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2597 49),(R (R Z7221 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z990 20),Z4966,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1905,Z6136,Z1905,Z1905⟩,⟨Z2912,(R (R Z7378 u104 104) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z406,(R Z4127 u86 86),Z406,Z406⟩,⟨Z1295,Z5113,Z1295,Z1295⟩,⟨Z2099,(R (R Z6754 u18 18) u82 82),Z2099,Z2099⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7823 u104 104) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z581,Z4506,Z581,Z581⟩,⟨Z1452,(R Z5405 u86 86),Z1452,Z1452⟩,⟨Z2330,(R Z7006 u116 116),Z2330,Z2330⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4867 u126 126),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1809,Z5776,Z1809,Z1809⟩,⟨(R u20 Z2667 20),(R (R Z7239 u18 18) u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z263,Z3878,Z263,Z263⟩,⟨(R Z1074 u86 86),Z4992,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1935,(R (R Z6220 u18 18) u82 82),Z1935,Z1935⟩,⟨Z2966,(R Z7636 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),(R Z4254 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1335 u82 82),Z5159,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u106 Z2180 106),(R Z6832 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z613 u108 108),Z4600,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1497 u95 95),Z5473,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u48 Z2362 48),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3436⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4905 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1827,(R Z5806 u126 126),Z1827,Z1827⟩,⟨(R u118 Z2791 118),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R Z297 u86 86),Z3998,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u88 Z1161 88),Z5027,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1972 u104 104),Z6600,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z3025 63),Z7684,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4330,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1376,(R Z5313 u86 86),Z1376,Z1376⟩,⟨(R Z2211 u47 47),(R Z6894 u104 104),(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u79 Z656 79),Z4733,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1532,Z5543,Z1532,Z1532⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7163 u108 108),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z702,(R Z4786 u86 86),Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5615,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3823,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z937,(R Z4949 u86 86),Z937,Z937⟩,⟨Z1871,(R Z5934 u108 108),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z366,Z4084,Z366,Z366⟩,⟨Z1268,(R Z5080 u86 86),Z1268,Z1268⟩,⟨(R u48 Z2039 48),(R Z6724 u104 104),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3086,(R Z7726 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),Z4416,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1421 96),(R Z5373 u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2262,Z6931,Z2262,Z2262⟩,(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z720,Z4823,Z720,Z720⟩,⟨Z1770,(R Z5707 u126 126),Z1770,Z1770⟩,⟨(R u113 Z2632 113),(R (R Z7226 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z4973,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1918,Z6168,Z1918,Z1918⟩,⟨(R u49 Z2932 49),Z7568,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4136,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1304,Z5125,Z1304,Z1304⟩,⟨(R u106 Z2112 106),(R (R Z6758 u18 18) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7831 u104 104) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z588,Z4556,Z588,Z588⟩,⟨Z1478,(R Z5415 u86 86),Z1478,Z1478⟩,⟨Z2341,(R (R Z7019 u104 104) u116 116),Z2341,Z2341⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z746 79),Z4873,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1814,Z5781,Z1814,Z1814⟩,⟨(R u49 Z2717 49),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z270,Z3882,Z270,Z270⟩,⟨(R (R (R Z1099 u18 18) u24 24) u54 54),(R Z5001 u126 126),(R (R (R Z1099 u18 18) u24 24) u54 54),(R (R (R Z1099 u18 18) u24 24) u54 54)⟩,⟨Z1946,Z6428,Z1946,Z1946⟩,⟨Z2980,Z7644,Z2980,Z2980⟩⟩,⟨⟨Z470,(R Z4290 u86 86),Z470,Z470⟩,⟨(R Z1339 u82 82),(R Z5164 u126 126),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6841 u104 104),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R Z3198 u54 54)⟩,⟨⟨(R Z617 u108 108),Z4644,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1506,Z5497,Z1506,Z1506⟩,⟨(R u106 Z2379 106),Z7057,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3451⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3735,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u79 Z789 79),Z4909,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1831,(R Z5816 u126 126),Z1831,Z1831⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R (R Z7262 u18 18) u82 82) u116 116),(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),Z4020,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5034,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z1983,(R (R Z6636 u104 104) u108 108),Z1983,Z1983⟩,⟨(R u127 Z3045 127),(R Z7692 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z502,Z4346,Z502,Z502⟩,⟨(R Z1388 u95 95),(R Z5327 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2230,(R (R Z6904 u18 18) u82 82),Z2230,Z2230⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z660 79),Z4742,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5550 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),(R (R Z7175 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z706,(R Z4791 u86 86),Z706,Z706⟩,⟨Z1735,Z5630,Z1735,Z1735⟩,⟨Z2541,(R (R (R Z7199 u18 18) u82 82) u116 116),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z964 u84 84),Z4953,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨(R Z2880 u54 54),(R (R Z7289 u18 18) u82 82),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z379 u24 24),Z4098,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1285,(R Z5086 u86 86),Z1285,Z1285⟩,⟨(R u48 Z2045 48),Z6737,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3092,(R Z7745 u116 116),Z3092,Z3092⟩⟩,⟨⟨Z565,Z4432,Z565,Z565⟩,⟨(R u96 Z1427 96),(R Z5380 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2301,(R Z6975 u104 104),Z2301,Z2301⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z726 15),Z4836,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1788,Z5759,Z1788,Z1788⟩,⟨(R u113 Z2636 113),(R (R Z7230 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z249,Z3866,Z249,Z249⟩,⟨Z1048,Z4979,Z1048,Z1048⟩,⟨Z1923,(R (R Z6188 u18 18) u82 82),Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z7584,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1318,Z5148,Z1318,Z1318⟩,⟨Z2135,(R (R Z6763 u18 18) u82 82),Z2135,Z2135⟩,(R u63 Z3127 63)⟩,⟨⟨Z593,Z4568,Z593,Z593⟩,⟨Z1483,Z5422,Z1483,Z1483⟩,⟨Z2345,(R (R Z7038 u18 18) u82 82),Z2345,Z2345⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z751 79),Z4878,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1819,(R Z5788 u126 126),Z1819,Z1819⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z7248 u18 18) u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z282,Z3923,Z282,Z282⟩,⟨Z1141,Z5016,Z1141,Z1141⟩,⟨Z1957,Z6536,Z1957,Z1957⟩,⟨(R u106 Z2994 106),Z7663,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4303 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1363,Z5178,Z1363,Z1363⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6853 u116 116),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R Z3203 u54 54)⟩,⟨⟨(R u15 Z630 15),Z4688,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1510,Z5511,Z1510,Z1510⟩,⟨(R (R Z2398 u112 112) u126 126),Z7107,(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,Z3456⟩⟩,⟨⟨⟨Z163,Z3758,Z163,Z163⟩,⟨(R u49 (R u1 Z827 1) 49),Z4916,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1835,Z5835,Z1835,Z1835⟩,⟨(R u63 Z2814 63),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4044,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5046 u126 126),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2015,Z6660,Z2015,Z2015⟩,⟨(R u127 Z3056 127),(R Z7698 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z506,Z4362,Z506,Z506⟩,⟨(R Z1393 u95 95),(R Z5332 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2238 u108 108),(R (R Z6908 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3257 127)⟩,⟨⟨Z679,Z4749,Z679,Z679⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5563,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2524 49),(R (R Z7180 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z711,(R Z4797 u86 86),Z711,Z711⟩,⟨Z1750,Z5663,Z1750,Z1750⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z7217 u18 18) u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z218,Z3842,Z218,Z218⟩,⟨Z969,Z4960,Z969,Z969⟩,⟨Z1896,(R (R Z6036 u18 18) u82 82),Z1896,Z1896⟩,⟨(R Z2884 u24 24),Z7335,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 Z391 88),Z4113,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1289,Z5103,Z1289,Z1289⟩,⟨Z2049,(R (R Z6749 u18 18) u82 82),Z2049,Z2049⟩,⟨Z3096,(R (R Z7788 u108 108) u116 116),Z3096,Z3096⟩⟩,⟨⟨Z576,Z4464,Z576,Z576⟩,⟨Z1436,(R Z5387 u86 86),Z1436,Z1436⟩,⟨(R Z2318 u47 47),(R Z6985 u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z732 15),Z4862,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1798,Z5765,Z1798,Z1798⟩,⟨(R u20 Z2662 20),(R (R Z7234 u18 18) u82 82),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨Z259,Z3874,Z259,Z259⟩,⟨Z1069,Z4985,Z1069,Z1069⟩,⟨Z1928,(R (R Z6204 u18 18) u82 82),Z1928,Z1928⟩,⟨(R u113 Z2956 113),Z7596,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1326,Z5154,Z1326,Z1326⟩,⟨(R u106 Z2170 106),(R Z6824 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3149⟩,⟨⟨Z603,Z4580,Z603,Z603⟩,⟨Z1493,Z5464,Z1493,Z1493⟩,⟨(R u48 Z2351 48),(R (R Z7043 u18 18) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3704,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z760 15),Z4892,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1823,Z5794,Z1823,Z1823⟩,⟨(R u113 Z2743 113),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z291,(R Z3986 u86 86),Z291,Z291⟩,⟨(R Z1154 u24 24),Z5021,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u118 Z1967 118),Z6568,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u106 Z3011 106),(R Z7672 u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4314,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1369,(R Z5186 u126 126),Z1369,Z1369⟩,⟨Z2193,(R (R Z6866 u104 104) u116 116),Z2193,Z2193⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z645 79),(R Z4708 u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,Z5522,Z1520,Z1520⟩,⟨(R u48 Z2465 48),(R Z7123 u108 108),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3463⟩⟩,⟨⟨⟨Z178,Z3762,Z178,Z178⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4937 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1844,(R Z5856 u126 126),Z1844,Z1844⟩,⟨(R u63 Z2826 63),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4052,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1241,(R Z5055 u126 126),Z1241,Z1241⟩,⟨(R Z2025 u104 104),(R Z6688 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3063 127),Z7711,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4374,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1398,(R Z5338 u86 86),Z1398,Z1398⟩,⟨(R u48 Z2248 48),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u63 Z3265 63)⟩,⟨⟨Z689,Z4759,Z689,Z689⟩,⟨Z1659,Z5579,Z1659,Z1659⟩,⟨(R u113 Z2528 113),(R (R (R Z7185 u18 18) u82 82) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z695,Z4766,Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5608,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z7192 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z189,Z3773,Z189,Z189⟩,⟨(R u20 Z924 20),(R Z4943 u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5872 u126 126),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u127 Z2846 127),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4072,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1264,(R Z5076 u86 86),Z1264,Z1264⟩,⟨(R u48 Z2035 48),Z6720,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3080,(R Z7717 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z545 79),Z4413,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u20 Z1409 20),(R Z5353 u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u48 Z2259 48),Z6920,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z717,Z4818,Z717,Z717⟩,⟨(R u106 Z1756 106),Z5696,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2598 49),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3855,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z4967,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨Z1906,Z6140,Z1906,Z1906⟩,⟨(R u49 Z2920 49),(R (R Z7380 u104 104) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1298,(R Z5114 u126 126),Z1298,Z1298⟩,⟨(R Z2107 u42 42),(R (R Z6755 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3119 u116 116),(R (R (R Z7824 u104 104) u108 108) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z585,Z4508,Z585,Z585⟩,⟨Z1469,(R Z5406 u86 86),Z1469,Z1469⟩,⟨Z2331,(R Z7013 u116 116),Z2331,Z2331⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z742 79),Z4868,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1810,Z5777,Z1810,Z1810⟩,⟨Z2668,(R (R Z7240 u18 18) u82 82),Z2668,Z2668⟩⟩,⟨⟨Z264,Z3879,Z264,Z264⟩,⟨Z1075,Z4993,Z1075,Z1075⟩,⟨Z1937,(R (R (R Z6224 u18 18) u82 82) u116 116),Z1937,Z1937⟩,⟨Z2969,(R Z7638 u108 108),Z2969,Z2969⟩⟩,⟨⟨Z455,(R Z4258 u86 86),Z455,Z455⟩,⟨(R Z1336 u82 82),Z5160,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2181 106),Z6835,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z614 u108 108),Z4616,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1499 u95 95),Z5475,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 Z2363 48),(R (R Z7049 u18 18) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3437⟩⟩,⟨⟨⟨Z146,Z3726,Z146,Z146⟩,⟨(R u79 Z785 79),Z4906,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1828,Z5809,Z1828,Z1828⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R Z7259 u18 18) u82 82),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z298 u86 86),Z4000,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u88 Z1162 88),(R Z5028 u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1977,(R Z6604 u104 104),Z1977,Z1977⟩,⟨(R u63 Z3030 63),(R Z7686 u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z499,Z4332,Z499,Z499⟩,⟨Z1377,(R Z5317 u86 86),Z1377,Z1377⟩,⟨(R Z2212 u47 47),(R Z6896 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z657 79),(R Z4735 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1538 96),Z5545,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z7164 u108 108) u116 116),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z703,(R Z4787 u86 86),Z703,Z703⟩,⟨Z1712,(R Z5616 u126 126),Z1712,Z1712⟩,⟨(R u113 Z2537 113),(R (R Z7196 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3826,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z943,(R Z4950 u86 86),Z943,Z943⟩,⟨Z1873,Z5960,Z1873,Z1873⟩,⟨(R u127 Z2852 127),(R (R (R (R Z7284 u18 18) u82 82) u108 108) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4086,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1273,(R Z5082 u86 86),Z1273,Z1273⟩,⟨Z2040,Z6727,Z2040,Z2040⟩,⟨Z3087,(R Z7731 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z556 79),(R Z4418 u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1423,(R Z5374 u86 86),Z1423,Z1423⟩,⟨(R Z2266 u42 42),Z6959,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z721,Z4824,Z721,Z721⟩,⟨Z1783,Z5753,Z1783,Z1783⟩,⟨(R u113 Z2633 113),(R (R Z7227 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1023,Z4976,Z1023,Z1023⟩,⟨Z1919,(R (R Z6172 u18 18) u82 82),Z1919,Z1919⟩,⟨(R u113 Z2940 113),(R Z7575 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4138,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1307,Z5128,Z1307,Z1307⟩,⟨(R u106 Z2113 106),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7843 u108 108) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z589,Z4560,Z589,Z589⟩,⟨Z1479,(R (R Z5416 u86 86) u126 126),Z1479,Z1479⟩,⟨Z2342,(R Z7027 u108 108),Z2342,Z2342⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z747 79),Z4874,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,(R Z5782 u126 126),Z1815,Z1815⟩,⟨(R u49 Z2719 49),(R (R Z7244 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z272,Z3885,Z272,Z272⟩,⟨(R (R Z1100 u24 24) u54 54),Z5012,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z1948 u54 54),(R Z6476 u108 108),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2986 u42 42),(R Z7645 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z471,(R Z4292 u86 86),Z471,Z471⟩,⟨(R Z1340 u82 82),Z5167,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6845 u116 116),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R Z3199 u54 54)⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨Z1507,Z5506,Z1507,Z1507⟩,⟨(R u106 Z2381 106),Z7095,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3452⟩⟩,⟨⟨⟨Z159,Z3739,Z159,Z159⟩,⟨(R u96 (R u79 Z790 79) 96),Z4911,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1832,Z5825,Z1832,Z1832⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R Z7264 u18 18) u82 82),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),Z4028,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5035 u126 126),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z1990,(R Z6640 u104 104),Z1990,Z1990⟩,⟨(R u127 Z3049 127),(R Z7694 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4348,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1389 u95 95),(R Z5328 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2235,(R (R Z6905 u18 18) u82 82),Z2235,Z2235⟩,(R u127 Z3253 127)⟩,⟨⟨Z669,Z4743,Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5554,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z7176 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z708,(R Z4793 u86 86),Z708,Z708⟩,⟨(R Z1736 u42 42),Z5641,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2543 49),(R (R Z7201 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z965 u84 84),Z4954,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1886,Z6008,Z1886,Z1886⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R (R Z7291 u18 18) u82 82) u116 116),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z382 88),Z4100,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1286,(R (R Z5087 u86 86) u126 126),Z1286,Z1286⟩,⟨Z2046,Z6744,Z2046,Z2046⟩,⟨Z3093,(R (R Z7751 u104 104) u116 116),Z3093,Z3093⟩⟩,⟨⟨Z567,Z4448,Z567,Z567⟩,⟨Z1430,(R (R Z5381 u86 86) u126 126),Z1430,Z1430⟩,⟨Z2302,Z6978,Z2302,Z2302⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z727 15),Z4840,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1789,(R Z5760 u126 126),Z1789,Z1789⟩,⟨(R Z2645 u116 116),(R (R (R Z7231 u18 18) u82 82) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z250,Z3868,Z250,Z250⟩,⟨Z1049,Z4981,Z1049,Z1049⟩,⟨Z1924,(R (R Z6192 u18 18) u82 82),Z1924,Z1924⟩,⟨(R u113 Z2952 113),Z7587,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1320,Z5149,Z1320,Z1320⟩,⟨(R u106 Z2167 106),Z6767,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u63 Z3128 63)⟩,⟨⟨Z594,Z4572,Z594,Z594⟩,⟨Z1490,Z5429,Z1490,Z1490⟩,⟨Z2347,(R (R Z7040 u18 18) u82 82),Z2347,Z2347⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3699,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z753 79),Z4880,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1820,Z5790,Z1820,Z1820⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7249 u18 18) u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z284,Z3976,Z284,Z284⟩,⟨(R Z1150 u24 24),Z5018,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u118 Z1958 118),(R Z6544 u104 104),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u106 Z3001 106),(R (R Z7668 u104 104) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z488,(R Z4306 u86 86),Z488,Z488⟩,⟨Z1364,Z5181,Z1364,Z1364⟩,⟨Z2189,(R Z6860 u116 116),Z2189,Z2189⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z632 15),(R Z4692 u126 126),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1517,Z5512,Z1517,Z1517⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7113 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3458⟩⟩,⟨⟨⟨Z172,Z3759,Z172,Z172⟩,⟨(R u49 (R u1 Z830 1) 49),Z4918,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1836,(R Z5836 u126 126),Z1836,Z1836⟩,⟨(R u63 Z2815 63),(R (R Z7268 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4046 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,Z5049,Z1235,Z1235⟩,⟨Z2016,Z6669,Z2016,Z2016⟩,⟨(R u127 Z3057 127),Z7699,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,Z4364,Z512,Z512⟩,⟨Z1394,(R Z5334 u86 86),Z1394,Z1394⟩,⟨(R Z2240 u108 108),(R (R Z6909 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3258 127)⟩,⟨⟨Z682,(R Z4752 u86 86),Z682,Z682⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5564,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2525 113),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z712,(R (R Z4798 u86 86) u126 126),Z712,Z712⟩,⟨Z1751,Z5669,Z1751,Z1751⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z7218 u18 18) u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z978 20),Z4963,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1899,(R Z6084 u108 108),Z1899,Z1899⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z7336 u104 104),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z393 88),Z4116,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1291,Z5105,Z1291,Z1291⟩,⟨(R u48 Z2050 48),(R (R Z6751 u18 18) u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3097,(R (R Z7798 u104 104) u108 108),Z3097,Z3097⟩⟩,⟨⟨Z578,(R Z4466 u126 126),Z578,Z578⟩,⟨(R u96 Z1439 96),(R Z5388 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2319 u47 47),(R Z6987 u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z735 15),Z4863,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,Z5766,Z1799,Z1799⟩,⟨Z2664,(R (R (R Z7235 u18 18) u82 82) u116 116),Z2664,Z2664⟩⟩,⟨⟨Z260,Z3875,Z260,Z260⟩,⟨(R Z1070 u86 86),Z4988,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1929,(R (R (R Z6208 u18 18) u82 82) u104 104),Z1929,Z1929⟩,⟨(R u113 Z2958 113),Z7604,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4180,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,Z5155,Z1327,Z1327⟩,⟨(R u106 Z2171 106),Z6825,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3162 127)⟩,⟨⟨Z605,Z4582,Z605,Z605⟩,⟨(R Z1494 u95 95),Z5470,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u48 Z2352 48),(R (R Z7044 u18 18) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4897 u126 126),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1824,(R Z5795 u126 126),Z1824,Z1824⟩,⟨(R u113 Z2744 113),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3990,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1156 88),Z5023,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1968,(R Z6576 u104 104),Z1968,Z1968⟩,⟨(R Z3013 u126 126),(R Z7678 u108 108),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u106 Z495 106),Z4316,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1370,Z5190,Z1370,Z1370⟩,⟨Z2198,(R (R Z6875 u108 108) u116 116),Z2198,Z2198⟩,(R u63 Z3240 63)⟩,⟨⟨(R u79 Z646 79),Z4724,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1521 u32 32),Z5523,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u48 Z2471 48),Z7127,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3464⟩⟩,⟨⟨⟨Z180,Z3763,Z180,Z180⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4938 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1848,Z5860,Z1848,Z1848⟩,⟨(R u127 Z2834 127),(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4058 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1242,(R Z5056 u126 126),Z1242,Z1242⟩,⟨(R Z2027 u104 104),Z6713,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3068,(R Z7712 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),Z4384,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1402 20),(R (R Z5339 u86 86) u126 126),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u48 Z2249 48),(R (R Z6913 u18 18) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u63 Z3266 63)⟩,⟨⟨Z690,Z4760,Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5580 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),(R (R Z7187 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33562 ok33562)
