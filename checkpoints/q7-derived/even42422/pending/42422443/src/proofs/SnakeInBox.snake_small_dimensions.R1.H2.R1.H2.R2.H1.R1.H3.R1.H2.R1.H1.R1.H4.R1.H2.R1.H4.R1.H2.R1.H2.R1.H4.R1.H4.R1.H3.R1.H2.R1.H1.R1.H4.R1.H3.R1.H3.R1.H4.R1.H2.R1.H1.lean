import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s38491 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195235) (lf 81368424251412) (lf 155653)) (node (lf 8486285992611741450374) (lf 783705504295010320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995510293) (lf 9150666037728258162766) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131109) (lf 129757338861676) (lf 8121131109) (lf 8121131109))) (node (node (lf 1140957195) (lf 981874338628845584) (lf 801730898323456036) (lf 1140957195)) (node (lf 1071961176664227982) (lf 1116976278525181976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029609626) (lf 860268902083624972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 1062970471157170268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 954846693886673028) (lf 136350381572140) (lf 1062942977796112426) (lf 954846693886673028)) (node (lf 101717107875993) (lf 819750793317302316) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990819) (lf 81370840555540) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 97863514603528) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 1008919579315667022) (lf 134152767569988) (lf 221207)) (node (lf 981897982089117834) (lf 7822347324439237607470) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399416036) (lf 105014769532970) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 101164465389580) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3506545) (lf 101165002440724) (lf 1597587)) (node (lf 101166412513444) (lf 1080943082922835984) (lf 101166412513444) (lf 101166412513444)) (node (lf 65426781003847) (lf 9298167939321234718810) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117027414004498644) (lf 14966128708) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892722831) (lf 963859940656201752) (lf 8117477209723059650596) (lf 13892722831)) (node (lf 62126769446957) (lf 92363272060968) (lf 62126769446957) (lf 62126769446957)) (node (lf 139103053766869) (lf 122607895674892) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050869) (lf 738667307118723080) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429905047) (lf 1080959579020197934) (lf 111063023042608) (lf 14429905047)) (node (lf 12550824091) (lf 1135007169977434156) (lf 12550824091) (lf 12550824091)) (node (lf 134156258156708) (lf 101166076387364) (lf 134156258156708) (lf 134156258156708)) (node (lf 3211529) (lf 111057654333448) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 1008926174237950042) (lf 129749620408388) (lf 1564823)) (node (lf 1495254456089477132) (lf 954863182198341686) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16175194287) (lf 6375899184) (lf 16175194287) (lf 16175194287)) (node (lf 3178821) (lf 945857086213472268) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3473789) (lf 8707773011286746021908) (lf 1105927)) (node (lf 837765199679471754) (lf 9298167898639304491024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16711868569) (lf 122606552645640) (lf 16711868569) (lf 16711868569)) (node (lf 16577781943) (lf 6980100166) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 954855490918711336) (lf 1062940778772693030) (lf 9731956877)) (node (lf 1089973376620322978) (lf 819747495453573160) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827023) (lf 122604942589964) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 945837291111350280) (lf 974943) (lf 974943))) (node (node (lf 828750302635278484) (lf 107214866481210) (lf 1062964968028782640) (lf 828750302635278484)) (node (lf 1564855) (lf 1008919572671741996) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 122606553202724) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244315) (lf 7453151215494289850380) (lf 3244315) (lf 3244315))) (node (node (lf 15100813457) (lf 6420151563962208682000) (lf 1099008059235991620) (lf 15100813457)) (node (lf 16174932113) (lf 8855446063959214129210) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242032) (lf 134155384815664) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3359055) (lf 9002920912068589207564) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2885787659) (lf 756694357259911184) (lf 828755800930730020) (lf 2885787659)) (node (lf 11068532859376786292772) (lf 1008889885857513496) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 50033349713947) (lf 111063492804616) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315284664) (lf 1098989372571549770) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161436819) (lf 4295327779) (lf 1098969576328986662) (lf 14161436819)) (node (lf 11437512784544503578646) (lf 7896161319033439420456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 843843) (lf 860285395295158292) (lf 843843) (lf 843843)) (node (lf 1958079) (lf 101166210138120) (lf 1958079) (lf 1958079))) (node (node (lf 14832328845) (lf 123151745286179) (lf 1098976173398474802) (lf 14832328845)) (node (lf 11953940565910645915652) (lf 1080987063388209196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 1004413778718703654) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 828753600296828940) (lf 3326251) (lf 3326251))) (node (node (lf 1026913085091496068) (lf 9150341744470226436112) (lf 8707854110164899299410) (lf 1026913085091496068)) (node (lf 120410953392339) (lf 1080983764853276736) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 12819300420) (lf 16443662515) (lf 16443662515)) (node (lf 3359067) (lf 738671709728833556) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 990873288056373268) (lf 1106053)) (node (lf 26940786663461) (lf 8264925050528321617936) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544308438262509764628) (lf 8855419056655101018196) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852564565) (lf 6375915588) (lf 7852564565) (lf 7852564565))) (node (node (lf 9731940485) (lf 1080953530431176720) (lf 101166076461092) (lf 9731940485)) (node (lf 26941189365777) (lf 9150512885654113337368) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510321755) (lf 1004392886252634124) (lf 6510321755) (lf 6510321755)) (node (lf 14020102025499227619436) (lf 1098999263142862940) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3691192343) (lf 878304193596047406) (lf 9003001993354556440618) (lf 3691192343)) (node (lf 101717040758936) (lf 954858784151683116) (lf 101717040758936) (lf 101717040758936)) (node (lf 7852597349) (lf 1062972117538930708) (lf 7852597349) (lf 7852597349)) (node (lf 1157563659344281824) (lf 111063023042568) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 778255) (lf 963886881576763476) (lf 1062960575082758218) (lf 778255)) (node (lf 6241738821) (lf 9150539919346505515054) (lf 6241738821) (lf 6241738821)) (node (lf 138554573168868) (lf 105014769811498) (lf 138554573168868) (lf 138554573168868)) (node (lf 3359035) (lf 990868890009862156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 101165002719252) (lf 1409359877)) (node (lf 12349415590) (lf 8043735258429244735504) (lf 12349415590) (lf 12349415590)) (node (lf 14430134423) (lf 9298276037806919712880) (lf 14430134423) (lf 14430134423)) (node (lf 8121147507) (lf 134153237332036) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706439) (lf 1080953530968047640) (lf 9002956954059747770404) (lf 13892706439)) (node (lf 62125695639569) (lf 981877083783659560) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101305045) (lf 76972189859852) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527069) (lf 801717702841434120) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143619751945) (lf 1135014320159031342) (lf 129754720993328) (lf 18143619751945)) (node (lf 102816351084699) (lf 1080966172666970156) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274567) (lf 122606552907812) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 120953259130888) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627507527822) (lf 1135026965952036954) (lf 111057654333508) (lf 8191210140627507527822)) (node (lf 12322920488879339945998) (lf 1080963973643763766) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 111057050353712) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 1098979473544347660) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 990873288862040084) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 756688304577249304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2040021) (lf 14965669896) (lf 2040021) (lf 2040021)) (node (lf 70926621122665) (lf 134153237332038) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1812111379) (lf 1008898686447255592) (lf 909828290939273254) (lf 1812111379)) (node (lf 3422855189) (lf 8264979106917989695528) (lf 3422855189) (lf 3422855189)) (node (lf 12987084341976450695200) (lf 1098983321835044876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 747687700647411720) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 1008908582051905594) (lf 1098999263142838320) (lf 6107389979)) (node (lf 1441222253865320480) (lf 963886874261880876) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925227) (lf 1098983323445657636) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 6272631652368769122316) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 8855121781696298680336) (lf 129749620686918) (lf 352291)) (node (lf 16175079569) (lf 1117005965339246656) (lf 16175079569) (lf 16175079569)) (node (lf 17248952557) (lf 122607492431922) (lf 17248952557) (lf 17248952557)) (node (lf 3490127) (lf 8707854071681992327180) (lf 3490127) (lf 3490127)))) (node (node (node (lf 5033517067) (lf 878297594512916496) (lf 9002776810074652622884) (lf 5033517067)) (node (lf 1433647) (lf 8264925054926368129048) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 122609640030216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1004423677276291154) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074131) (lf 113260637044780) (lf 93463052156970) (lf 46730922074131)) (node (lf 135802102669491) (lf 8265105207707556298792) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 105013293121556) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 93463186325512) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319053) (lf 131952334995520) (lf 9002956961756329164850) (lf 1319053)) (node (lf 12027664488512300269574) (lf 1135039055815114796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 122606687420454) (lf 1941613) (lf 1941613)) (node (lf 3408175) (lf 8707610877302113878028) (lf 3408175) (lf 3408175))) (node (node (lf 30239724216359) (lf 837748699420786704) (lf 1062970465587101788) (lf 30239724216359)) (node (lf 8043744303020015894674) (lf 1117015860944044096) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 12348809286) (lf 16846315699) (lf 16846315699)) (node (lf 3490139) (lf 747678906567671828) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 828760197903564820) (lf 1597573)) (node (lf 57727649128487) (lf 819734301314039824) (lf 57727649128487) (lf 57727649128487)) (node (lf 134705007206611) (lf 9150666041026793046100) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 122609103093828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3154255887) (lf 1134996725959720976) (lf 945846087204765732) (lf 3154255887)) (node (lf 62125695688745) (lf 9298113859841822457880) (lf 62125695688745) (lf 62125695688745)) (node (lf 8389369947) (lf 105012756086796) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 129757338239080) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893331) (lf 954870335063883822) (lf 97861098684464) (lf 10268893331)) (node (lf 1116994424628641944) (lf 1116988373152940076) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7315693637) (lf 1004393987374891044) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 134152767569928) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 1117009268907638868) (lf 1062970470687408220) (lf 1319055)) (node (lf 6241738765) (lf 8265123225404600696878) (lf 6241738765) (lf 6241738765)) (node (lf 7584211023) (lf 1098983323848310826) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 828760197366693900) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 945837291111743508) (lf 2483134469)) (node (lf 58827831894059) (lf 9298113855443775946768) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101255893) (lf 134153237332063) (lf 15101255893) (lf 15101255893)) (node (lf 7986667575) (lf 111057050353734) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175854089) (lf 92369915838504) (lf 1062939679261524004) (lf 26939175854089)) (node (lf 91882494582086001678942224) (lf 1134999473395957800) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1826911) (lf 1004413776973873164) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 76972793364488) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1261025489527685128) (lf 954870335600754742) (lf 120952453627952) (lf 1261025489527685128)) (node (lf 2072763) (lf 119852807749676) (lf 2072763) (lf 2072763)) (node (lf 16040911015) (lf 1004413778584485924) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 134148204068872) (lf 3457297) (lf 3457297))) (node (node (lf 6509830169) (lf 1135030262339436640) (lf 115455700910148) (lf 6509830169)) (node (lf 16040714383) (lf 8265096208204882935862) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946281) (lf 120952655151152) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260743) (lf 76972793823244) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 1098959680724336660) (lf 13745036271623)) (node (lf 24741897609229) (lf 9150341748868272947224) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843353) (lf 12348809224) (lf 1843353) (lf 1843353)) (node (lf 1693423836756607080) (lf 1004418179181199434) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10134659219) (lf 1116985077504344104) (lf 909818389160558630) (lf 10134659219)) (node (lf 169332575715364) (lf 963862685005905960) (lf 169332575715364) (lf 169332575715364)) (node (lf 17248821469) (lf 738671709124853780) (lf 17248821469) (lf 17248821469)) (node (lf 2056439) (lf 101166075904008) (lf 2056439) (lf 2056439))) (node (node (lf 1532059) (lf 1135014320964337722) (lf 990893085037396018) (lf 1532059)) (node (lf 565315) (lf 1117009263874179116) (lf 565315) (lf 565315)) (node (lf 8255266859) (lf 105014500917286) (lf 8255266859) (lf 8255266859)) (node (lf 3326245) (lf 738667309400621068) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 6862945479326081286160) (lf 8707809069770579001418) (lf 1400995)) (node (lf 63227757764691) (lf 1008922871206674496) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679219) (lf 990889780932476978) (lf 7852679219) (lf 7852679219)) (node (lf 3277139) (lf 9003074034455920082956) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13624254603) (lf 878304191582781456) (lf 90164651491364) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 819738699360550936) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138003542139083) (lf 12818645000) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 1062964968028889170) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704425477) (lf 119859854393388) (lf 1098971775351783466) (lf 5704425477)) (node (lf 100617327796375) (lf 8855419032465845207080) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 122605479182356) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 97859890708488) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832279693) (lf 136347495456832) (lf 1098976173398753330) (lf 14832279693)) (node (lf 6107553867) (lf 927837185984954414) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 1099000915765919782) (lf 8389533805) (lf 8389533805)) (node (lf 3211569) (lf 828755799320117260) (lf 3211569) (lf 3211569))) (node (node (lf 96218610196615) (lf 963849490866208784) (lf 96218610196615) (lf 96218610196615)) (node (lf 1744981) (lf 1135043453861691456) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 122609640865874) (lf 68727597867123) (lf 68727597867123)) (node (lf 3375457) (lf 765693303735009300) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 801722104512135188) (lf 1204363)) (node (lf 57727112224777) (lf 954842291477413904) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832803989) (lf 8855446079352376918102) (lf 14832803989) (lf 14832803989)) (node (lf 139104664461525) (lf 120952655151172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301985295) (lf 878297595049787416) (lf 1098968476817063972) (lf 5301985295)) (node (lf 35737416605737) (lf 9298167903037351002136) (lf 35737416605737) (lf 35737416605737)) (node (lf 8389369941) (lf 801717705861644300) (lf 8389369941) (lf 8389369941)) (node (lf 16980599021) (lf 1099008064269221996) (lf 16980599021) (lf 16980599021))) (node (node (lf 12282159251) (lf 1008901980485435427) (lf 1062947375842476080) (lf 12282159251)) (node (lf 67623924949035) (lf 954863182198259756) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 122606552743972) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 6979878920) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 1008923977362178134) (lf 1099008063799459948) (lf 1269903)) (node (lf 7315431437) (lf 9298167915131978907694) (lf 7315431437) (lf 7315431437)) (node (lf 7449731119) (lf 122607492284464) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 9002812825677532119052) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 1098959680724041748) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 8855419019271705673744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1843415) (lf 105013292728328) (lf 1843415) (lf 1843415)) (node (lf 16712130743) (lf 120959097602118) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035244958226898321416) (lf 92363473551400) (lf 801731996492890150) (lf 10035244958226898321416)) (node (lf 92487031319406406267060242) (lf 8264925063722461151272) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 778319) (lf 990868890211549196) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 81367081844744) (lf 1007735) (lf 1007735))) (node (node (lf 12416393367) (lf 1080963977066709046) (lf 129749620408368) (lf 12416393367)) (node (lf 516155) (lf 138546787123244) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 990896932388569124) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375385) (lf 666609713886167052) (lf 3375385) (lf 3375385))) (node (node (lf 1319065) (lf 1135039060579942512) (lf 1062970465587003460) (lf 1319065)) (node (lf 1974479) (lf 981886979388473402) (lf 1974479) (lf 1974479)) (node (lf 70926084186161) (lf 129755190755376) (lf 70926084186161) (lf 70926084186161)) (node (lf 3342667) (lf 7748542315054057996300) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740061028098481635332) (lf 123156241842243) (lf 747687702660694052) (lf 9740061028098481635332)) (node (lf 59926672416805) (lf 83567179038744) (lf 59926672416805) (lf 59926672416805)) (node (lf 51133398278219) (lf 14965833736) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018101) (lf 122609103339594) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013723795) (lf 100066497314860) (lf 1062940778772873254) (lf 12013723795)) (node (lf 1499191) (lf 1116985074618204200) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 1004396185324437524) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 90166933094408) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 117658683621440) (lf 97863514751026) (lf 14698111115)) (node (lf 1663171) (lf 1135024762163740716) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 122607895887910) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 8707601870102859120652) (lf 3326247) (lf 3326247))) (node (node (lf 88255274378863047984037892) (lf 7895963147455695224848) (lf 9003002010946742485066) (lf 88255274378863047984037892)) (node (lf 102157552558725185994768402) (lf 1008923970718318656) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 1062954527366152242) (lf 7718199347) (lf 7718199347)) (node (lf 3408215) (lf 738671707312914452) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13624369291) (lf 107212047908880) (lf 1062939679261065252) (lf 13624369291)) (node (lf 131403384938639) (lf 963853888912883736) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003407855771) (lf 129757338238984) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 1099000918718709842) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268876933) (lf 131948911886371) (lf 990893084500525098) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 9298167911833444024360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 990896931314827284) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 6979715080) (lf 8657969217) (lf 8657969217))) (node (node (lf 270363) (lf 954876383787122766) (lf 115461069619268) (lf 270363)) (node (lf 58829979607051) (lf 1008901980485582894) (lf 58829979607051) (lf 58829979607051)) (node (lf 110016824881924623630630956) (lf 105015709876266) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277107) (lf 765688909446594572) (lf 3277107) (lf 3277107))) (node (node (lf 100617059360903) (lf 1116971880478507024) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135158341) (lf 8855401038958056620110) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566579) (lf 12819300456) (lf 8389566579) (lf 8389566579)) (node (lf 3490145) (lf 8117333085738890510356) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3260771) (lf 81368558469140) (lf 90119)) (node (lf 8486322021408760414342) (lf 7822203192758487072784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672045589) (lf 8265105231896812109908) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131093) (lf 134153237889140) (lf 8121131093) (lf 8121131093))) (node (node (lf 3020038157) (lf 981891930814890000) (lf 801730900605157412) (lf 3020038157)) (node (lf 8781505959233624260750) (lf 1134990677303099416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956382669815962) (lf 666609717040283660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 1062970465587028060) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 136352529055788) (lf 909820590197129258) (lf 1237015)) (node (lf 136901614297257) (lf 837765192095219756) (lf 136901614297257) (lf 136901614297257)) (node (lf 8929278100447367282850) (lf 122605479460884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 1062947375842476040) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 1080977173353726030) (lf 129754720993350) (lf 221199)) (node (lf 1053955576127045770) (lf 8043735274921919152174) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131957302051044) (lf 122606955577386) (lf 131957302051044) (lf 131957302051044)) (node (lf 3424567) (lf 76970377740300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 909828289731313684) (lf 7158066364012550996100)) (node (lf 101166412513444) (lf 1116971880478670864) (lf 101166412513444) (lf 101166412513444)) (node (lf 12618104422856248672278) (lf 9298239996915272777818) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980628) (lf 129755190755396) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745222795) (lf 963877532842246168) (lf 909817291662245924) (lf 11745222795)) (node (lf 62125695672337) (lf 927833887449907240) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832853205) (lf 105012756250636) (lf 14832853205) (lf 14832853205)) (node (lf 141304224653533) (lf 747674506507681800) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7896026202252887867526) (lf 1080971124630487086) (lf 115461069619248) (lf 7896026202252887867526)) (node (lf 16845856947) (lf 102258876825644) (lf 16845856947) (lf 16845856947)) (node (lf 1892455) (lf 122607895871524) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 1062960569982205960) (lf 3227913) (lf 3227913))) (node (node (lf 1826967) (lf 1008926176385433690) (lf 134148203790404) (lf 1826967)) (node (lf 1695823) (lf 963870381587300406) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 14965833776) (lf 16040943823) (lf 16040943823)) (node (lf 3195205) (lf 990893082487259148) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 9002920916466635718676) (lf 1006706695)) (node (lf 1053944579064422562) (lf 9150666003643397701648) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1843413) (lf 105014500835336) (lf 1843413) (lf 1843413)) (node (lf 16577650871) (lf 129755190755398) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 963862690173468712) (lf 1098969576328527910) (lf 10805715085)) (node (lf 1089971177395601554) (lf 8264961092519480180776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843297) (lf 1062954524816015372) (lf 1843297) (lf 1843297)) (node (lf 909407) (lf 81370839941128) (lf 909407) (lf 909407))) (node (node (lf 1269787) (lf 927848738104918074) (lf 1098993765584617520) (lf 1269787)) (node (lf 1564847) (lf 1080977167783411756) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004648) (lf 1062954526426628132) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359007) (lf 666609717644263436) (lf 3359007) (lf 3359007))) (node (node (lf 1335331) (lf 684626312492679184) (lf 990902974870536262) (lf 1335331)) (node (lf 1974497) (lf 954876376337989696) (lf 1974497) (lf 1974497)) (node (lf 13577380161132323209264) (lf 105015709941810) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3408207) (lf 945832894541742092) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2885804043) (lf 89619861700624) (lf 765702101304426532) (lf 2885804043)) (node (lf 11068532859376786292748) (lf 1080947480969183256) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 67626072694811) (lf 122609103093768) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056315) (lf 1098989367538212938) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 10939269164) (lf 9003074048749571244070) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 8265096200508301541416) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 843811) (lf 801722103908155412) (lf 843811) (lf 843811)) (node (lf 1827007) (lf 91264028819464) (lf 1827007) (lf 1827007))) (node (node (lf 1810587) (lf 123156241842240) (lf 8117477217419641045042) (lf 1810587)) (node (lf 56630687948871) (lf 1117015860944044076) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 1004418176765280294) (lf 16846250155) (lf 16846250155)) (node (lf 3391789) (lf 747674508521160716) (lf 3391789) (lf 3391789))) (node (node (lf 1026913085091496068) (lf 9297915697060171284496) (lf 9003002015344788996178) (lf 1026913085091496068)) (node (lf 133605361361107) (lf 1117012562409111616) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 12348809284) (lf 16577880275) (lf 16577880275)) (node (lf 3391835) (lf 8707601874500905631764) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 81370840170516) (lf 1138821)) (node (lf 22542605918217) (lf 8855220860888101011472) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832804051) (lf 8855446078252865290324) (lf 14832804051) (lf 14832804051)) (node (lf 112434676557187077582389332) (lf 14965850180) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 79174300680324) (lf 1080971122617221136) (lf 1062950678135930916) (lf 79174300680324)) (node (lf 62125695688749) (lf 9298086838244058185752) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725987057755) (lf 860278797688422412) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 1099000919389798492) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838675991) (lf 95668450885678) (lf 1062942977796407338) (lf 5838675991)) (node (lf 136351858475176) (lf 963865983540641836) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258181) (lf 1098983322371915796) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 120958627840008) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 981901280086278228) (lf 1098989372101787722) (lf 86441664369572614215221262)) (node (lf 7315480645) (lf 9298113871936450363438) (lf 7315480645) (lf 7315480645)) (node (lf 1957999) (lf 122606955855914) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 76972793659404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 1062950677062189076) (lf 2483101701)) (node (lf 12349415588) (lf 8265096187314162008080) (lf 12349415588) (lf 12349415588)) (node (lf 16577650839) (lf 122606552866852) (lf 16577650839) (lf 16577650839)) (node (lf 8121147495) (lf 134148203995204) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892968591) (lf 1080971123154092056) (lf 990882084955062308) (lf 13892968591)) (node (lf 62126769446929) (lf 1008898681950535720) (lf 62126769446929) (lf 62126769446929)) (node (lf 16980386013) (lf 122604942311436) (lf 16980386013) (lf 16980386013)) (node (lf 16980549869) (lf 101164465094664) (lf 16980549869) (lf 16980549869))) (node (node (lf 10330320810210796666888) (lf 100066497396790) (lf 134152767569968) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 113254932676652) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274535) (lf 105014366879780) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 1062970465587003400) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1080987068958376032) (lf 1062960569982206020) (lf 1318945)) (node (lf 12322920488879339913230) (lf 1116992771199598646) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 122609103093808) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 76970512121868) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 8707854076080038838292) (lf 11208351879)) (node (lf 26941055131685) (lf 7822176175558769311768) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745049) (lf 105015306240008) (lf 1745049) (lf 1745049)) (node (lf 1693423836756623476) (lf 134148203995206) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 3422724115) (lf 1008898681950724136) (lf 990893084232089638) (lf 3422724115)) (node (lf 7852154917) (lf 8855274917277769089064) (lf 7852154917) (lf 7852154917)) (node (lf 12987084341976450695200) (lf 1098955282677751820) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 765702099425329160) (lf 2105583) (lf 2105583))) (node (node (lf 10404369013426299748362) (lf 1008913531397734458) (lf 129749620686896) (lf 10404369013426299748362)) (node (lf 11806492703664705503264) (lf 981901273039798316) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 8255283307) (lf 1098968476817285156) (lf 8255283307) (lf 8255283307)) (node (lf 3195173) (lf 738667307924226060) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 756683905188560912) (lf 1099008059235991622) (lf 417827)) (node (lf 131956429406352) (lf 1135020364117164096) (lf 131956429406352) (lf 131956429406352)) (node (lf 140753663541484) (lf 105015306403890) (lf 140753663541484) (lf 140753663541484)) (node (lf 3539279) (lf 9003001976861882023948) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597722763) (lf 819744752043212816) (lf 801730896981262372) (lf 9597722763)) (node (lf 26941189349415) (lf 8855220865286147522584) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825607806998102042) (lf 120959097602056) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255332411) (lf 115455701016658) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677893637) (lf 116561319460908) (lf 990885382684278826) (lf 1677893637)) (node (lf 101717107859607) (lf 8855401018067335692328) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990885) (lf 81370236354580) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 990885382684229640) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832377997) (lf 131954482479168) (lf 8707854092572713254962) (lf 14832377997)) (node (lf 12027736546106338197510) (lf 1135043453861691436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722712109) (lf 1062954526560845862) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457327) (lf 9002758782482003574796) (lf 3457327) (lf 3457327))) (node (node (lf 88859811084653856798556166) (lf 79169132527632) (lf 1098999263142936668) (lf 88859811084653856798556166)) (node (lf 8929188018558074372242) (lf 1135030259721961536) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 14966784070) (lf 16309182643) (lf 16309182643)) (node (lf 3539291) (lf 7748380189865518874644) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 801722102096216084) (lf 1138823)) (node (lf 57727112241161) (lf 8855256889685120040976) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330785941) (lf 9298239993616737894484) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 115461539381316) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301739535) (lf 1135014318145765392) (lf 990882084149559332) (lf 5301739535)) (node (lf 35737416622097) (lf 8265123213309972791320) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510321749) (lf 76972189679628) (lf 6510321749) (lf 6510321749)) (node (lf 139105067245789) (lf 134153237332072) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10268893319) (lf 963877534318641198) (lf 97861232902192) (lf 10268893319)) (node (lf 136351858360472) (lf 1135002771930857516) (lf 136351858360472) (lf 136351858360472)) (node (lf 7315693605) (lf 860280998322323492) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 111055641018376) (lf 3227907) (lf 3227907))) (node (node (lf 1564833) (lf 1135023667417153620) (lf 1098999267706437724) (lf 1564833)) (node (lf 7315480589) (lf 9298140893534214635566) (lf 7315480589) (lf 7315480589)) (node (lf 7584210991) (lf 1098971775352168490) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 801717704049704972) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 990873288056537108) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 8855401004873196158992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1761493) (lf 105012755791880) (lf 1761493) (lf 1761493)) (node (lf 16712130803) (lf 122609103093830) (lf 16712130803) (lf 16712130803))) (node (node (lf 26939175837705) (lf 837761900606865448) (lf 1098968476817358884) (lf 26939175837705)) (node (lf 1466419) (lf 783718698434543656) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 945832893937762316) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 1062926485121237000) (lf 1056887) (lf 1056887))) (node (node (lf 1261025489527668744) (lf 981891933365026870) (lf 6979878960) (lf 1261025489527668744)) (node (lf 2064570) (lf 123151745286188) (lf 2064570) (lf 2064570)) (node (lf 16577781927) (lf 945860936114782244) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 1099008059235991560) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 1135030264486920288) (lf 1062964968028782660) (lf 4362346513)) (node (lf 131405532717199) (lf 8265123229802647207990) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913457) (lf 122610311200816) (lf 62129856913457) (lf 62129856913457)) (node (lf 3293511) (lf 1062926485121695756) (lf 3293511) (lf 3293511)))) (node (node (node (lf 22541666164743) (lf 107214597963811) (lf 9003074038853966594068) (lf 22541666164743)) (node (lf 59926403964965) (lf 9297915701458217795608) (lf 59926403964965) (lf 59926403964965)) (node (lf 2039961) (lf 14966784008) (lf 2039961) (lf 2039961)) (node (lf 16712130805) (lf 990902975072010314) (lf 16712130805) (lf 16712130805))) (node (node (lf 10403094675) (lf 1135014319756378152) (lf 945847186716393510) (lf 10403094675)) (node (lf 169332575715348) (lf 981877083783823400) (lf 169332575715348) (lf 169332575715348)) (node (lf 2105569) (lf 1004392886789505044) (lf 2105569) (lf 2105569)) (node (lf 2056431) (lf 90164517175304) (lf 2056431) (lf 2056431))) (node (node (lf 1794203) (lf 113260637044800) (lf 1062950679075455026) (lf 1794203)) (node (lf 581699) (lf 1135023662652096556) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 860285396503117862) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 7453223273088327909388) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 756683906530738192) (lf 9002956974950468698186) (lf 1466531)) (node (lf 47834460741651) (lf 1080980466318344256) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986896947) (lf 1004423675128807474) (lf 7986896947) (lf 7986896947)) (node (lf 3293523) (lf 6272631656766815633428) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11476787339) (lf 79169132453904) (lf 945846087204601892) (lf 11476787339)) (node (lf 96218744414351) (lf 837753097870065688) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733373595) (lf 6980100104) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 1062972121699680338) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981044251920580612) (lf 123151745122339) (lf 8707664936990316838954) (lf 10182981044251920580612)) (node (lf 135801968418983) (lf 9298140890235679752232) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 1004413777510744084) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 12348424200) (lf 8658034785) (lf 8658034785))) (node (node (lf 1810581) (lf 136352529055808) (lf 9003074055346641010738) (lf 1810581)) (node (lf 7181295691) (lf 954858784151830574) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930605) (lf 105014769352746) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244337) (lf 765688907030675468) (lf 3244337) (lf 3244337))) (node (node (lf 127005338443943) (lf 981863889644126224) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995625029) (lf 8265096221399022469198) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306159701) (lf 120959098355804) (lf 66528306159701) (lf 66528306159701)) (node (lf 3408225) (lf 828755799856988180) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 8707664924895688933396) (lf 1335435)) (node (lf 57727649128457) (lf 963849490866372624) (lf 57727649128457) (lf 57727649128457)) (node (lf 16443416725) (lf 9298167937122211463254) (lf 16443416725) (lf 16443416725)) (node (lf 9298276040563618513108) (lf 122610311200836) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956875) (lf 878301993096364056) (lf 990882084149575716) (lf 9731956875)) (node (lf 26941055115281) (lf 783718697226567720) (lf 26941055115281) (lf 26941055115281)) (node (lf 12839492374438441861204) (lf 1004400582834143244) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599005) (lf 1099008059235991647) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642899) (lf 1008901984982138926) (lf 1098976173398310960) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 963870381587218476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443613413) (lf 860285396368900132) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 129749620391944) (lf 3482023) (lf 3482023))) (node (node (lf 1564827) (lf 1080981571400237142) (lf 111055641034820) (lf 1564827)) (node (lf 7315628045) (lf 9298239972726016966702) (lf 7315628045) (lf 7315628045)) (node (lf 16175194347) (lf 12819300400) (lf 16175194347) (lf 16175194347)) (node (lf 3506497) (lf 101164465553420) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 1098959680724058132) (lf 10000375941)) (node (lf 102816082649227) (lf 9298140877041540218896) (lf 102816082649227) (lf 102816082649227)) (node (lf 16711950551) (lf 81370235961352) (lf 16711950551) (lf 16711950551)) (node (lf 16577880279) (lf 120952655151174) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035244966473436872716) (lf 107213658521640) (lf 101166210220070) (lf 10035244966473436872716)) (node (lf 102816619585683) (lf 8855220874082240544808) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843423) (lf 1004423672578670604) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 801722100888010760) (lf 1007727) (lf 1007727))) (node (node (lf 10805780629) (lf 1080971125167358006) (lf 990902974870536240) (lf 10805780629)) (node (lf 516151) (lf 954876376337989676) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 990882084351082532) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408153) (lf 6567707499954620760076) (lf 3408153) (lf 3408153))) (node (node (lf 1319057) (lf 1135043458626453624) (lf 1098999263142838340) (lf 1319057)) (node (lf 1695889) (lf 1008908577555349562) (lf 1695889) (lf 1695889)) (node (lf 70926084153393) (lf 129757338239024) (lf 70926084153393) (lf 70926084153393)) (node (lf 3375437) (lf 8117477196528920117260) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9740061028098951421956) (lf 138551552344099) (lf 747687705076613156) (lf 9740061028098951421956)) (node (lf 59926672416781) (lf 954846689523761176) (lf 59926672416781) (lf 59926672416781)) (node (lf 51133398278171) (lf 12818366472) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956283577) (lf 1062960575552520266) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 107214597963820) (lf 9002956955159259398182) (lf 14161207443)) (node (lf 65424633258007) (lf 1134999473396121640) (lf 65424633258007) (lf 65424633258007)) (node (lf 942181) (lf 105013292957716) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 1062939679260966920) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 117660831105088) (lf 1062947375842623538) (lf 14698373275)) (node (lf 1728707) (lf 1008926169741606956) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 91265841004582) (lf 15906726059) (lf 15906726059)) (node (lf 3424553) (lf 9002749775282748817420) (lf 3424553) (lf 3424553))) (node (node (lf 125905424130181) (lf 8043537100045640073232) (lf 1062960569982451786) (lf 125905424130181)) (node (lf 102158438002440724053245970) (lf 1080981565829988416) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 1062972119552196658) (lf 16577896691) (lf 16577896691)) (node (lf 3424599) (lf 738671707447132180) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624500363) (lf 927831143100301328) (lf 1098968476816900132) (lf 13624500363)) (node (lf 855780147877691534) (lf 981868287690801176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675210) (lf 134153237331976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 120959097700444) (lf 16846250203) (lf 16846250203))) (node (node (lf 14295441557) (lf 131952334995500) (lf 1062950678538584106) (lf 14295441557)) (node (lf 9076653869361651925142) (lf 9150666016837537234984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 990873288258060308) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 129749620228104) (lf 8657838145) (lf 8657838145))) (node (node (lf 270359) (lf 963883583041880142) (lf 120958627840068) (lf 270359)) (node (lf 99740291233317385788735498) (lf 1080959575597252654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 105014769516586) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391797) (lf 8707628891700623392780) (lf 3391797) (lf 3391797))) (node (node (lf 127005875364007) (lf 1134986279256424464) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734814781461) (lf 8265123242996786741326) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 12348883039) (lf 68727597867093) (lf 68727597867093)) (node (lf 3514795) (lf 8707628896098669903892) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548875) (lf 3309923) (lf 909808493555744788) (lf 548875)) (node (lf 8486322024707295297670) (lf 7895990169053459496976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 8855401042256591503444) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566565) (lf 134155385372788) (lf 8389566565) (lf 8389566565))) (node (node (lf 9887652990688889487364) (lf 1008895936393117712) (lf 8707664933691781955620) (lf 9887652990688889487364)) (node (lf 26941189365801) (lf 7896134288639582126104) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810525) (lf 1004384090159480844) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1062972122370768988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910035) (lf 138549404860460) (lf 8707773023381373927466) (lf 1677910035)) (node (lf 136901614297241) (lf 95661806960684) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876069) (lf 1062954525352886292) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 1098976173398310920) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 1117005970372755534) (lf 990902981044699210) (lf 188431)) (node (lf 1053962173196812426) (lf 8265096203806836424750) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554573168874) (lf 1004413778987139114) (lf 138554573168874) (lf 138554573168874)) (node (lf 3506487) (lf 76970511958028) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3277173) (lf 945857086750343188) (lf 1089541)) (node (lf 11342758052) (lf 1134986279256588304) (lf 11342758052) (lf 11342758052)) (node (lf 12618104422856248573974) (lf 9150666047623862812768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982748884) (lf 129749620613188) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13892706443) (lf 981891931351760920) (lf 8707773020082839044132) (lf 13892706443)) (node (lf 35737416572945) (lf 954855485616783400) (lf 35737416572945) (lf 35737416572945)) (node (lf 16980353243) (lf 76972189843468) (lf 16980353243) (lf 16980353243)) (node (lf 17249050861) (lf 765688905285599240) (lf 17249050861) (lf 17249050861))) (node (node (lf 1253401) (lf 1116999921649516590) (lf 120958627840048) (lf 1253401)) (node (lf 12550758555) (lf 954865381221548076) (lf 12550758555) (lf 12550758555)) (node (lf 7449944167) (lf 105014366863396) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 990907372917112840) (lf 3293449) (lf 3293449))) (node (node (lf 1564815) (lf 1080983770423492698) (lf 945866977925742660) (lf 1564815)) (node (lf 61028197556295) (lf 981884780365217846) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 12818366512) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 101164465848332) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 8117513229723985657876) (lf 2617319431)) (node (lf 1053937981793255562) (lf 9298239956233342550032) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16711950549) (lf 105014769303560) (lf 16711950549) (lf 16711950549)) (node (lf 9150697582724241866934) (lf 129749620613190) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 87970662170764) (lf 981877088682983464) (lf 8707664934791293583398) (lf 87970662170764)) (node (lf 1089973376418857106) (lf 8855256902879259574312) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1585337444088922204) (lf 1062926485121916940) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138689183988937637950) (lf 1062930883167813640) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 954870335869190202) (lf 120953259130928) (lf 3959644179)) (node (lf 1441187619047604256) (lf 1117005965339246636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13282196226605860044840) (lf 1062939679261450276) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490079) (lf 8707529812508821061644) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 7600743184681767469072) (lf 990907372917112902) (lf 303139)) (node (lf 1843345) (lf 1008919572671742016) (lf 1843345) (lf 1843345)) (node (lf 13577380161132188991536) (lf 105015306387506) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3440975) (lf 9002956940865608237068) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2885902347) (lf 107212047745040) (lf 765702103586127908) (lf 2885902347)) (node (lf 11068532857727317475340) (lf 1134990677302935576) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 67626072629275) (lf 115461539381256) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615731) (lf 1099000918181838922) (lf 8389615731) (lf 8389615731))) (node (node (lf 1220629) (lf 4496818220) (lf 801734195516145706) (lf 1220629)) (node (lf 101717107957927) (lf 8855392010868080934952) (lf 101717107957927) (lf 101717107957927)) (node (lf 106994141370981130044981282) (lf 1004400583371014164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 91266444738568) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805747853) (lf 123151745310784) (lf 8707773027779420438578) (lf 10805747853)) (node (lf 47834057990151) (lf 1135030259721961516) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 1004423674323501094) (lf 15772246187) (lf 15772246187)) (node (lf 3457325) (lf 747674508655378444) (lf 3457325) (lf 3457325))) (node (node (lf 125355399856260) (lf 783705503087034384) (lf 1098993765584797778) (lf 125355399856260)) (node (lf 133605361377491) (lf 1135026961187029056) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 14966784068) (lf 16577880243) (lf 16577880243)) (node (lf 3440987) (lf 9002749779680795328532) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 1062930883168043028) (lf 1204357)) (node (lf 57727112241189) (lf 9150368766067990708240) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443416787) (lf 9150593983432754987092) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028083) (lf 111063492804676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 1116982327450206224) (lf 1098979475154960420) (lf 1171471)) (node (lf 35737416622121) (lf 8265096191712208519192) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869909) (lf 1004393985764278284) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227553884) (lf 129755190755432) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3691175955) (lf 107214061174830) (lf 9003074050948594499626) (lf 3691175955)) (node (lf 136351858475160) (lf 1008901980485435436) (lf 136351858475160) (lf 136351858475160)) (node (lf 7047258149) (lf 1099000914557960212) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 12348882952) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 1008922877850550356) (lf 1098993770148298834) (lf 1319067)) (node (lf 5033730061) (lf 8265105211006091182126) (lf 5033730061) (lf 5033730061)) (node (lf 7584211051) (lf 1062954526829281322) (lf 7584211051) (lf 7584211051)) (node (lf 3440955) (lf 1062926485121531916) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 1098979474081218580) (lf 4630585349)) (node (lf 1400875) (lf 8855391997673941401616) (lf 1400875) (lf 1400875)) (node (lf 135804116164759) (lf 12818571332) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147479) (lf 134155384815684) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842263877932630150) (lf 1116999920173121560) (lf 8707854084876131860516) (lf 7600842263877932630150)) (node (lf 91880723694654925561987088) (lf 1080956277062205480) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16980353237) (lf 909832137485139980) (lf 16980353237) (lf 16980353237)) (node (lf 16980549853) (lf 76970377445384) (lf 16980549853) (lf 16980549853))) (node (node (lf 1261025489527685140) (lf 107214598045750) (lf 111055641018416) (lf 1261025489527685140)) (node (lf 138001260109979) (lf 116553870213164) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449927751) (lf 122606552924196) (lf 7449927751) (lf 7449927751)) (node (lf 3293453) (lf 1098999263142838280) (lf 3293453) (lf 3293453))) (node (node (lf 2214797329) (lf 1117015863829921888) (lf 1098989367538040900) (lf 2214797329)) (node (lf 16040714443) (lf 1135007169977516086) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 115455096930352) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211591) (lf 909804095509397516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 9003001981259928535060) (lf 11208417415)) (node (lf 26941055131661) (lf 8264898033328603856920) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711852185) (lf 122607492284424) (lf 16711852185) (lf 16711852185)) (node (lf 1693419988264583272) (lf 134155384815686) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570207763) (lf 1080956280485314600) (lf 101166210678822) (lf 5570207763)) (node (lf 7852154901) (lf 927833887450071080) (lf 7852154901) (lf 7852154901)) (node (lf 1585337444088922144) (lf 1099000914021089292) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 90163174998024) (lf 2105567) (lf 2105567))) (node (node (lf 1269907) (lf 1080971125435793466) (lf 134148204068912) (lf 1269907)) (node (lf 11806492703664705503264) (lf 1008922871206674476) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315742795) (lf 1099000915631702052) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 828752500785184780) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 6420223621556246741008) (lf 8117513259410799607882) (lf 1351843)) (node (lf 1728595) (lf 963886874261880896) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 122607492448306) (lf 1990771) (lf 1990771)) (node (lf 3162451) (lf 1062926485121990668) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10403029131) (lf 878301992559493136) (lf 101166076002340) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 9150368770466037219352) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510733439179) (lf 120952655151112) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 122609640210514) (lf 8255135803) (lf 8255135803))) (node (node (lf 46730922074117) (lf 117660831105068) (lf 93465468076074) (lf 46730922074117)) (node (lf 135802102669479) (lf 9298122875837170237480) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876163) (lf 122605479165972) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 93465468026888) (lf 8658067553) (lf 8658067553))) (node (node (lf 1810593) (lf 136347495432227) (lf 9003001997752602951730) (lf 1810593)) (node (lf 12027736550504384708614) (lf 819750793988456494) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389501035) (lf 1062972118746890278) (lf 8389501035) (lf 8389501035)) (node (lf 3506479) (lf 765688905688498188) (lf 3506479) (lf 3506479))) (node (node (lf 88859811120682653817520134) (lf 927820693310373904) (lf 9003074078436385194076) (lf 88859811120682653817520134)) (node (lf 8929206032956583854226) (lf 1117024657037197376) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 111063493705802) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178845) (lf 8707610881700160389140) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 801722102230433812) (lf 1204359)) (node (lf 26940786647049) (lf 837748699823554576) (lf 26940786647049) (lf 26940786647049)) (node (lf 134704470319253) (lf 9298276022413756923988) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 115455096930372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5301723147) (lf 89620398571544) (lf 90166933356580) (lf 5301723147)) (node (lf 62126769446959) (lf 9298140881439586730008) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725987057749) (lf 122604942131212) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599029) (lf 134148204068959) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282175639) (lf 981880387217866798) (lf 990889780730806320) (lf 12282175639)) (node (lf 1531963) (lf 100059853537324) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 105014366699556) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 115454224400392) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 981902379597906006) (lf 129754720993384) (lf 1826977)) (node (lf 7315628101) (lf 8855446057362144362542) (lf 7315628101) (lf 7315628101)) (node (lf 7449960527) (lf 1099000916034355242) (lf 7449960527) (lf 7449960527)) (node (lf 3408193) (lf 801717704183922700) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 81370840334356) (lf 2483200005)) (node (lf 90068884532267570048622626) (lf 9150548910053085855760) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16711868629) (lf 76972189384712) (lf 16711868629) (lf 16711868629)) (node (lf 16712130791) (lf 115455096930374) (lf 16712130791) (lf 16712130791))) (node (node (lf 26940249612297) (lf 92363272028195) (lf 9003074047650059616292) (lf 26940249612297)) (node (lf 3959873587) (lf 7822203205952626606120) (lf 3959873587) (lf 3959873587)) (node (lf 778331) (lf 1004418175020449804) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 1098955282677071880) (lf 1056879) (lf 1056879))) (node (node (lf 101715094462613) (lf 1008906383028650038) (lf 129749620391984) (lf 101715094462613)) (node (lf 1564735) (lf 131948912050220) (lf 1564735) (lf 1564735)) (node (lf 135255904018598) (lf 945846088077295652) (lf 135255904018598) (lf 135255904018598)) (node (lf 3522833) (lf 6051198665889813790732) (lf 3522833) (lf 3522833))) (node (node (lf 6509830161) (lf 1117024659922944112) (lf 1098993765584617540) (lf 6509830161)) (node (lf 1071978770998050958) (lf 8855446061760190873654) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926084186217) (lf 12818645040) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342663) (lf 1098955282677530636) (lf 3342663) (lf 3342663)))) (node (node (node (lf 22541666230281) (lf 13086752803) (lf 747687701318516772) (lf 22541666230281)) (node (lf 59926403964941) (lf 783709901133545496) (lf 59926403964941) (lf 59926403964941)) (node (lf 1117015867253227672) (lf 12818350088) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 136905775554745) (lf 1004423676739420234) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013707411) (lf 95668450738220) (lf 91266444984358) (lf 12013707411)) (node (lf 1387172460260261908) (lf 1008898681950699560) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1843361) (lf 860278798225293332) (lf 1843361) (lf 1843361)) (node (lf 2056415) (lf 909817289648668680) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 113262784528448) (lf 97861233049650) (lf 12550627475)) (node (lf 614467) (lf 1008923970718318636) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 1004400584578973734) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 8117306059743079727116) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 7600815242275805528080) (lf 990902975675990090) (lf 1351717)) (node (lf 63227757748243) (lf 1117009263874179136) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332435) (lf 105015306682418) (lf 8255332435) (lf 8255332435)) (node (lf 3424597) (lf 738671705970737172) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13624270987) (lf 89619861864464) (lf 990882084149395492) (lf 13624270987)) (node (lf 131403384971431) (lf 927825091357048856) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855819) (lf 129755190755336) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 1098993770618060882) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268876947) (lf 123156241842220) (lf 101166478819370) (lf 10268876947)) (node (lf 135801968320663) (lf 8855446054063609479208) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892547) (lf 945860935041040404) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 4563795976) (lf 8658034753) (lf 8658034753))) (node (node (lf 1810573) (lf 138549404860480) (lf 12348604484) (lf 1810573)) (node (lf 5302214667) (lf 963865983540789294) (lf 5302214667) (lf 5302214667)) (node (lf 7584194605) (lf 122606955397162) (lf 7584194605) (lf 7584194605)) (node (lf 3326257) (lf 7453250294686092181516) (lf 3326257) (lf 3326257))) (node (node (lf 100616656707719) (lf 1008885487811002384) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045651) (lf 8043744299713359953998) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131123) (lf 120958627864668) (lf 8121131123) (lf 8121131123)) (node (lf 3440993) (lf 765693305077186580) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 9002812830075578630164) (lf 1597579)) (node (lf 10920688686960707141640) (lf 981863889644290064) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1098999269653364884) (lf 8855446081551400173658) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135043461982863588) (lf 12818645060) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956871) (lf 107212584779800) (lf 1062939679261245476) (lf 9731956871)) (node (lf 62125695672361) (lf 819747494782402600) (lf 62125695672361) (lf 62125695672361)) (node (lf 139103322218715) (lf 105015709630476) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 1099008066416705644) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 1008901980485607470) (lf 12348588080) (lf 12282159239)) (node (lf 11585104751532957843482) (lf 1008906378532012076) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676901) (lf 1004400584444756004) (lf 15906676901) (lf 15906676901)) (node (lf 3383707) (lf 134148203773960) (lf 3383707) (lf 3383707))) (node (node (lf 1826971) (lf 1117010368419266646) (lf 120952453644356) (lf 1826971)) (node (lf 1495254456089526340) (lf 9298276001523035996206) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16175194343) (lf 14966784048) (lf 16175194343) (lf 16175194343)) (node (lf 3522881) (lf 101164465569804) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 7748542319452104507412) (lf 11074117765)) (node (lf 129205167055019) (lf 8855446040869469945872) (lf 129205167055019) (lf 129205167055019)) (node (lf 2040023) (lf 122605478772744) (lf 2040023) (lf 2040023)) (node (lf 16577880247) (lf 122610311200838) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035244966473436872712) (lf 927833893154439208) (lf 91264028901414) (lf 10035244966473436872712)) (node (lf 133603213631667) (lf 9150368779262130241576) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827035) (lf 105012756545548) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 101165002031112) (lf 1007711) (lf 1007711))) (node (node (lf 12416393365) (lf 1135014320695902262) (lf 1062960569982206000) (lf 12416393365)) (node (lf 516143) (lf 963883575726948396) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 1004423674189283364) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424537) (lf 828743704692031500) (lf 3424537) (lf 3424537))) (node (node (lf 1843361) (lf 6198790635077291409424) (lf 129749620686916) (lf 1843361)) (node (lf 16175079631) (lf 1080966172667019322) (lf 16175079631) (lf 16175079631)) (node (lf 13577380161132323242088) (lf 134153237332016) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391821) (lf 909804097522712588) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1138699) (lf 734170311808974864) (lf 9002758795676143108132) (lf 1138699)) (node (lf 59926403915789) (lf 963853888912719896) (lf 59926403915789) (lf 59926403915789)) (node (lf 67626206978123) (lf 6375915528) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712114361) (lf 1062960569982378058) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013756563) (lf 102265520603180) (lf 9003001991155533185062) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 8265069178910537269288) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 876647) (lf 81370236190740) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 1098968476816801800) (lf 2023615) (lf 2023615))) (node (node (lf 1269909) (lf 119857706909760) (lf 1098976173398458418) (lf 1269909)) (node (lf 6778691653) (lf 1080983764853276716) (lf 6778691653) (lf 6778691653)) (node (lf 16040943819) (lf 122606687125542) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 747674507178983436) (lf 3162411) (lf 3162411))) (node (node (lf 92370051022980) (lf 8264898028930557345808) (lf 9003074068540780544074) (lf 92370051022980)) (node (lf 102158438020455122562727954) (lf 1117010363385823296) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 1098983324385181746) (lf 16846332147) (lf 16846332147)) (node (lf 3490135) (lf 7748371182666264117268) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1155085) (lf 954870333050617872) (lf 828760198977306660) (lf 1155085)) (node (lf 1071961176664260774) (lf 1008889885857677336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191345281055680184474) (lf 134148203995144) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 120953259155548) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108257235077) (lf 131948912074796) (lf 1098979475557613610) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 9298239969427482083368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 1004423673115541524) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 134148203610120) (lf 17249050873) (lf 17249050873))) (node (node (lf 270351) (lf 981897981551394894) (lf 12348883012) (lf 270351)) (node (lf 129207314800843) (lf 1116988373153087534) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 93464864260138) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424565) (lf 9002776796880513089548) (lf 3424565) (lf 3424565))) (node (node (lf 6715398561535624495238) (lf 6715398548333900709904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135158293) (lf 8855446074954330406990) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389599349) (lf 14966784104) (lf 8389599349) (lf 8389599349)) (node (lf 3539297) (lf 801722100888240148) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 945837291111579668) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 8043564121643404345360) (lf 1384489) (lf 1384489)) (node (lf 12544308438262509879316) (lf 8265123246295321624660) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566549) (lf 12818366532) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731940491) (lf 1008913528579162128) (lf 9002812838871671652388) (lf 9731940491)) (node (lf 35737416622125) (lf 8265069170114444247064) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332555817045) (lf 860277698176778252) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 1098999268176199772) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677910023) (lf 878301994572759086) (lf 8707854088174666743850) (lf 1677910023)) (node (lf 136901614182553) (lf 927837185984806956) (lf 136901614182553) (lf 136901614182553)) (node (lf 7315726437) (lf 1062930883168428052) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 12348588040) (lf 17248952545) (lf 17248952545))) (node (node (lf 778263) (lf 1135020368882270286) (lf 111063023288394) (lf 778263)) (node (lf 8634058124478159274122) (lf 8855392014166615818286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554371817700) (lf 1004423674591936554) (lf 138554371817700) (lf 138554371817700)) (node (lf 3522871) (lf 909804095509233676) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3252619) (lf 990893083024130068) (lf 872488965)) (node (lf 101166412513444) (lf 8265069165716397735952) (lf 101166412513444) (lf 101166412513444)) (node (lf 16577650899) (lf 9298240000213807661152) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 129757338239044) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 1008913529116033048) (lf 8117513238520078680100) (lf 11745222791)) (node (lf 62126769446953) (lf 963862685005742120) (lf 62126769446953) (lf 62126769446953)) (node (lf 139103322218709) (lf 122604942295052) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050845) (lf 76969035268104) (lf 17249050845) (lf 17249050845))) (node (node (lf 13745439023113) (lf 1135002774548742190) (lf 12348882992) (lf 13745439023113)) (node (lf 16845856939) (lf 1008908577555300396) (lf 16845856939) (lf 16845856939)) (node (lf 7986815079) (lf 90166329376804) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 1098993765584617480) (lf 3326217) (lf 3326217))) (node (node (lf 1826959) (lf 1117012567442522202) (lf 990902974870536260) (lf 1826959)) (node (lf 12322848423038629232654) (lf 1008906378532094006) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911055) (lf 14965850160) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 1062950676525318156) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 9002956945263654748180) (lf 4764803079)) (node (lf 1053944578863022218) (lf 756688303235072024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101239449) (lf 12818186248) (lf 15101239449) (lf 15101239449)) (node (lf 2039929) (lf 129757338239046) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1008898681950502947) (lf 101166210383910) (lf 1204243)) (node (lf 8929061901273685835922) (lf 837761893963087912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1585320401457348640) (lf 1062972117002059788) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105595) (lf 1098959680723648520) (lf 2105595) (lf 2105595))) (node (node (lf 6107127819) (lf 981891933633462330) (lf 1062970465587003440) (lf 6107127819)) (node (lf 1441222253865320496) (lf 1135020364117164076) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 13282196226605860028456) (lf 1062972118612672548) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522847) (lf 9002677717688710758412) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 8264825971336519286800) (lf 1098999263142838342) (lf 319523)) (node (lf 1974417) (lf 1080977167783411776) (lf 1974417) (lf 1974417)) (node (lf 16175194349) (lf 97862910771250) (lf 16175194349) (lf 16175194349)) (node (lf 3457359) (lf 990868890815528972) (lf 3457359) (lf 3457359)))) (node (node (node (lf 5033385995) (lf 783715955024183312) (lf 8707628904894762926116) (lf 5033385995)) (node (lf 11068532859376786243596) (lf 783709902341521432) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 104576584825608357357961242) (lf 115455096930312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 990907373118521426) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677893651) (lf 13086752812) (lf 101166478655530) (lf 1677893651)) (node (lf 101717107957911) (lf 9298113868637915480104) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892581) (lf 122607895740436) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 1062940778772611080) (lf 2105473) (lf 2105473))) (node (node (lf 1319061) (lf 123158389325888) (lf 9002920932959310135346) (lf 1319061)) (node (lf 12027736550504854511682) (lf 1117024657037197356) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224444023324234301610) (lf 105014501376038) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 747674510937079820) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 819734300642869264) (lf 9003074072938827055186) (lf 1368103)) (node (lf 8929206034056162730178) (lf 1080987063388209216) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 12819300422) (lf 16846315731) (lf 16846315731)) (node (lf 3473755) (lf 747678905225494548) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1098959680723877908) (lf 1335429)) (node (lf 26940786663433) (lf 9297942718657935556624) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916693) (lf 9298167936022699835476) (lf 14295916693) (lf 14295916693)) (node (lf 136905641320661) (lf 111057050353732) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1140973579) (lf 1116999919636250640) (lf 909817289648930852) (lf 1140973579)) (node (lf 26941189333009) (lf 8855392002071987912728) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725718605909) (lf 860280996711710732) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025498824900700) (lf 129749620686943) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5838921751) (lf 927848737299611694) (lf 101167015542832) (lf 5838921751)) (node (lf 1116994424628641944) (lf 1080959575597105196) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7852630117) (lf 860278799299035172) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 129754720993288) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 1080980471888609364) (lf 120958627938396) (lf 1319063)) (node (lf 7315628107) (lf 9298122879135705120814) (lf 7315628107) (lf 7315628107)) (node (lf 7584211047) (lf 1062972119015325738) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 1098955282677366796) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 909808493555908628) (lf 1409392645)) (node (lf 32438747504683) (lf 9150539902853831098384) (lf 32438747504683) (lf 32438747504683)) (node (lf 1108007568553951382) (lf 14965850175) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147447) (lf 111063492804678) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 1135014318682636312) (lf 9003001990056021557284) (lf 1187857)) (node (lf 91882494649641645491191848) (lf 1116985074618040360) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1135030266232520916) (lf 909804096918732812) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980484317) (lf 909804095508938760) (lf 16980484317) (lf 16980484317))) (node (node (lf 1261021641035644936) (lf 927848737836482614) (lf 115454224400432) (lf 1261021641035644936)) (node (lf 9224227823600260169882) (lf 117653516058668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 909832139095752740) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 129749620686856) (lf 3375377) (lf 3375377))) (node (node (lf 4362346521) (lf 1117015865977405536) (lf 990907372917112900) (lf 4362346521)) (node (lf 13893197967) (lf 8265069186607118663734) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 122609640030256) (lf 1974385) (lf 1974385)) (node (lf 3227975) (lf 990868890010025996) (lf 3227975) (lf 3227975)))) (node (node (node (lf 91269532598407) (lf 3506559) (lf 1062930883168501780) (lf 91269532598407)) (node (lf 59926672416811) (lf 8855193843688383250456) (lf 59926672416811) (lf 59926672416811)) (node (lf 2040033) (lf 12819300360) (lf 2040033) (lf 2040033)) (node (lf 1693423836756623464) (lf 945866978798223434) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5570453523) (lf 1080971124227833896) (lf 1062950678270148646) (lf 5570453523)) (node (lf 7852040213) (lf 954855485616947240) (lf 7852040213) (lf 7852040213)) (node (lf 1843421) (lf 860277698713649172) (lf 1843421) (lf 1843421)) (node (lf 2105535) (lf 801730896981164040) (lf 2105535) (lf 2105535))) (node (node (lf 1269899) (lf 1116999922454822970) (lf 1099008059235991600) (lf 1269899)) (node (lf 1597507) (lf 1080980466318344236) (lf 1597507) (lf 1597507)) (node (lf 7315742763) (lf 1004396186532397094) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 738667309266403340) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 6715371526736136437776) (lf 945866979402203210) (lf 1368227)) (node (lf 50033618231379) (lf 981901273039798336) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 990896933328093234) (lf 7852679251) (lf 7852679251)) (node (lf 3195219) (lf 1098955282677825548) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11476770955) (lf 837759150552727568) (lf 90164517273636) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 9297942723055982067736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003542139091) (lf 122610311200776) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 1062964973599031378) (lf 16980599027) (lf 16980599027))) (node (node (lf 5704458261) (lf 119857706909740) (lf 1062942977795948586) (lf 5704458261)) (node (lf 135802102669463) (lf 8265123222106065813544) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876131) (lf 81370236370964) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 1062942977795899400) (lf 8658067521) (lf 8658067521))) (node (node (lf 1220749) (lf 136350381572160) (lf 1062947375842918450) (lf 1220749)) (node (lf 1663051) (lf 837765192497971246) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 1098983323579875366) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178801) (lf 6567806579146423091212) (lf 3178801) (lf 3178801))) (node (node (lf 100617059377319) (lf 954842291477250064) (lf 1099008059235991656) (lf 100617059377319)) (node (lf 8929206034056095482002) (lf 1135039055815114816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 122609103994954) (lf 2007157) (lf 2007157)) (node (lf 3318163) (lf 9002758786880050085908) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 7748434233061047418900) (lf 1597575)) (node (lf 57727649128485) (lf 927820693310537744) (lf 57727649128485) (lf 57727649128485)) (node (lf 16443482325) (lf 8265123247394833252438) (lf 16443482325) (lf 16443482325)) (node (lf 136905641205973) (lf 122609640030276) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5301723143) (lf 107212584615960) (lf 1062939679261229092) (lf 5301723143)) (node (lf 62125695688721) (lf 8855446045267516456984) (lf 62125695688721) (lf 62125695688721)) (node (lf 8389402717) (lf 860285394758287372) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180253) (lf 134155384815720) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429659287) (lf 981891932828155950) (lf 97863514603568) (lf 14429659287)) (node (lf 32439015923739) (lf 927841584031383596) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 90166329212964) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 120952453627912) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 1008923975214694486) (lf 134152767570024) (lf 1269911)) (node (lf 6241689613) (lf 9150593962542034059310) (lf 6241689613) (lf 6241689613)) (node (lf 7449927759) (lf 105015306240048) (lf 7449927759) (lf 7449927759)) (node (lf 3440961) (lf 801717706465624076) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 1062930883168206868) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 8265123208911926280208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150809) (lf 122604941836296) (lf 14430150809) (lf 14430150809)) (node (lf 16712130775) (lf 122609640030278) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 92369916002344) (lf 765703199339659302) (lf 10035172900632860393480)) (node (lf 7717937171) (lf 8043564134837543878696) (lf 7717937171) (lf 7717937171)) (node (lf 778327) (lf 990896930777956364) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 738671705165299720) (lf 1056863) (lf 1056863))) (node (node (lf 10268893333) (lf 1008913531129298998) (lf 134148203774000) (lf 10268893333)) (node (lf 532543) (lf 136347495432236) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 1004418176631062564) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 6124985642184786214924) (lf 3326229) (lf 3326229))) (node (node (lf 6510092321) (lf 1117024662070427760) (lf 120953259130948) (lf 6510092321)) (node (lf 1843407) (lf 963872580610555962) (lf 1843407) (lf 1843407)) (node (lf 62129722695729) (lf 14966128688) (lf 62129722695729) (lf 62129722695729)) (node (lf 3244363) (lf 1062926485121712140) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061023700435124228) (lf 117660831105059) (lf 828753601907441700) (lf 9740061023700435124228)) (node (lf 26941055082509) (lf 819738698689380376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 6375899144) (lf 1794139) (lf 1794139)) (node (lf 16712130745) (lf 111057654505546) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161191059) (lf 107214061027372) (lf 1098969576328691750) (lf 14161191059)) (node (lf 169332575600660) (lf 1080956277062369320) (lf 169332575600660) (lf 169332575600660)) (node (lf 843877) (lf 860280997248581652) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 990882084149297160) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 116561319460928) (lf 945853783786160178) (lf 14698111123)) (node (lf 680003) (lf 1080981565829988396) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 105015709843494) (lf 16846266603) (lf 16846266603)) (node (lf 3309863) (lf 738667311682322444) (lf 3309863) (lf 3309863))) (node (node (lf 3020234789) (lf 7822176171160722800656) (lf 8707854105766852788298) (lf 3020234789)) (node (lf 102158438020456222141603906) (lf 1135023662652096576) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332403) (lf 122607492726834) (lf 8255332403) (lf 8255332403)) (node (lf 3359063) (lf 828752501322055700) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11476885643) (lf 79169334018064) (lf 90166933192740) (lf 11476885643)) (node (lf 131403384971407) (lf 954846689523925016) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410684874907) (lf 129749620613128) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 1098993765584724050) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295408787) (lf 123158389325868) (lf 909828291207708714) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 9150593959243499175976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 1004418175557320724) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 120952453464072) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889287708812) (lf 138551552344128) (lf 111063023042628) (lf 990879889287708812)) (node (lf 7181393995) (lf 981880382318706734) (lf 7181393995) (lf 7181393995)) (node (lf 8389500973) (lf 860285396771553322) (lf 8389500973) (lf 8389500973)) (node (lf 3162419) (lf 8117333081340843999244) (lf 3162419) (lf 3162419))) (node (node (lf 127005875314855) (lf 1080943082922672144) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995624981) (lf 8265105228598277226574) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329415253) (lf 122610311954524) (lf 68727329415253) (lf 68727329415253)) (node (lf 3473761) (lf 7453250299084138692628) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 101165002424340) (lf 1335443)) (node (lf 101716168335525) (lf 1008885487811166224) (lf 101716168335525) (lf 101716168335525)) (node (lf 1761367) (lf 9150593986731289870426) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863572) (lf 6980100164) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745239183) (lf 927848735823216664) (lf 1098968476817080356) (lf 11745239183)) (node (lf 35737416605713) (lf 837761893560320040) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101305051) (lf 101164465774604) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 666609712007053320) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 12348604464) (lf 14429642887)) (node (lf 12550824107) (lf 1080963973643681836) (lf 12550824107) (lf 12550824107)) (node (lf 16443547813) (lf 105015709827108) (lf 16443547813) (lf 16443547813)) (node (lf 3178761) (lf 990902974870536200) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 1135024766928781398) (lf 6979895364) (lf 1237135)) (node (lf 1495254456089526284) (lf 837769590544482358) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175194319) (lf 12818350128) (lf 16175194319) (lf 16175194319)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 8117477200926966628372) (lf 11074183301)) (node (lf 129205167022219) (lf 9150593946049359642640) (lf 129205167022219) (lf 129205167022219)) (node (lf 1761433) (lf 105014366601224) (lf 1761433) (lf 1761433)) (node (lf 16577781975) (lf 12818645062) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035244966473436856328) (lf 954855485616750627) (lf 91266444820518) (lf 10035244966473436856328)) (node (lf 837769598262853778) (lf 9297942731852075089960) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827031) (lf 76972794044428) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 81368424022024) (lf 974959) (lf 974959))) (node (node (lf 12416458905) (lf 102265520652346) (lf 990907372917112880) (lf 12416458905)) (node (lf 1564859) (lf 981897974504865836) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820840) (lf 105014367158308) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490073) (lf 666609715228344332) (lf 3490073) (lf 3490073))) (node (node (lf 10805780625) (lf 684626311150501904) (lf 134148204068932) (lf 10805780625)) (node (lf 15101190289) (lf 8043735281518988918842) (lf 15101190289) (lf 15101190289)) (node (lf 13577312605488510992432) (lf 134148203995184) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3457357) (lf 8707773006888699510796) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1006739467) (lf 878285499884830736) (lf 765702099828031524) (lf 1006739467)) (node (lf 11068262641749675245580) (lf 981868287690637336) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 67626072694859) (lf 14965850120) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018041) (lf 1062972121162809418) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161240211) (lf 107214866432044) (lf 1062940778773151782) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 9150512894450206359592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 942183) (lf 122605479002132) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 91262686642184) (lf 1958111) (lf 1958111))) (node (node (lf 1269901) (lf 119859854393408) (lf 1062947375842639922) (lf 1269901)) (node (lf 5704818693) (lf 1135026961187029036) (lf 5704818693) (lf 5704818693)) (node (lf 16040943787) (lf 122606687141926) (lf 16040943787) (lf 16040943787)) (node (lf 3195179) (lf 6567788564747913576460) (lf 3195179) (lf 3195179))) (node (node (lf 125355601207458) (lf 8855193839290336739344) (lf 990907373722501202) (lf 125355601207458)) (node (lf 102158438020456222074355730) (lf 1008926169741606976) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 1099000916571226162) (lf 16443662547) (lf 16443662547)) (node (lf 3539287) (lf 8117306064141126238228) (lf 3539287) (lf 3539287)))) (node (node (node (lf 24740152582155) (lf 963877532305375248) (lf 801730898189238308) (lf 24740152582155)) (node (lf 1071961176664260750) (lf 1080947480969347096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675162) (lf 134155384815624) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 122610311299164) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295408773) (lf 131954482479148) (lf 93465468239914) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 9298275998224501112872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 105013293416468) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 97861098684424) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 1008919577168183374) (lf 129754720993348) (lf 778273)) (node (lf 1053962173398212802) (lf 1135002771931004974) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399416036) (lf 122606955561002) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506485) (lf 801717702841729036) (lf 3506485) (lf 3506485))) (node (node (lf 8486322024707362447522) (lf 6862972500923845558288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327672045637) (lf 9150593980134220103758) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306045013) (lf 129755191378028) (lf 66528306045013) (lf 66528306045013)) (node (lf 3162467) (lf 101165002260500) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p38491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bec1a6526786b2499a934c35924d149be2f5926ea4bb0d6492e523583a648d292cc33924b1497e1ac925ea49f0d4c927522f868648ba908c4a52421488601f922084fb0d0c13e428386860a0a0eec1cd03b9077e0e681de876b13041da424183a20902122c1d10489090e0e8824288f712f423d438786b20e1a1c0c35907010dfe1ac837e8c4b074c31242f986820be217ec34105f90bfe1a082fe87cf0d6c1f3432f867e0cba101c1cf040507fe0e781fe840b073c102424783a2091a15fc1d3057d0b0e0e982c287df0d6c1f743e986b60fa20fec1cf03f910be25f842e85f70d0417d42c783a60b1a160c1d305810b160e982c484930744124438386b20e0a1c2c35907090fb61ad83ec890712f4241447f897a11fa23ec4bd08f9120625e8480a4070d6490152d5860a4b52976c51d24d54ac61ad92b0a5470744951525383a6494a91bc341246d4bae09692e98fea1cf6417873c84ff07f4101853104fd4b9e0ae81a8a5cb00dc1b04f259e4a0d82971c41b0c3d4b86279861c8eb720bc3ad52df8f0a1f763fd87dc8f0720bc3c152dd809606a27f7c5a10b95078e0fe81ff0012139c0f14feb9fd63fba96dc57b0afa140a0acc15924594b66372827903514b5e05380a300450d861a88360a5ab0d0431c811505f54b4e25986fb0991434e14d829d14410fae1ad83ea9fd74b4c7f5840521a54b4e1fe83f91fd14b461a1809f245d4b3e27381e0a59b0ff48d751b1880a0ff48d847d98de612dc96583cf0fc21f8c423883d0fe21f64264817b08454aee0db92baa597052433683cf08cd3f767ee90911fb20fdc84944cd89661332964c59d0b36140a17bc341022a0bda963c14d00454b163fa882d905e20b27e0c38b07323f02961d04d23760fec8f150db8d921b4435843eb8bd60faa7f7cfef21b60fec86b52c19a1a39e41fd8e2ca57f44dc80783fb22850fae07083eaa57b1bfc92b92af0a054aee25986fb09924ae692d834aa56f06340cb81408ec31e443b041a3832a068c0a052b581ae0fb2959c4bf09761152958c4bd097e0f9a957c5330a621b92956c1b902813f7e1ad80d707d53f769568fdd07e63f7a956c40107f6429a92bc6ff24ad4aae1ad83eaa55314a4023854300b24a9e40787258fde1c92952c09104dd4a8e2b2807b048d4a8637485fd0d150a061a1828083cb073428f81e49f93142c2a14fbf8b52169428142398392018411c4fad9f5a3efc7d7838b1f913efe7d68fbf07123eca94fc50b06c14a760e6821f05f608127dfc38f1f5b3efc7dd83951f594a6e10d820f1ecd4a667738efb04223cba94bd0bd042644ca94ac33f0bba1784197529387220e348dc528d839a4a323d3c7ef0f4d4a4628f861ca51f00f40ee528d807a0792945c65d251304f418952878a361aac30e52858d5a4a0e20b861e9e4b1ea439bc7910e6d3c5e7928f2d07f23c5a940c6d70da61b440fd82ff033e0a0a93fc593067a0a5c048826ca4fb1bac333857109221a342e0927b907620f440d52798dde0d22265c4b30dee132a93bd2610dfa1b9293ac069046d1dde41a8776a4e715d42b88b64a4e349c428b8513238149c684b850f213149be07083ee85c30cec170526d8e421e8a1a6c337069949ae01e81e0a4d301c41c0526782a6053c1c05265897e047c011814d0351498e3c98767908e1d9a3d5c7ab0f814986338866f0a0507860e681e08403073c100525f80e20e0a92ec0710709496e3cd87f98ff61fe21a6c1b70699496633681490635495e2cd86e4a4ab12f419f867f0dc9494e2f580e1058549462ed85030c6a1882927c52f00920db2926d1fb2497015c924c74b0e4320dc39052478f4220241b086030a85491633a86e4a48708648fd52418e1a1e8291fc6af0b0948f610b824b23f548ee19281a8902b209c40a523982be06a291bc64302420bea0ecc0330392094428c81d8a46b17a433f82c4a4671cfc3fd8830a46306440c782810db20bf2917c5a1050148b6339847ea45748ac12c82571d6548ae750825b1db548a61ac856500f60e0a069c0d301a206a2910c1cd043e07723a9d2210ea5489e1a1827ea44b13042d583b4a40f074c90347598a3e46fa38cc7190eb11ece3f787b28f57211c40c470d8e1a1eaa911c7ab244320d440447bf903e1efa3aec8350eb91f461c79130822f045c0d447158e2a1f42405c52906d51c46388880a8ef31c543bc47ad8e221eb23aac8370ea9487e28e91bc84f70d0c13d521d8eaa20dc3af521b906a1d4a90cc1cd03c9485e3fb8731903e1cc22c4c1bb011205da08fc11b023e008a2c2c58909d2161290ac11d0232008a909c1130222008a908c67302a611fa877c091052602f238ec57701060e7a1a5c33706951c6e2c986f7096a02440da84cb0fe21fdc38e871b0fc21cc440e846901760e4c2e0462581aa0b0a30fc62509d6187a7b6d20f1eda0974877520f84b2095c1258f7aa41b3d2c83c825520bd482e85a907b04b63d6a904c25d04b23e3a903c0d50bc20b0a902d20522f60e348c2520587220e5c8bb5203829e054c1c25201a40246241cc9176a4030e4c1c6917ea3ff0ffc1f9918ca3fb0b9418651fb838a07628fcc1cf09e60af410251f78d9e1b348fac04b009a06a28f9c2950556283279ad1f323ea009c0158f34a3eb47cc75b80311d3d47ce014802f006a3a828f8c1b70691) (ReplayFast.packedGroup 6 0x4fc6316864aa7df04240858b1aa7db04249f153eb9f5a20ec8d3839923ad037e06f80db03514fa6334931ca7cf15c455853e58aea15c45b553e38de64d160d89344a7c306bc413536d867e05440d451f9a3f24db29efc1ef05054f761288d14a72b043c9ca5323845e4c8a9edc16701a54f6618e93d706954c26117866d02924c2418e93d78f161e529eac06f27a7156c122527f836649fc37c87670f260d2a9c8c66d2721485e90b80baa7a3043c318818b0f0a0b829e7c0a703f20a029e4c1b5277b4cfc05e53afa75e055c15f53b997da4ee49e493bca79b146c30e53cb808a07b29dec5710d062cdc2c2808327794f2624b8be90932110c5ea53998b564e629dcd3b917d94f1e13d93c5833e0bfa9d7d253275e0b029e1c2c109d64a329e0c563048d4efe1e592f1015616ac95183b4a77b3e340ba9146a777060418e53b985462cda9dbc6670d194ed614b85c0a76704c439f8784a7630b2c77e53af8bd211fa9d6c27b047648529d5c2bb25ad4ea61d493a78f8e1fda9d2c2b524b14e8e24a81b125394e8606a82bea53b4bbc94e868a908b0b843c38844a73f0fbc20e52a58dda4a929ced2d705014e6e1ad835908f94e660558280a72308bc93f939106394e5e2f09286a72b18c417047cb8e821f2a9c9c6c90d964e329c8c78b0ed14e3e38887fea71707bc13e827b0db24e2a9c6c1ef05024e2e0cf82fca5e302ac97853898e221e8a9c3d29d25dd4e1639e879706954e0e27484f90c414e0628f81dea64b0914120856526494dfe2748244a6fb147490c52f5a5ea0ea29bdc7e30fe54de604980baa6834d041b0537781261cd29bac7d70fe21332932c08924c94dce0a6814f00454dc60f38228a6df177c7ef536d85e20b0a3e1c7e30f854dae26692e902654da6377934ca6cf3e247c183891f0d4d961c691348c7718ec372536386e24d862cc83a88bcb1794372535f8b3209b29aec03f24314d6e388874aa6b34d641cb839122594d66898838d22754bd697a80baa6af024414980baa6ab156c1215353836e1bec2664117897e045a9a8c6ef06961a349a7c8250f294d360d9829f01064ca29a5c0f901ea008a9a4c843268f1fe42625345899a4ba4098534384f60a042d28246a6831d443d4533fa42e133299ec1bf265e4cee0cf8140a67319b499bc37108d14cd697c8130a66702641d553318cfe120a997c1bf01894c062c89300a65b0034161532b85260244994c34b261602ea993d2fd0b814c960ad8480a6470524336831ca6430524234531f822a0bf298ec6ed092e15dc952531b821604c298cc51d03bd4c5e0a98480a62b16441d452fba5f617022e2c15b0cfe12022dfc5c50d6a16fa989d30926231e6c987c7f909994c3637c834aa6171ccc3cd4765813e489a133c34b04ce1d943cc53098df60d2a983c6190d614c1604f92f2a607496c977530181260ea23cfc6fb0f3d4bfe3398480a5fb1e7441152fba5ee133297cc73f0f354bde3fc8820a5eb1f0439752f38b42489a978c5ab244d4b662cc826ea5971c543d252bd8fb6108a952d2ef253f1a3494ec8250fe54a4e1099076a4f31e9c3a152758ec21d1292bd129223a0e647c0524790021fc291ec0070e851cd605d85c10e6a208a918c3f9200147c67c5914b04aa43b2877c5a104f9434e07085eb0589214639e8130909f073c95e484d8a2a491a425c34325b1212694e82008e37122438d427f839e09fa3ecc62d0fb1132637984c8908f0a64869483d896a4b2a41dc393252520de016929e906b19c492b482f867a4a92413c33724f1207e2a992749017064c91847fb86a6202a3f7c50d247909b619e826c846b072411a4237839208da1bdc35506f51fa60d990ee86cf0d4c1b3436d86a60db2171c33b05c507b60e381ec83d7071c0f5426f867a09ba16fc33b05bd0b7619d82dc84e30cf41384233839208ca15cc1cb05711e7e19b91f086930cdc1a44347866e0d1a1a2c33706890f6e1ab83da86d30d4c1b4436b86a60daa1ebc35707ad0f7e1ab83de87b30d5c1ec4469896a11a21d4c4b907511d063cf87408f3b1e7c3ce47878f3e1e1a39ac79f0e69062e3fd818a8f931fec3e447918ff61fa2399c7fb0e651cfe3fd873e8eeb1e443ba47518f221d42393c7910e4d001e3f780068e5b1fbc39647d38fde1f4a40ec81f10391f1e40f87c68ed7207c3b54765903e1d923eac82f0fa91df6417877c8fb720bc3ed4825907a20ea3f1c83d0fc51ef641e87bc8f1720f43c5477b907a1dea3b1c83d0ec5200642388008e2f211c38b47e1908e1f823ebc8470fad1f0642387c08f13211c3c44781908e1e0240bc8171049052e413814a8f6f209c3db4773904e1dca395c8270e551dc641b87708e8f20d43a3470b906a1c2a3e6c8350f991b1642686c4908b2144362480790921b12402c84f0d89200e42586c49003211436244e5900613923ffc80109c91d1e3ff84e48e8b201c2724743900a13920c5c74503151d063a3818a8e2f1d0c0c5414b8e82052a003c717000d1c4e38980068e1f1c3c003470b8e16001a18dc33906350c7619c831c88d712d42354467896a119a211c4b70845109625b8424874f12e41d343ab89720eaa1eec35707b94bbe25984c8898b12cc26244c78966131a0acc4bd02b14b4e0db92d2a45b12f491652b586b64ad2947c1cd251d132e0da84ca869b)) (q (ReplayFast.packedGroup 6 0x7660ec87fb067e0d041a18c4518b6319468d8dd9007231ac278833503fa081c63a91fb04a651ba63ac2070a521d2c38885410b6e365a19acc6b09e200e419f8343002609246258d7704320cd412991fa98d700e419f8341068607fc10282070026312c19a91fb04a651c2632c33f06820d0c630c2c1057e13cc00a820498b70cfc1a08e2928ae3712622c33f0682372ca2b8e488ff70cfc1a08e9328ae37520ecc1d91c3a1fec6384c2d80de09223fdce3f008e34fc01c8e8d1b6a085412c91fb0e9e1c9402b80b3072a148e65e81751cf507660ec852318aa31d41c58c6128fa1fec2a78c448ff70e2c63087fb0b9a17641a08343185a081c0fe81ff002613c4632838508da0e546354c2da8fa00e41a08343188a319412991fb0e9e1e9c1b0839507320fc46358c2d186530c66a98d9a8ff70e2c01c83511b02072c19f87ff0e8a1eb43a887fb040e47ec1298c31254631123fdc341068607f40ff8041002613c462d8c6107060e8c3fd4d818a52316a618c6d7067e1b841a08343186213c42b3820500260902618c33f0686096412982431ae5148e61f81d983960cfc1a0834303b2081c10c81fd03fe34946958d491a86010400984f109e6148c1a882491a26153c1c58d2f07060e8c3fd87ad1b1a1ffa0eccc3103b2381c6958e431b020e2c7174d81807251f46c0825323f61d3c3a6874b0e4a1e9c40a871106c20e5471c8e5b0b6e369272dc3f128fa36042a781a106821b741a185410a8e15e429186470d0608140208059024a133c22a84af08da10ba0ecc1d91a4a350c1c58d2f0a520d4c0e5947d1a26153c2e987430b9a36362ec8d3306820d0c1ca83991a72321c2088c2d88da01c41f68385002a13c410245d3a8fa344c2a7802d0a52011c1a981cb0f661c943d387fb06da01641b083a3083e04941f8839528da34e423684cf1a6611542ec86470e8e2024a224335805a0e641c58d8c83b314a4023835303961b5c37081a5066a066c01581d9185a388c72d85d30e921d3c3a58d7b0e1a1c94388947d06da015c2a083b51c1a107c05785af0a9a1d1c1e585cd0bb2110c2678e1309020f9a72dd1fb059233a412e816f194507660158529008e0d4c0ec88370f421ea43d1870d0e4e1d4438887fb00b2015c8fd85410a8606b404980830de215d42c88cad85461cd20ecc02b195a07641cc838b1b1a47ec164825319ae05bc6474d8d8a52011c3a4874f0e961c3439287110ff6016402b8541035a024c2db85b125e907661f8802b0a52011c6c68e5b0e1a0db420f81d90e9e1d2c392871100b2150c092864708aa133c740840107e634149b78e6e83b307641648cc302de341272dc02b0a52011c1a0871f101201642a181250c8e0c346ff4cad995a51f472d838d1a1e330aa3ec33f0686159403d8248995b0e641c5947d00de01ec656547d867e0d0c1204d538b6e1502618c33f066a0d0c7148e491862352474c83510072174c6c883990716332473080711aa5174e29480470396153c12991fb0e921d3c3a5870d0e8e1c9438887fb06da17642eb85d300b215042a1859128261bc43ee8804a8f74e3c2a15479a6b61502a3bc54f0e8d4c3e98787848e370524336871aa49349248fd5475843e37e2a39c7ad0e1d51c61208d76a8df090c6bb546d86820d0ca35c37f070251a6278946780260812a32c55924b9518e2948366a8c311b492e545f880a0d82a2ec78528b31cfc0965441867e0d046b5c0e10bd60b1a6b3c5590afd354640a85789a1f0cfc1a1944a99ab0cfc1a1935498875104a2c8cd51a1e516c62186d70d9e4a3428f8c8b82ea1ac2621cd5128b235ac37081a50d9e064c645825b188603146b385cb016616dc4fb545b867e0ccaa2cc33f06663354a2a8d0ea8af17841605455a8a2064c0cd94538d5e05daa28c51d25195106a20833f19aa343c01f86d70d9e486428e81730d620ccaa20ccd51a1e35be01f81e49aaf0eec92f4d538aca092266ad4411aa60b2466a8d57059635bca27c341027a513632e830ca89701bc12054498c8e0c32a23c529008e0db2a22c5291f91510e06b8100a8830cfc1a082c12742178466a82cf1add50fe275800d03c150e6a1c830aa87b1aac199543b8bbe4ad2a1cc6cf06821b74330813d06114ed62c993b4a86f0ce43348800a86b1e043c954338df206cc1559328a86307440e7827ca85f0d6c4aa895b12be255ca16c3cf06e212348e6542b8e06172a2f2c5e90bc950a631782b505bd1a36334868c8e370a5c38d54278c2218647df536181324d82a12c6c90db2172aa11c62d02161092a10c7f90f224bbc0bc8468a75306d404993a90999507e0d893f3a7e604b2a0ec15b0cfe11fa94ec6ed2539506e04d809d00455066985834aa82f1bb424592eea3ef1b2c8fb8280a6f306d49bc54158c62043c1715413821618b421154118f061e32a07c78b100d50368a58f2f042a42c2a05c51906c14ff69fe940b21120854893540b8436086483653fd9de63c3410b8ed08f0f1334a0487870ff949ce9fe927316c1502608494078c5e0b8aa02d40504ba096c83b54059f1609647ab5403a8063e0412c8f4ca807097412d906ca8033e9c12b908aa7ff42c48a582571f994ff69398577184d4fee3c182dca7f318b49f888310ff21f74266817b08454fde2b9868ea7eb048421753f3a5d21332952c6672549) (q (ReplayFast.packedGroup 6 0x187c27c85df0bc232ec1f88cb5193634bc22c837f19614dde3d187110f521c9c3d0870d0a523764023854100ae164415181ad26ed51a620c9438a8af00e401b8c89190a515628e935ca88b51049b78cbb28720fc420c8361006e3212a20c4bd098250f62ac837ea87312ec25e86af095d4f0ea228caaa6df0e241cb8cb0a6cf1bb43475359a6b24d9a9a0c4970c964b149775309839e073411152f5896612542fd84c9259f4b1432552458dfe4912936c30105f907fe06f81fe9aa7086c6a94ecf809207aa422c62f10893aee75d82cb059a3ada75dcebb059e3b3a919c31f25453a6618f82469bdb15646f64e8d8ce611ea73ac55b0b0d39be2ad85829cc315641c14e5b8aca0e1271fc13f1c3b04e40d44e0382a612ba6ffc4af1be7054c2414ddd8a5601140f54dd98a52011c1b54dcf8a9e095411c4d9185ca080a6a1c52b279534e629485428eab1d543874cf985ca0b0a670c64327e93206018802b1d5930ce6198231190230cc6c8823119f231ac6704d338dea0d24682cc8f0c9533866a18ce099f305d469c8d331a0a33e26c8cc33046237141648ce8992f00640454c81992e0b246404d498cba4a12682c3951a09338667082cf1bb9350e16582c91a1534e668282c91bb134be0678d2e9a670b241ca8dce9a5f17641ee4d1b8a36188a689c29703d533d632e862099af197430f4ccf8dea192c664c34b191f1e744194c878dea0d2a619c2311a363494643833f066605bc0ba8ccf191e350c3558c32991f0e5469c4c33859a35225c1c4e909f2186a22bc45907b908c611884571706321a5dfc7a506c12e0ea20833f06820d0c15f93a10582006427c85e10492344c1998d331a4a333c1fd86d7067e1b8c367834302ea484469c841d0d6251946978459177e2e0c1178b4a88af0cfc1a08de1058213ac22b928d1991115e19f8341058213ac6bc8457251a320222bc33f06820afc16084eb09f20d0c00c82490b9a335c22b8c33251a328a619c405251a0d440ec81c7191e153c6198cbd106e14ac93c4cd799ae330c19f83412785335e6bc8c5a993b486c0f54c5b867e515419944578462115c28a850f1a4a328ca288e2288af08c46c885111bc2352466494511d3108c615982310a32145c62d423188ae35e464e823119ae37846644cd7993a35e422b8231059e3202118c231059e37847494c2d8026022a118c33f06820b04a208cf51bc2342c1fc8cdb09f230b466b803903b2082412582309bdb1abc2c34de7808a078a6f0c33f0682515a6c8c2b318b535e619f8341274130b619f83431859115e19f834127423274a20833f0682115c67a8d7907f2515c6854d7980720cfc1a08343057e0b0400c84f90492335c1b087a90ea21fbc66d4457993a00e40ec852b28820cfc1a08343059e0afc16080c70032173427c85e1049233246c88e7507f6115c3f78dbc88af0d440ec81c70e921f343a383dd0a9e154c22b8e9928ca398264ec2b3067e0d049d08c5b059e33a2638c25d23f5319602b92a70a81313e143930898870a2414f8b7a987f14a42a04c318bbe4aaa291c03904634d048fd41e3805a0d84936805683b3310c0f181d883ff103495541fd8f661d0a0f1c52303c607f410f8de103fa087c1038341068608c4627802d1862379c0ff804700ae02bc0458013040a139c90c4c31805a07f410f8207007a07fe6f38d9b193a011c61f41fd86820d0c0fe800906820d0c96781fe846308c401680371872488462742318e4e20447248c651cb6081c10f82311bce30c429485410b5e16142c186a90ab237cc1c48dec8e8b0814004921884631c9c3d48361251a20441a8833f034a064c1a180c51c06313c6f38d791b36327429494450392093405985f313d22794118874498cb0d041a184e70a3a07fc103821f186337fc6f385291861148e0f18e1d18e200b49198e8d18ca1c9c73787a90a3e0d8474983ff0732148a632ce3f18e2011c01686cf06821b741a18e6f09ce147c0ff8207043e0164330812518c948ce28e8e6e9d0f13c42c34e6fa8ea396e1a0834303fa00240f04e49867e0d041a1824328d209020f1c1e31c3a1444746851518d63a4a0f1c1cf06820d0c28581e3043e37820ecc1d91c9214342858d249c93387428c8d3e83b307646214e4387862cca71cca9b05262a82717c4cf0795381e28d861b1bf313e42bf4dcb82164fc46e1d23302593696155829716e536362d785409a57156492f4d1f8a361aa430d433588da0f9a0ecc33503b131961a0830d1bf131160238058987f02cc02b45d389f2187219ac33f18ca0cd4622943d1c510cd663283410ba634ac68d8d1f187e00b40238c6b1a9217441668ccf066a081ca2d86830d5e34e41ff83610f521e94393881700b2182c6bbc125289131d62ef80d7082a4aaa2e9c33f0ba631d4164943d1aed36060048015020135de685817302de3a1c1cb8cc898eb31946ee8c6b867e50f22e9c03918ca17bc16582cf1b86372c6ea8ce1066a081c6cb85d30e9e1d2c3d3871106c2180ca2245d38fde33546bb4335868250e20ecc1d918ca311419a8d3f0596375219acc650bde0d0419a8d2b1a86346c2e882cd1a3e333c61f85d3040e50e219acc6506820d0c16580391b96376419a81fd040e31d48fd82591b2d311669287fb859637122e9c52903960d441c58d2f28fa344c2a785d30e85) (ReplayFast.packedGroup 6 0x39fc66c87ef19bd33ce25e946519e60d841c483f11e4a33f26ebcd0d1bae12f411c8c8528d23424a328cf306aa1ad46e78cd30a1a0714a4e8ced007250e427484eb295a0d843d0948d0e8d52b61f883f9256233daa1cccd3007234346eb84bd28ca33cc28694ad06c20e241f8943919f952b625e946519e60d5428681c5293a1e843d187470e22154c66c8e7f8a1a52742ad8e7f1b1a160aa46c55319b201bc12382cb063e3392a34c239190a12f42609469071633b2a3bc4bd098201c41c35469a4d233ca9c7d38f0a81373e36a8dcf28d2514468454698daa33b436a84c11b9e12f4934838b19e5375e25f84bd0b9e174467b936f19c91b5636a81711b9f1b5411c81731909326e64d8ca69737072428394768dab1b543668dcf1bae52346eb8dcf04722e6c6b7946902de3332a34ce970d0a05bc6634e9782de32ea739c2c3065d2e6e6eb8dcf1735308e09692f906912e6e36f86cd0b961ad45cd8d9d184616dc7004c239bee12ec25e8c230912309a5cdc03f03ca1b7c0d3922126ba0774140850509d213ac10394691ce63a146d98e8b1aca386c6378e690b6e01141fc8b6917360a240f14e73834e1b7c14084bb097a13041bf8e97295a39cc24492729ce7397c22c8e72a95b2d7c611828b17253a5e6d5838f1b75375e6e78239097a13046428d0919fa49a41c78cf29b9f08e4a2a945119091ca6206944484733a5ca2082390e520e646764d7588225112394c6b504723a5ca5684130a0e362c25d84bd09820e646bf94991c2e072403082550a9e10641ab8dcf0e52204c2578c590d06009c2bc945701091cb63018c1284733a5c68482391a8e12f4260837f09d24d7211cce970d6a52bc6ba872d1a12363c11c8dd71ce5363e2948e46847352c46c58d8f0a1a071425e84c1047215241bf54b19b16363c0188749248631e211cc3570eba1d1c11c85d90b9e0c546ed8e591d391cb639683991b45373e2a7875d0e8e373c2ec85cf062a372472c8e2c9aeb3a5c6c5872d1ae9363e12e82511b1d52bea208e968e5b3a5ca20872d1d2d52b61cc839b1c351cb636f86cd0b961ad4a51874f0e5a095c01884bb097a13041c0805d010a52ae05783caa94700c42868257042e47ea74bd4a302e63a5a736ce6d0f4552a62958045042607aa921c50d2485529e2ad82468827104c9e154a58a5234b2a51ccf3071a33b2a4ec52919e13a5e74b8397293952862948e32a93f086c6d747cb8f960ea2a2cc50b0432150a3bfd4590efd52761c88e10a93314a47055469897e12f4a345487a90e39a2a42c4bb0982078c2a09457815e16bc1e54e979d2e395297bc5291c793a5e1c68e1a9d234bdc2e04e7f842e337a697c4591a5d39b6388853c9cb31784710c0d50589297e28d86ab1ce91ad635a8a5f082e515a6fec6ad095d297e35a8a5f024a12ec25f84550cba37f2681c683095d3306024852f06d51ad674b8e21290a1ad472c8e9107120e3473f8cc102e239b46815495a58a193aa45c419095d522608581b10dda2a2e97592ee94bf2a2c72c8a5f07163882a43c40f27853a1e2738e869cdb0b3ca434a5f94be3a4473694391cfd515e7368e7e9e4b12ec25e94569cdb2a2c72c83891c41297e2258a5e9b6f1aa420b8db69baf12fc25e84c107020dfc00c84f907dd2a2e25e84c1151649a46604db7897612f42574d8b897a130403d8565070d35062f082c495172a2ca208e9095170e647104a5f897a297c25d8a8b0d0612bc1f884190816105c6818e211cda3a5c01b85151533033454acf2501e52a2e5458e911c421ad6a42838b1cb1025e35a92ee812b025404b870a952320b43274a8b897a1304a208e5915222a541b88a8a95231abc52fc4bb097a39fca458a991cfe297c54894891b6e3a44a4a816f1a06523c6a082530592362c18f8dd6a92b06540ce8cc102ee09746b78d409b6f2a44a4494951a8252646db549ba69e1a22a4cc257049633046c5816f063e340c1648dd6a92b06540ce9493a8aa5252a44cdb729263a44a448d8b049a092ca438cc0a927096412d8d411982523e28f928ca913146c2ad8247001601bc90c8cc104ae3502548ce7f1d2e2a44681816f1982523c3428e9128aa3504a449492a92f0c7c19954939cfe523c52fc4bb097a297c2458a60a91f39fc25d84bd29162a6654a848915312a460ca8e7f2916067407281771d2e100c16782cd1a82375ca2894911d221a1420e8a90a9171b543668195033a522ca478d4129261ac4a4ad45102ed524ea478d411cfe1aac28f8e91251a0e6c660548f9cfe524c355948f1d21524ea458d03059e3a5aa48c4bf097a4dbaa47c3951c4152366b786b0a91705bc6608e7f072e3882a44c2571b6d521ea288d40a6bf02649af5485897a1304934944119820e647485483a58a1312a40c72b0e4551fe97b85c2a81f19b4a0793a4a8fb1fe43c082e302f61332a3ac6f9068d51c69a7868aa6ef1ea43939376a8df13e42c35377a6ee3112a36c26b03d551a606b83ee9937326c66054578d5212ba9e1c4bf097a4f0aa22c5df25614f0e06b83e8a6df0d6c9374c9b9936081c98c8c89042e325264dd4570a165114a2087a10f521e8c9b7921b0f9a1c9c3888cbb278651a43238ca1190a326c666946d059e3222a36c51d03be087c64a8c37191a14ac0228d138a82344c02b4c9b897a13043559287250a)))) (q (q (ReplayFast.packedGroup 6 0x30dc1b087a90f461c9c3888736824f023c11c80e7024e314c029850b047200bc1b087a30e22150c2a086f10c8e1e8438680e50bde011c6ec81a306da078c2c892b327e2024c20b88311bee1f241c883a8824f023c029850b047200bc07383610f461c442a185410de21ea439387a10f9a1c3427080cd0bde12c43ef8c2b1882011c6ec8c4506da078c2c88127025210849f88093105220cc3a0880108c617541ee47df8c920e1a39bc0530a86191c0728195033a311409292b3082e05da270c0f3011e142c39485ef00a632d411c802f01ce0d843d087a90f461c34393871109c2150c2a086f118d2011c622836d0db7504c9f887d710511386394949f18d103ce04780f309c200dc07387290db631a428583610f461c4402980470436521236dc7291b5d138666c8c8481e703cc2708c851a12337c70044e189c203cc39b87df0db6351a3efc4e10fbe2a546db8d3c952b12f4a3283891a611f7e07984e11bae1cde01b850b01ce0d843d1871100fa014c2a185410c8e16bc39b808f00a6142c01b80e706c21e8c38885430a821bc43d487511a8e47ec9bb8c788e6f146c94386ab1bf11b6e10b8dba89c303cc1c3803d09c2514470044e18a3e1b6a079c38709c203cc28f803d0db7087c0f040f389c2337c6428037011e142c07383610f461c443d487370f421f34066865d070e0d4c029928501e6049436d8541040e0c3c17286e31a7a347469781cb0bb234c43a3854928ed1b8e10b82c91b311b6e2db83951b65138627085b59b3a086c62944e18a16014c2708dcf01ce1b6a270c08f0a16014c2da84e1190a1b6e01b83610f461c442a085b71b39138636d839509c11b6e20d850b00a600e41b087a90f461c9c3a8871123f6150c12c8647256604946228c488b6b039c1f98c8502e637da270c1731a790e1e1c38239190a05bc646438781ce3574270850b06c216d43d4873701e60e1c6b887df024a4acc32e8d58870f039c6ae84e10a160d843d087cd0db6358c2da85cf07ba0b3c3718d11070e358422c8d650d5e0e2c6b646e39aba1f7c371438781ce023c6ae84e10a160d843d0835300a612f42608d8b1a9e07245cd87471ada152428e838700164862371c4bb097a130425786e31ac91f7e0738d5d09c2142c1b087a30e22014c3ef8d65082e35c454a8d6d059e344498c86af040e36342c24a958db6358c0738d5d09c2142c1b087a10fbe359420b8d710b9e2a541c58d60952b023c1a980531b1651046a78b9b1ad91f7e6ae84bd09821b8e1c48d61288249a46b6839b19191b6e25f84bd06b649bc6aa86e3288a1b6a371c4bf097a0d6c9378d55081a1b6e1668d708b6b12fc25e80cd0196358c9b78d5489c300dc01c8dcf1a21017e17286e3034e017a073c08f01ce138407785b507e2511420083fb1cd235246f845b587e2511401a850d1c2e31641fb82192552386c323928489c3039c27082cf1c59138607380e5097e12f420292c106b649bc27040e78b6a1b6c0738d29080a3532073c3f101ca12fc25e80e7152a101496087df1ae12a561f884bf097a357470b87df843e0fa4a1f92b081cf0fc407280e68db716d41f894451a6e358c6f886498a3e087c0ef45b587f60fdc1fe8e2d1c3635246f245258a3e33d2271cd4d09c30b246ef44df8f661d3a073c6cd097612fc36d81a30cc21152047c08f0a16382a047ce0b06a2137c1f88c5f106e1e8c388808f1a5a014c6af80e71bd5137e0478d2d1b9e137ca568e0a89bf382c1a88c5f106e1e8c3888053097612fc26f84550c8e3f2410d8da689bf0d4462f88370f461c446af808f1a5a373c07280530346039e10f931901cd023e0478e4d1b4e317c029845b1c8e0b3c684445b805614346a9825910221d44921408f811e321466f8dea811f023c71b845b07f6382a22dc45b0592373222dcc5f1bd619740478e3706ae143402985e11c1620dc3d18711250e039e6d38d531c8d023e04787291c99023e25f84bd06b649bc1658dcc80c70b94185405f863e09fa029c52918be14a40298239190a05bc65540538a52018c7269499005a135c20282cd06c21ea439b8dcd292238dc02980cd01e5014e29480631c9a0b346e694911c6e526401684d7080a0d843d087cd09be039c1ee81290a5252640318e4d080a0b3ca5280e700be30bc09384b10a4e137c01684d706c21e843e682cd1b9a524471b83db084a1f7c3a087db0f461c4429284e109c6051c23084630e165284401944100a619246c785b50a8d017e01684d706c21e8429484e109c6010c385808f00be078c6558207251d018ea578529293200b4617852709ae137c27084e30962337ca4e94b107e2105c206836125ee38dc3d080cd0f9a0f6c1ee845908b652846c58a950252049c21287df0e82010c38580631b052a5629494b1081a38dc1f894af19be52740669499005a135c54a54b18a5252bc66f949d0cba526401684d7097612fca2284551c6e04941fd8a98a95f14a46f554ad880a0fec72694451c6d523614093d4a8d3011402c81eb2873486c38f53c389f213ac2c34f25808a150c3a981ea9d3301bc74c4e7f80de091266cccd91be2337e32e8cde9baf085c10c8c489a13321411c816f193533ce39387b499bf04f420d92b299b310549e14c859b9e08e435a8c8519a651a46848dd70a1a33b401c8cf30f461c443d487510a36) (q (ReplayFast.packedGroup 6 0x2c7c531810908922d3c30380ef16d230ac358873d099e1e5c3cf8b6096432c8471784e909ce530428f8e2f09d613a4273928f04524bdca64c6d30d965322a65cb37054e2abaa61cf0f01663e9aa52c5ab079538be28f86d90d9619845ac85ab2996501427594c303de09d413c8e2f2949533e59b94cd855627e2a52c6e10da61b7c2ea83332972054419782c324a64f6c20e94a52331532e28f928f09d608a436986cb16b253260f78c8b16bf09d436986df0d961b64199815102d22d7c42554c7852e2c42a56c4a90795527e5a985fd16a12c86a4f821f0a3e13a42738b21295a5304a61c6d30d962d6413485ab2942531415589f90bfa180ca5c94c313dd53165ac85ab0da61b2c59b85fd0c0652e459694c38d62129c1e554ada93e087c27484e7295a530697b94bf813e4842a56c51f0d961b4c5ac82690b565284a5694b90d624ee625583ca9643527c0ed821f09d2139c59093b9297a4bdaa5dc333010e52eaa5ec4ed09d21b7c9cb809f0c9201bca5dc16f02ea05a49b692150b120c329dcc51f297605d4a5993b90bfa27e29dcc2ab0bfa4ee2a59c51f09d247048f6838924de4772590d49f0a3e13a427386d30d960c0c59085ad16b2322c27584e90dc21b4c199815102d230bc043824516bf4b7c1974b5996b20a5c14a89ea96b32c1415589e49643147ca4f83070606076c10f82070b7613a413485ab296652ec9cb809f0c9201bc1928175015e147c27684e90da61b7c2ea8b39168e2c845328169021206bc9b6926f0692047c240879716b22d7c39e87830c620dc409882e3256646aaa5dc6d30d96322ca5ccb39296f0aac4fd54b38a0a147ca4f8207043e191c1348f250b56076c27684eb09d21b8436986df0d060ccc0b7817502a205a4a56809f010e06a4937811f090252cca5ac0df07dd52ce20e860716962ceca58c491295f0dc48eb54ad88925296a5182ab0c0e27baa51c60716593c968718f330a563c92a4fc51f09ce485c94781dd0012527a94cc21b253152868e090e31fa23ccc10880b32565527e2dd9405293e0a541538a9b013e03140d581c106924c44555549f9542086c7998ec525323c0e1668d911e055276a4a84cc9b1b07bc6c6549989d2139c370818d018a30bc04f85aca14749bc1c590a2a90b18bc3275477a8ee424c1c7908ea8ef0e2c1ca90a0a87f0334385543b853e0a6c56b5405a80a27ac15389caa80b0aa41558aa0a7ff4b1426653f7880a078a9e8cb35274715c459c5397813e09ea9bac7f7103a16f29b5cbef0bfa2fb29b1c2a105162df29abcafb05422b6299cc2750b594cae995908f07263d3a995c39907163d4a994c06f011547de3c091f6a617181c3018b6aa5ef0eec2d6418d831a066406252438776490a97ad1c123ba0e347e852df81b20b0a959c02d25630114a54943900ad4a96556927f8aee2bf2937c3ad24bd49b60859344a4c711245a7524584d209d440f9066a48709a42d6504989d2139c8245217807e0772908c1bb018947e61528b34a3ef20a43254d13808a1e843d487a324361c9c3888d12a09309d410080130489213613a82428e530d4442641ff8e5207fa80cc4b727a140560d8936a9f9306cc9944cb5836632d2258c4870961391e37492f49aa7141c6a94e3789164a926fcc04d23f137c6a0293fe9bd71bac9fb4dd78dda4e8a6e6c1b32655132e0da84ca98e300c463840e787ee039a6ddc50b25c936de19f92449b5f0aac93f4da7814e47da6cec09926c536660a493389b2b06cc9ab44c9896613226b0c2551ac1363e01592429a87084c6a14d8d822a49b2640c039190120de1a88836903f072440f46d581ca1b5220ac415287535a625e9210870f0e1c6b44d83812606cc413930b016d35b61998d6382a20cba6b0c0610a9e08da6afc46d070935562518d549abb18bc1704d5980de01ac9134d5587c2353e0a9847e9a8f1b6436985ed2591337e0cb818f02ed336604983a6996b0a4c1a29263105d32ae0dd809d035132561ff84052091323629581ea9913322416582c92075322680a82cf22c131e663c9171059e406263cc2cb05924142629d1a305964552624d2af0406044c96e4c378bca0b12617c4c1014206a22c4c1970b1130ae0d7812c9147043c31882b508464b7c9ca48a19142228c2814a95856a0b4a3efc56500f612941c247378b46140a265c2970122485c2654589837605dc2c4808724251b8e2b986eb0b8111ce03c84730709192603782468bab1b2c36986b08b6b06e499e8089010e13869098140896320f49bd84c688c70a8415589f488b71bcc9f844579cca362c6ca4421843e4c620d1c6f303624dd4a094127859e0b3468e40e7819a115a03fc82d0c95017e02f80e71c4e342402f80e71c4e146c03f8d290d560b246f28dc90cba03ce2f0861c81cf017c03f8d2900a6316422d8da280ff017c1c386491bc9017e1c3807f040e039c02f8cdf190a4e043718d190436310202fc5e105ca0b0c160801500bd039e2da807f81e6142c093803900fe328411c80e706c21ea43a894a31b3901fe093803901e6142c32e8cdf190a039c1b087a90ea20b2403f8c3718e231349cb8c7880ff049c01c850b011e337c64280e706c21ea43a880530f461c442a091fb0f42138406681c501e60d4c02381e30e160a8c03f8c94824f03cc047850b024e32246e780e7006e) (ReplayFast.packedGroup 6 0x16b41df949d16c12a4637a81b306922a443cb4b2196ce2c8459a50e19e622d82590c6f5035e0d243cb882d1641203636986cb10193cc60d792a69643537c3284b1ba51e53623bac77506062c7c58d830714c52c6e0d79311021206bc222843b169e2d5c077863118561ce439d873d0fae1dec3cb842305ae209c1fa83cf07f22da45ae849d236d1dd65908aac816b02d43ba80b70a3e2c6c870885109d2139c8be8f310b5a0eb41c59186a1c34a3ca5f82d09e6313aca6482289e53291c1538a5899172c541538a9c9637147c36c86cb0cc2533ca6d919690a345f41cc8fa48eb31b8436f82c305820c8406c81a88b73180c0778dca816b1dd405b93f703b6087c2dc851f09d2139c05a8f190eb221443238b1b052a322ca5e85ad29d60efc0d794c496374e8c64548518b7213a48708303060e539414a94e7035e0d249538797163621423accf311e321d64a6d94ce99170e6475847599e6211248b7840507fe3b0c0b98f28816b1dd405b93f703b6087c2dc851f0eb2191c05a8c8b29aa0a546f394eb89d2139c2d68a5506022c041df862f161a52760db949ca9ab29640df93a32931322e05a851f0eea02dc9fb821f03b61d6432384e909ce539414a81af191652fc2d683bf298b4a9c58640b58a3e1dd405b93f70eb216e4a6280b5055626fc15594d5036e11444fa40b593d6296405a8301162a18bca7554ef833e484ca76c06f04f553ae32788310ff21334a74c45116655316a6281af29ab0d243cb882d05564a9c328864f13ea180c316916f086227c2a62c64713d602cca6a94c51f9d53560b794d529b64142a6ac0ef22de10cc2218175165e2ccc20e83cd03451d669fb81db043e16e427494d521c20c1c3ac8a59052a539e52a939729ce1924a6954e7866215c453250e1966e0a545888de7a97a52fa3acc21f040e147c18194e5035e0d2495387970e7a1e0c58d875902592c6e0858109163610ec58e475981de1d641668de7088a10ec58c93951691379e58e8b4d272a10d45aa4759815e147c28287591bce4382a72d4d3274705d42ea93a2a9ab533c181830729aa537652c82ab137d5356a6a89eb13ce06bc9538349021227d43cb84450e7a27bc077812ca9ab0aac05a8b150212113c2248b33165a52ce26680ef25d53e5e7e78f43059a3e5a9fbd28f29a65012168c2d1052a0a9c54d42d195420a4458240b78eea16dc05b93f70a3e16dc36c86cb0cc22d9c11481e70b6e0b4459a8a6308a219922a5c6f5066e16dc47c88fd0b160a4c0d98b0f069216ac0f7879b0f262d0c58f87c9097218bc2a5880085a32cd436986cb0dea06bc1a487970f361df43c1882d0ff2502458f94b305a20acc9f8923716ad2c869478b20a94310cc5ab48158a561502406c6030bfa2d3c2538b6886db110c5a740b78eea53740ed821f0b6e13a42738b3524c62d9c1b68a6306022c7c31780b7037e5264a5e85ad077e19965b085f5836e4a9a05bc6f5066e16dc47c88fd0a0a162c4fb829303662c3c1a485ab0f361e4c5a187330f9212e4400854b012602dc2a6c3930751152e2a580930b6e0eac2948d53101220343a388150cca15e21b6c7750b6e147ca6e8b3524c6076c10f84e909ce06bc1b68c8b297e52842d6436d8b6e147ca6e926316ce1bd40d783490f361f243cb882d0a0a1b4c365858b13ee0a4c58785ab16860db4a6a80931e3a0e2c1d4436d812616dc47c88fd00a20ea41d5854d0a52354c404870d0e8e0db42fa93f0a4c70c0c1838b1f14c604242278b610f3e1e5c39e8c2b01de498aa71c1af254e53862278b60a9bb16dc9fbcaad251e4fdaa6ccaad166a0c4c15289f729af06fca4c53f7966a2c8615289f7293206aca6e47758eea2c848ca521f8eba207a590cb21040e087c86f8f2f008a535ca6c80af243e2d9c18393f714c62cd4a4c81af29bb0704988521f8a3e47bc90f850529b953665908f2f0a3e47bc4fb80b31f9a537ca6c8b66a9bf1b4c36594d4a9b30c1c2248a6302de2d3c077904ea9af535ca6994d716424fde797821f21be011428f91ef243e02bc103850502de4fdc82754d796423cbc10f90df008a147c90f850529ae3f34059820723de27aca6c94cf29bb180c0f154d98df2081c181830713ce26fc08481af06921e5c39e93f71855535e8f786d30d96535ca6c94cea9b71b4c36594d98c0617f48b78e2f2971535e8f7816f209e1014224916f93de0aac5964b218a3e47bc273921703ba4a3c82780091f9a3cbc05994d31396083c16690df1b2245ba3bacb210eea147c36c86cb0cc22d9c369919929ab17f43018b69169e38be25686b08eeb2c84717877529a706eca4c54bb8f3e12149815499a9323c0e0cf80c48eeb2c8471784e70a3e3c0c0ed821f0eea322e27684e909ce1b4c36f86cb297a16b40508c8b29751dd659a84e70a3e3c0c1038647060e298c0d78774a9a34b4ca60d25b0f3d1dd63ba94a1877e4c465b092a78df64c443cf4775815e13a428284e70b5a09a415887751022151a792d2a700ad38be59a8e2f16ce27dc273851f1e06087c36986cb052606cc37a83490f361fe479294a1296717f430184cd16d22d3c5b084a7894e1ac2792ce2f16ce147c0ba85d5296617f45b44f03a42e2ab40ee8211043600247998ee71e063b12717cb350a3e1b2c32389f70a0a1b4c14982a5155a087c18183071e4a))) (q (ReplayFast.packedGroup 6 0x535c2bb8bef0a421ab4a3b53078da61b2c56b8af50f3e1bec0db879b0ff24bbc2428493092e2b949838afc8b7716ec84e853f016a13a427394e325ed53962908d4928ef51dc8529097071242b2a71c5ab078a53547659049245214846a4947729af4a6485854d595ae52f62fa8af49d973b2c10d94d521613b66a718ad7050e2aea764cec904223b629d6c65d06254a2e02694bc8b7714fc05a909d015e148432e829d0542535c2ba807d1db614142908d49251616ea84ec53f016a4274290865d29ca08949d68c43144207bc2fa830d08a228f29d6d4e5044a148432e909d053e310c0f7830d08a2112c9d654e5a876427615082a305160a744e98a01044a148432e92850a0a09d476594e700fa05bca7285bb853a42c484b909d215a3f8c2dd802d08024ddc6dd54e79be216dc833d067049a3d62a72c5b729ab093c8324f49814653b23a9c52b29521d4c2a04ecb9db6093c7654edd84b6093c7a44de79d763b72568c45106191dd637a872d835e4a9a29fc72d15a213a4273853f077616b46f3928f29a914fe1e2851f09d613a428284e70dc21b4c36f864708a610f422483bb0b5a09a404f8775040e087c9cb80eb245206eca4c81a902de19240818175066212041f3853f29bf2f4c9d5c5f5181514fe9d585f5152e49cc29f80ef20954eae5f38a7f17b62fbca7280ef29111dd694794d28e5b2b4439694e6894f1b4c36584a68e5b0edc28f80b5099e13542278451088617543ba8a43145a291439694de8eeb147c2ea84e909ce16b405a84ed0eea087c0ed93aaa9bf15dca6f477fa9b203bc3bf53ab81d60c349d583328eeb0774947800b07061dd2a73c0b515a20f2c2d58c42a59f17f4967407f8fea18b42fe807ea59f4b3c26653ad97da2f9c5e981b50de6180c26687f50efa20b4a6c845b14fe10fc5ed4c098bea2882396c5fd0e591dd60418fac8e2718bc723414b853e2f9c5e38bed036a024c37983ab274e1332075c1990eea09ea064c5fd0dd2024c25c81ad0c9620c4414873f0f92062ca1b8801025a04c41d480c900ce199c075805102961c4a505cc0913be0a145054c0985120a6c55d473b86420b1229fd4e5035e14fc6098491181114fe0778feb025a40d4295873b0a7e1dec40482d724360ffca548ebea7574eac0cf93aca7571b8436f86d903524eac17f54e597a62f842478bee972b2f9c1438b94a56306c49584c43988628841438a0aa56318bc08486f32561538e14c828516f550eea1d884713bd537e24c91eca56313343fa8b298e7a1e0c4168b28a3cf00a49584b299aba04b4166864a95a302d48f38ad1043e147ca6f83c5053a0a2c15182a10da61b2c5118b29248a2892a6fc0b523ce2b4414582a3054213a427394df1bce4bdaa6fd4a51401479e568821f05460a8427484e706060c1c227843d089252cc97b82a1054652cc28f84eb09d21b4c2d59397045a48a40dd949900fa05bc324815f02ea0cc424083e729be2a0c53c8a7714f615cc30383cf23cd537ea6f8bd117d649cc07784992095537e37b81b1099a1fcc3b1857504c952ce4e18a11143e52cc50c4b298ae617f45948f3321c64acc8e04de783b6087c6f35035a06a325482854db81de2862568c29d05460a849478ad129ad5366077860305ad535e4e994d5a9ae0c4a568c44f087a11242298ad0a967042437b81b129652b4656a8ad1159e292437b81b12147042ca594b298ae617f48f740b5816a428c594822b27fa2ab2a62c6e90bfa192a927c31f05fd48e637981b10999387621c8b60965302d48518b35247213a427386e10b1608940f3924f16ce438418081ab0b5a2c3c1028cb5009a012c4fb81bf265e057c61741ab86022c7c11281e7166a1b8436986df04f209d459481ab036627dc997815f1c392ca63178b350dea0d243cb878305be50a41598d63165143860f38b3509d2139c2c58a63061a07bc2d68b0f196a27dc1df90e0a49f2cd41838a630a4217bc309861716d22d3c9f080ef0f2e1df416b5239a146493c59a8aad051a2c3c15289f7013e1b8436f8313061653640df81152471493e8518b35155a0a3458782a513ee02d49278305037e5264a6286130a4153160df809f09da13ac36f833316be50d69b6808929dd493e59a94e314c5428e05a90a316354876a1a8291055227920f5d21d03d51ece3ab87b3249d52f61758202a93b1974290543593960a5c54d5245899e1ac2851c0b5286a13a427390a3044a49141dd85ad03de52748588521212a1ab41ca90aaa48b428ca1a822509d2139c2db8edb077616b40f79245293952ee997830ca48b07bc04f8207015e13a42909097005a184c1868125265e016c92f871f214a1d74922549d89d62d7ca6950a3a86a13a4a4e90b1212a0e648518f56a93b1b4c36585b70b763b6c10d83c515422aac0db879f0f361fe49778485092e124c5589307154950d65ac9405044a07bc2d583cb27ef1144227830ca747296414a8a54a6232c8459b52a7a81250d41a44b21852a2c4258dd08b0b6e4222548c0291da5203641488330f021e74171817b06911dd61928077268502de1928246816b02d405b851f0da61b2c36c8b350eea19845b386f5232e17f44068b6916c21ac40db94ba8eeb02d405b8b350a3e1dd45b38b1b043e076c5908a6306022c7c3178b3516ce1bd427484e7152227dc0df9499297a) (q (ReplayFast.packedGroup 6 0x2bc10384e90a0a139c0158527a3f61d343b992430559138606e81a8863348047d38f9b07163e7a16fd43f0e910abe1c58eab24be3c2211ac4ef09da1382119cb3300630a5458640058056363c023924a8007162405a81d5000a154405a8589000a000c4fb80310b5601965878293166900c628280b50b12081c002800313ee075411281e709d2139c2d68b4304ea07bc58f803104d2019463880b30e921d2c3ae87111ac23bb461f8ee880cb02d42c48005000614140ea822503ce13a427385ad04d207bc59a820713ee2d0c13a8b1f006201947528f791b1e1d2c388854b0a8d00c604982690b1600c48fd87490e9a1d2c3ae87730e220abc11a80b31e5e08cc2a0806109ba08da11ac33b09723dec7e6881f0a82151c1d484dd0a4e1bd43e287c7046a1e0c362831905bd2b46a0481092765206609082fc9027075411247cba8122c5a2ebcc9d0e91000e0ea80030aa3483c62182750449000e0ea8b59045608940f780030ae252e45ac85ab0a42184c095c30d016311441e54031805600c4759400396b216ac2bc820704d20754112827503de48740f3822b0972071427485050b16320429091fb0e921d3c3ae87250162000c8808f7b07960e5c26791068007207c0018eb31e363c8c1e5839706fe127c79540038006016a058cb590b56162c058823301663dea058c2ab11ca15e4049875d067612e45ac82690a0a207c1d487c50f821f1c3c188190162533c378862f0b7a1b1416f85370aa2175c3a340b18af2024c5ac8269103e0ea43e2873d0556239419d84b9060e185ca6e916f01de04240d680b1025515e659582ab13d908ce77782751dcd00160028c430b5602d412582590b120754274822504ea497c0ba8233220900162c480b503aa001459a89f705262c3c2d583cb0a42089459a8293161e07bc11585790c262b422bcc225166a0a4c58781ef09d62d7a0a2cd510e9901962a78b0f0b562d0c04981d5044a07bc58f8b3503660cdc11582070a0a162ca778a63021201943ae8749102647ec2bc802b1b05019625c881f046e01943e5400583aa08942748b590b5609d40a285b7000a497c881838b21fd00160a285b7040e2d642d581d5044a07bc0f384e90a9e0f2c92f8451243a2d642d582690a0a162ca6e80051e42207c3ae874923f600e478c400582120cec5ac8269038a00ac8fd87490e9e1d74392881f046e395c00280b1000505165ac85ab03aa089413a84e9028a0f2c92f921fa20a133c119d107071244020a2c20716b216ac0ea822503de079c27483cb24be114490e8b590b5609a4282858b29ba08cc015814523f6476c90f874884671414791881f0eba1d248fd80391e350516084833b16b209a40e2802b1b1e1d243a7875d0e4a207c72e8003055623940584003903e042419d89eb13da015c0d78003008608cc3e583a9062e4fec3e240b1903e0aac0d6805101622cac3e58065000e05141194ecf8a5e3b3aa78c7c9075553be18381ab16cd539e0ba85d4a43b2c5415589e6a197476c7e6838d23791cee06e873a8b1347e42c494d2a13b53049774ed98b760b445564ec39ff60b248794589a3f20f142c44aa9899e12022c4d1f9155216ec04f85ab016a096427684e909ce1b8436986df0376021c04481f924be4874a75815f02ea05bc0d484810b1250ec761909d0412433a761c2a1053a2b545248adb1db22b4a75dc1d51d763b1c1648f04826704cc7614aa995520f148fc4aa9a9ce02d455491f929de2cd45b0828d161e53ac59a828d161e08245b4809f09da139c37086df0376021c044815f02ea06a40fc943b092e432aa77c217054e0b4459994eb29dd539e55491f929ce2cd4146921d161d53be59c86f70b1615c424b93478b7a4d1c41054ed8fc23662554d1f9016a2ab41e28aa905a253ae04f84ed09ce1b8436f81bb010e02240fc815f066206a4a1d934295532aac0ea8ab105a216ac5518aa1036e027c37c807d09da13ac27486e10da61b7c0dd80870112497c2b8849725de1fcc3de839f06e22aa42908153090606a424080db0822047c95554e785a2487604f84ed09ce1b8436f81bb010e057c044921d035207e4a778308a9cb0c24229830a83f31b8436f921526da06a49a1814d03f2008a780c43f16ad04ce1648f00825f04cc0bd812ea9c70acc16954058cba110c30f521d8da61b7c36586d92516212a505ca0b243a2ab44fb828f161d47e64239405155a47e44fb54d785420a8c50c54bba4fe323615082a314452c6e90d8c8c8a7f1e04a0a40b58a7e02d458d94bb0452534c62182751d973b2c7d3824d21f553267d4825b233152eea6988469d97096c1278f70963714fc05a8b1b045213ac27484e70456147ca6485ad0776310e62182a105460a2c5004b1b816a14fc9478847078a2c6c2dd85ab1d9550ee0268202a6af4d5c78682111dc14d5e10d820f2199427e9ab8299053a2fb2833c2a1053a15cc56d4edd9dba419a840c5771c6d3f6e84f8fdb059a4202983c071011549fe521829f17d9429693f90969eb3425c7ac838d214949fe12d8f4ea13b293c57e927f15ea2bc476cc1b11c6d282e50582a305160a744e64847a876211c15082a313a516ee76c82a105160a74559453fa13a14fc27484e70b760eec2d6822503de027c27485210cba539493794baa093056c1974ecba60e0a6476590492452) (ReplayFast.packedGroup 6 0x511c679ccf300ad379e75d8de69caf1a2435c864a9b07360c7a6824b1ee1360e12b824d20c1354616682cf210532262fe8b6497831ecc7674b598dda12549774a6b93920a7c53f4721889e2d9a387cc4316b110ee84a82151e3104ae02b87210e1d000e535812b23f2000c21d8584976f50d4324443b89de06ec21d48a38bea2aaa0abc48108f6055c955454b8112021c0fc443ba9d65262095ca6b00061474115822503ce07bc21d812b0a9620344518307089e10f42248bb715530a7c2fa8a3c914729ac001851d044a07bc21d812b0a9620340f3927f11460a7c554877508a22722554ca6b0b56152c1e548a3825610ec2a5927f14d6000c28e822503de20340f385ab178e28841e588a308a229fa451c09309720cec369858b021250240d687850f92062c1d4814306de0dc45548be0901b284c14f8ba88a9704ac53580030a3a08940f881ef03ce08ac27483c50a960c1c21e84490b0a2e945db81bb06625264937880d191217d460c8c0b1782228c60e4bb794fe2f9c5e98bdb021206c4077945d28292e965d485f517692e8e5f68a7f17ce2e863798b9e91470f3c45142dda5f230aa095c43b14d6000c28e822503de08ac15082a305ba04ac183844f089252ca095c00314d616ac28e822505ba07bc095822a973f06c43c342dd887629ac001851d044a07c40f7822b0a960c1c1e2843d0892161416e94d289631bdc26642dd854216ac0f384e90da61b7c36586d924be030c198880d1096322408184b105ba1e143fc8791173e2e845e8848d17bd2e8637b84cd0362122453d4b9f94e22f145dd8d9917bd29c637b84c485bb505416e82b5176d12c65388ba717422e8c5cf8ba5036212c264ecc791fc1322636986df0d961b64425848301b6048a568cc891fb5152e53580030a3a08940f8827904561b4c36f86cb0db2152c0df932f0272212c406c06d09de13b404492c68e5b2e9c5d08ba30c06124ca4193f08a97000c535851d093b089424e822a887729ac001851d0456152c21d8b3524c627dc59a81b30a3a08940f78b1f03ce08ac5b386f5093a0d243cb8783282a3c0224ec1ef061910ee2a58a6b0006147411281ef04ea079c11585ab243a127418394dd02121cb415586f9035e11244f780ef18561ce439e87810fea505426689f1087627d2396c109067615e425c81e70da627ac04981ad089245bc077812d0e721e0438b82dd02860acc15a832f1645127653580030a3a08940f7854b243a16ac0f394cf0de212741e5872d0e7d12762a594cf0de229ac001851d044a07bc90e85ab0af2079c4f583cb0b0a127439fc45129b91276049862f067612e4369858b035a0424a0487850f061f240c588030752050c232836f16621274240454b8a960f14332c6651669152e1e28a6b0006147411281ef03ce08ac2a58307087a112440685f5163a29845aa8b4d0212505407787850e7e30aa406cb33162a296459786f703624c3ca0a454b8a961be428e822503ce2b442258d5103ce17d458e862f169a180c406864a95a3354437c8ad1035e32726a8c5f516c532762fa92a71639152e28e822503ce08ac59986f716be04942a54b5f966629640d88a5916662c5459b86f70f0d2d16413934f276d29ae5a2875998862d642c4c06513ed0b4676c85bb05a22cd41468b0e816b296452a829514c50106535828b0542299a001c4ef016a0104001858916be09640ea8225049609d490781ef013e030c275875894d729fc1438a6a98e303ac0d447598eb205bc7614b5f89de000c5a2c4e909ce4bda3a6c0470a4f3c9461f41ab81a6048a020c4ef0006162405a81d509d2139c11580410a4e298c18383bb16ce06ac2d6452789de000c2c483c500822d8405a81d5045608940f381b10a4e0c0c59a8b1f0df60d243cb8783282a10f45ab452789de16240208125016a075411290e10455010627780b503aa000c2c4822b078a149c020874d060e2b462fa8a608e9b13bc0018589016a010429386f903aa08ac11281e7078a17d45308b63060210fc2258b1d16aa1d345a640438c0647da020c52709de02d40ea80030b1208ac11281e7078a010418180428f9712643474551892e2d4a021c1af0df20d243cb87830e7a17d458e810905ba0b2461540418a4e06bc14a84ef016a07540018589044a079c1e280410bea2d8c58681ef15a22c72020c4ef016a00ac00180af0b12081c28291fb0e9e1c9402b80470086149c14a81d5044a079c1e2858b00822d8c58685ab03de2d0458e940929e21e12020c4ef016a00ac00180af0b12081c28291fb0e9e1c9402b80470086010429381af0df2075411281e709ce162c2a882050b5613343fa87f10f061f041d587cb1689149e27780b503aa1624115852716be0c1c52c4b5f89de162400183c5016a07542938b33045608940f386f70a951dce325883128fa20a22a5c54b14b22cdc58a843f08962cbc596874da82a180c3c0882927e1152e1808a588a4f13bc05a81d5000616241158225078a02bc103854b06062ccc293850509ce00ac8fd874f0e9a1c943b98057055a010413482048a97152c29384ef0b12000c05a81d5044a152c2a881e7078a2d8c58e86f1281218bc3c287810e7e20a409782cf0c95149e2778589000602d4057820709d2141427386f7202a00d4293455189d2139c0f792f68a9713bc05a80030b12))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4a5aec5a116c2000c8fc8f2b11fe3efc59a8b4f08aa168467083e516ba121ca6850e19fc23ca415394cb16662cb429d81b109621fd441686030c99427608581a327e20ff49f94fe19556291c7a6cf3115413d26336814908cd3cae0e881cf272d1ace0d890690fea1f6c39e862d021610949f1812d06ca00a402b465188464e541e682b30bd9193632886b30c99219643288630a052e26316864e91c333841e691f68adb16842d282238b06000e00183c7000616842b68b89053e23841118451258d2e2600183c70446238400185a108a22af25b7c9f905262c4255ed0e113e915b600183c700061684111856d1e56185e963828916f115b647094e90447000c2d094f11e9a53c42b688e10006168411186fb036e0a1c30b85c71fc209c45ce909d090a124c2ea86191711185e00185a129e2088c143856d0da61b2c55e8271050a15f49214271836e1bec5b7422380060f1ca78856d11c2000c2cf85a10d96162c36c8f4929e60a245118a17060e026433085ef0a3e184c30b8223144a28640f386ed092a09c2a79cfe116f953c600183c729e13f8636586d9060e3f8433054f1a9e215b447080030b4253cc149845313f153ce2298b10a9e315b44708453166d53be37694f09e9b0a6c7a6534982a605da981c6691c7317ec345456d800616842b682071c723d361e38f4c8adb000c1e3856c9d9f04540b9814093fb39fc1228073265d15b64fe8ecf0ad9479e05681a884e313143f887f30ece2094138824f26cd3b3e144828711c2112c50c8ecb0c5a10fc50d4ecb8de6180ca774ec38de6125c9a4456d8bea000c2cf856d0de61b4c2c58b2b13d64ea41b7837123cd15b600189fd0de616bc282856d052606dc4fd8b6f892e4c0c413456d8de627ac59c8497036a4bbc3fa87f30ffa20b4412879d0ad927f600183c713f927fe379862f0c9620c441487f90f921e04266817d02f60eac76782e293fb000c2d08f4929e613a436986cb29ea15f44fe822b0a3e1ac40ba8ecb0662090a4fec0030b423d2447094f329ea15f437984b30b3e13a42c583010662090ca7b8b6f053e27fc4fe8ec3140d2dbe5b68b6f1d862ddaa7bc4e90da6129447285d524be147c76e54f58b424e1c5078a010f3e4d3c84153878de606d414f8b7f092e4e1c84154f3800616842fa8b04a9e3125c26254ef8c9620c43fc8493098953ae30185fd15cd534e24b94a38de617f4a5154b38de6180c24a94a3898a1fd43f9882d104a192ca4cc6b92541520e0398244a8fb2ccc5958b31036241a49d38d9c957f53445554285a8fa2afc143828515b52afe5bf8299157d51f65898ab1051a2ce2a2ec1b1092610147ed47c39b321f0c6ce543f8906065c2175435836204247ed468f8dda420c3478bd4a84320b44128e568d1f1264303868ea81f0dc43339409a76e50844215349a692420a72bc5fd1cad3b962fe930e8413085c1048ee4a7f7124424b8b5aa76720943e5538f8bfa483a470c8e1078e000a987c6e9092e06c4975d29d0d724d02907c6e9092e06c4780505b8436083c10a905a9ddf092c77747cb8dd217ec3e54edda41e3b72931c797069123864708f2b8786000a6ebc1b11c8e17ec35c8dd691c3238400192630b424b1c4e08f310362167c2d086d30d96285c500930f25d628949c790691446184c795538f8fe21f049b08d9d06de239450e52eb8dda15dc975530f836215a42be8a250dda4bae24b92ef0fe6209484193671446181c2248a18a58f287c953c287141127064e082871385498e4f589bf1e6227d27bdc6fb035e125c98193e091c3000c7bd859f0b421b4c36586d911c2498c14f828914ce2df45bc8b71035a4b1c5bf857d0c2619843588303090a11245b692a716e54b1e04981ad0da6162c3768577092e38dc9778b770fe21fcc0a987c1104a0ea4347836f0c0e12042518b72a4c723840018f7b0b3e168436986cb0db2438488181b5240244142be926305262cdc30986610d620c0c2428449162a2cb4953c10901de3f6a931c6d30d962c1458892438c261ac424294d0a40306d4376849725de1fd43f887fd0faa1f043ce93e1160a2cac6ce936116620dbc0a984810906128c1e68b2d294647de077840691c3000c2cf85a10da6162c470829f0512299c5bc8b71035a41a437993a90fe60dbc1b8882516ee420c4728b7e91c3000c7bd82070b3e16842d785050da6162c87081b50de641a43fa87f10fe61ff441687c1104a1e742b6910511c20a4c0488b2b075236741b791e796622396252931691c306d42d08349160915b637985fd104e479c325865111c223942b686290c564e3a8f3c6f30bfa125c32586b90d0d2c1e5958293160d441658982931671440e52a829314b1438659982931619370e6e1864a9d8718bc76150838de615dc2fe84970d1d41a637984cca0c3006400a80ac908b2d943748b41164e2c7425c8669056a04244224fe18a3e08aa7edd2eb098d3dee00185a11eb738e47a48f4d9e9a0a641428a009e9b27ac14689e49e9338e44e589cd050e274a71cce3905360a941478b049c7338e414f828915653cae3588485098d3c8609082fe9e034e1c9b34eed821e108a774cf4926853b9e084873d105a04c410d94849db3479c9f94ec38676503a75dd069049a3d6a6a8c6f315f5327610d8215193931e663c8c9d993a35448594ea5808e) (ReplayFast.packedGroup 6 0xb54988876f11fe2252345c66910721a2a52bc7e3100d23fe37880ef0c064fc46e58831035e06c43ee8b3328260f341e78b31093e353a44acb0b052a2cba3ebcb39052a2c4a16ac13105aa10e411942d58242111c05781310e1e081c988876f112a48dc15981b10dee13343fa882d0efa03bc301901527e6193416a81070fad2256098870f0ede4c44001862101de180c223820703621bdc05785af00061b64266901527e61fd4083877d105a19342db87d705aa0acc17f821f0e6e42d23ebc02b2496363a3b7cb09052a2cb239bc5550b051c3e2d782d08a7f169c39b4447826208862d7870e8263000c5ae8131088e0884224853e888b11145b0453f8b4222542d08b6711f623fc7df86d90ede298c6c68437166a2c7c4ff8b5684432d740988447000614fc1e285a10fae168459a8b610df610f40db822129f2133229fc5a102622d74223800311f623fc7df86d916ce14fc5ab8a5714c6363459a8b1f112a27fe0db89fe94af16845b38b4f16ae2254085862d03621bcc39c453f8b4204c429f843f14c514fe2d08131169e2d7422380030b4a16a436c853f112b0f145b0453f96ce1bcc0d882ad163e1136084862f0e71111e2d08131000623ec47f8fbf16ba1b6429f889514c6363459a8b1f086e2d5c2268b6714ae111c5b04a5793ee06cc4ffc6fb099a19443fa48958b421dbc2218b608edf16847f0453f8b4204c44fb8b4f0ede14fa422c6e90bf6192a405c83110521f243c083ab17820b8a3b7c5a102621144531844f0b4204c45b381ad08722d5c085862d166a1bd439c453f826214fc2d0876f0faf114c531476f826216844fb8b61036a2d3c3b78b57021603bc59a86fb27e51dbe098843d0a7f16845b089f716ce06d437984cd0ffa1e743cf8b3488c704842318ce0826304c4227853e8e7f0f8c6a7453f82620f1429f44a7a84e129a29fc1310e7e04c43eb82ab299e14fc4f8876f0c5a042c0d786f90e711f5e29f94cf165e18b408589eb035a1bc409887390edf110c8b74651905a19442f793f08e7303bc3018dc28a7f10e409844638bd60bfa110c09f03de0c0c110880b29e1050e1ad88ed19c2236a098cb5d0006050c59986f90262114ca5c8a61163a04240d785a90b4a327421e8b5508c604b40778b4d0c1e1dba231c63102121b4c36c87390e7a1e043eb879705c2108c9f082b3079a2d9430685ec8263050c599846316ba027c0988a6100062d8c36c8d8d163a10fc5aa932f0df2112c5a6928d0c0608949f881e70a7e20a2098c00316ba050c59986f908c604c45aa812508aa2d8c59981af024a0cdc2d585a90b4a327447b88f50b42162c36c85830af22c743b785df284e105c1868b65108a49cca0e93fb23211dbe32892628af3027c0f78225251a4864062800b031e4d0c15e82fe8263050c5b1814308662d3436c80030b5216945ae8b33055a2c7420f81af0df2081c2d085830262498a232c02d1d4904c63178109035e1be4155873d105a04b409894850c9600a42028ea50b6e4682156c1ef29d1050e5ae800316be050ca7d846508a616942d4889514ba52e452b81b709621fd43fe879d055a1942232c45314b10ab6306882714c9050e5af94fb0bea1b6400185ab0b5216942d08b5d0286119405786f7040e09a452c8b2b166e0ab45978d8d0ede2c5490d85830b1627fc2f786511e9a1fd426244659e56540c281414396ba16942d485ab00061b64a67857929ba53fc6c6921d0c5e1bdc0a182ab036e27c425887f5105a19442f7864a82870cec37b84b30da6162c4f58b2f036a024c9d4810f09620dbc3fa87f10fb6200438b8423028611941e68483166153ee5af843f29ef17d452c4b5f96be53dca7d80032a0206c437b84b129f31fd479595031f7e4fbc0d893f30bea53e458a55038bea239aa80d4f727de487400185a90b4a53fc0d884b10fea1bdc9f985f529f314042d285a9165e53e432854ff90ca0aaca7ec8e311ce140aa7dc43d16bd53e6473850301de183c59654f796ba52e60f7830304512d7e76c81b109621fd441694b916ba081c1348b5f2562487276cc5f5166d2c6e9f980450fea00a441680570c9e2c6c38f4b5f815e3cc45af4ddd82124fb45cf8ed929092d7e09286f7055a2c545af876f27da521490d8ddca9e34a3406254b996ba000ca7894b903de027c0dd80c529eb4a3411254b9a99e17d40d884b10fea20b437b8b2f0216068c9f8909d27e60f342f785fd22de0394a5c94f3895a1072a78cb5d03de16942d480030db253a609082ff19c24dc60e9835b0bd6140a921d371173d240e0f38224912b225444b8502920324044818502993b23d447b8502971332746f34b5d96ba11442d08b890cc947de2fa8b3497132d742258b889e9b121424b85d516711946318810f0da61b643ed87830ca12e2679482a716662cb437b8493087e2cbc53887f5105a114c5c494ca9e532aac552849329a22a825aec5a123f20f145ae8f291e9943862248b669e9b11242d08003155a0c4c0ef93fc9dcf06c48348ee70fe93ca67948b5d1e9a0a9c59981b10dee10cc59784b10fea20b45c48449166d2e2629d8b889e9b3ca47a68aaa96bb16845ae90a394c62d847f0cf3116692d765ae8fe11e520a9c5998b2d0dee06c421e90a3165d2d767f085a121c2298c5a78b6716c22cd437a81b116ba2c7c77387f50926)) (q (ReplayFast.packedGroup 6 0x118c5ed909d27e22f4c9b583e38e6e2d7a1bcc6f30b9a0a8415189c310e6285c43b81b120d21fd43f887db0efa20b43e083e3143618b408581a30d6642741bc43e38866048450c82ff0c0603bca714379884a4fc49f193f3019a1c7c1b183650c0200a43e680950e8e1c2c1ee8379075103a61f1800301d23cac7df85a110d601921f1c3e301d222a40018f2b1f7e02bc10385a104d2019445d85f512d522ee37982a1113a24b40d890690c5e04249f68b1b173d22a600180e91e563efc0f7801100064864112486b92e60a844db485da0d218b4a4a40e98b42019400180e910ba3efc45480650b4221aa454c9b70546223a435c86b12764ac4455486b854621b4958885e90bb2174435488d911a222414f8968911b0a84151887490d726d4151888c90bb217449c92b111512176151886b25622172074c5a10db203a47df886590ca25ac14f888a90cb0a84151887887c71684032800302563cac7df8131826225ac14c88ce82630a7415088ba825716848fc40e983a2073c0e993c680cf06c4376849525de1fcc41287f50efa03bc303936704b20b5a032c06708a60192033c0e900ce0f1c095813100ca113c55e412b80ce0f1c098806500ce167c36986cb0db22c1c23581b110ca04ac330860d07c61bb424a92ef0ffa1e749f0920113d504ae095806502620c0c58781091b962c52587c0ef0362124c7ed486580ce16742cd800310ca53f2095c067078e04aa47ec6ed092a3c0247cc7970f3d162621e93ee825704c47ad406780ca114c03340ed8f921e6a033c06701d3112403240678256298c5a78589077604ac09882d100ca10f45ab810b166a113c5b086fb035e081c587858b168602bc47e88f9096613349f993450fe203a407680668b1304ac0988588850b04541808b5c80cb019422582849db31b4c36585c724892c9e3548586850b0a142288064850b0a1444aced916c51dde21f8b2e850b22540988285078e2af2142c28500ca225459380030bea1dda6e5cb010526279a3bbc6030eee2c543178eca9b8706d4266477791c616742cd88e70a06167c36c811506020bec9b885e1057a0ccc6b4837f0eee462a142c895164e17d409886f30b3a167c2cd8003160a238c4738b2b0a060a142498ecb098a18b43f88b2f0f820f946a3cd9d16610a16a598284964f04c41e3846a912b04ac5b08895166904b624a94d080cb0194096812b0786298a032c13100ca04ac5b3812d07922972032c12d088604b41e1812b0262000c59a806513ee1b2c39b8b4f0da623dc5b484ab0d620efc3108a5789e613e42d648f7835e1bd4413849916de1e5435c88252541235e25c8d990cda295a432c59d0b3604c4001886511ae0a4c46a48d78b3a166c098800310ca4b2414988d68eef2cac1b88b3088d72cb4584829313dd0f8e88289fa85ab04243178dc2825b04b4a7b8a60825b0b540958ee50256000c3bb812d16c22ccc47a88f70b3e1bd40d792c91682372c308833106922c9c3cd87930f221e242358b5b07c635a2235c371029219b492c8d4708d5372e5a688f511ee4b2459981af0dea180c0778dcb16aa0f9480a85df19c2113458e50158b3e2d045ad8371169a12342cd837f208605cc8ec4d47879a0acc6a34c898b8e1752096c7771e6204b2476c35b19c223b244acb4f09265342096c12b0262000c5828b3511c6239c2cf92c9165604b459688951ad251f2096c6f30362180c0778dcb165e0f94598848725de1fd43f8873d105a1f84096864b03021ae499b43e587ca35a244ac59f07c651f23bbc12b000622545b08b330dea2d943bb901516391dde5b28b3327c21e544128797105a322437a86d30eee2dbc9f886b916aa4a846aa93fa8eef0b645b28b3327c21e5c416877d0e7a322447a88f7259217340d78b4d0c9a03bca6c82d3025a04bc6c78333020a1d2418a8777057140563178b6e912b0b5409583c71129047617d82f9023a0802545c6ed15153b961e38b669a0b17bc2ea48959dca2da216ac131157a2c1c16a889496df4f842fe8d0485ab04c452e813105aa2c1e88189be94bb2dbc59b48959e6227aa38bc65117810b560988abd0de6162c09580650b3e2c1c9d4836f0da60b547988b050e2e4414472947c8e2f06c483487f5105a1bcc2fe93f1088f10cc59742d5826204ac032859f0b1606c483487f10f821fd4416877d0de63cc45828b2d165602440778603213a53641d590150c9a363c26f944684671bcc921412b94ba04c4119812b08964e8a119c13102564e8c2298131046604c43b793110dee180c44a883105aa04c409593a326221c5c22381bf0b5e0b44001811516bb05049ae822a912b1fe42498a708e2f16bc168830105ab192c3178b5c82570b54227916f1129019e19e87c101324ccc9b08717008e019c095489582621dbc077823303621bdc26687f50e7a0b5444a812ca2df112416a4895821610f444a4a8b836203bc24a8a8a9e9b4ba49774b5f8da61b2c25686110d610b5609885af088e0b5427984f925ed0b56223813105aa4c445ae92b1078a08ca5aecb01052a2c5252ec3c5088d1f5e2aa858085ab0b542218131046606c409893110de216bc26687f5105a0b5400186d30d961f5c2568433112a116c2f787370d611f5e09893110de21f5c2fe93f114b92c2e2af8e7e94bb10cc44a48ffa58a193216ac1310da6) (q (ReplayFast.packedGroup 6 0x1b4c36583bb178e1cdc35890690bde1fd43f8882d0f82116c6ce8bdb1aaa2f821bcc1f908121e1c032864d050e2fb45e9877f17ce1bcc198837917791e1e20480650c9a0a1c0fc83ab17de2fb49b5878708864c3c5f3478797de2fb45e98dd7078a2f9a3bfc3c507551cfe0e881d312ba412449f464d83f20eac0338065081219341e28b948c9b3cc45bd45798dd2125c9774409878e0eae033806507560f964e08289053e299a1d5c0670756019462184a708120a2414383e500060194144828710ea310c43c92c90b3e1b4c0d88a25142e15dc83487f10fe61f044128d9d143a1cfc3e58a188813019462184a700061b4c20488691402219c50792c90af228241e18c428af3375ca688a0309161cfc503440980ca310c14f840907862de2204c065270e129a1d5c06700ca310c25383ab08120a7c1e186170de6162c2cf829f16e24ea41b786d311ca0dc45bb4409875601940338c4314020f0c79892c68757019403384a718860a2414383ab07cb0f0c50f43ab80060194143828910ea310c43c92c90b3e285c04c8f5b040e167c50b858b075628642e38b5e875706c4379860301de16e450d83e5143a121c26487f50fe21cf43ea882d0f8204bc204864d005a3a941d544a7894e283414f8b7c894f0a241438a22855b019400182ac87c717f437992ea84433f4c1278fe283f3019c11083c500ce019414582a116f22df4151829d03f22dcc25383e283f3019c032828b05422df45bc81b10b5e07e400184ad0e6e17542f784b10fea20b422d843316e9129e033806505160a845be8b7903621bc425887f50faa20b484e8b750926180c470444d879a33821f1c78716d907e6033806526c6019c11083c503f10ab6886824b049a42d49468fd08467157c12141f980ce019414582a116f2534c5bf406780ca168403381f9046629fc54b829f078a2722119c1f900ce019415082a314fa0f144e141f984660f14119857903f2019c2d08065000630945f3829915ea3cac2d089ab1f7e0f8c37a81af0b4216942d486d9181611345da82ad0b723062226c6f5035e1132119c57903f2019c2d0806524fe202c03285a1111a219400184a700ca1684119829f035e1bd451684390b7228ca119c0650b42000c44688651f7e16942d58a2117a606b439b843917b6042c11982590efd08ce5e384ab0baa177c6b48be106fe08ca405cbe7053e28f22bcc579078a15e42d081f900ca49fc405829f148a06bc4138797105a21cc2218a2c90e71bd42fd93f1087228ca405c579088616840fc8bef00ca49fc2bc8bd3101610e45ed480b944206b437485b88af307e403385a1184a309c5f386e9035e0d243cb8795104a49cc416856d8dd2395a0fcc579078a15e479581f900ca0a84033800312ce3efc2b68b5f0ada15e403282a100ce16ac5e2809f03f216943698bd10aea06ec062925f11ca2f7c246837102ea475a2bcc1f900ca0a8c15080670b42000c432888d143e15e4253c737094d15e603282a105461684001888d10ca3efc0338a1f0b56285c0fc85a5143212ac2b685d50bbe35a450e837f0aea08ce24694ae83f308cc001806500ce0a841e281bb1e56027c2d586d317d2259c5e28beb0de23efc2b985790e7e2f7c333849106e203142d58bc50972259c0dd8f2b013e162c03e8089010e07e45d3833b0c5e20043dd839e8af32fa44b381bb1e56027c5e880c50112021c0fc8ba70c5e21149d9882a8467019415182a100ce287c22180030b421f5c03282a1054628942b98c8d14321f2c41f877d0bf6187c07782d700ca096412b905302de3f420a5c5fb05a902560458edc80cf168403380950bea29fa04ac0670b4202547988bec81d3500ca00409580ce025407480030296130c2d08579061a08cc5d245798db215e20a5c0670b42000c18981df27fa3cc456b406780ca0a840a58a8100ce0194150814b0db2000c2d280e9012a168484f85ab179215e404f86d3061a06ec062926f0e6e23942ba887317c5019e03282a1029603a45f8857317e206c403286d300ce2f5471b873f17c51ace12c824b1ff5052e00180650b42025404f82a102961acc2d58a7510161694369830d03760314937873711ca15d453d887386e24622405d4d315051c5e3c287810ff220a4262864b090a3412359c09504d202bc032829d0542052c359809f00061c5a3c3c1b120d21fd441686f71bb91cfe251873e8e2f0c340dd80c5251a08aa359c1b120d21fd441686f71bba2b020a5c06505420a7404a80e900061b640a585791491052e04a80e900061b642bc81b10dee0194150829d01d2168400190690fea1fcc416882502960cc4563837907c62b3a1bcc1b120d21fc43c487f5105a1df430180ef29b2192c9f9824b0d724eea0a5c2a1053a2b6c8338e56825706c4379860111f102562d08065012a49fc04a83790256081c07485a100ca203460486f3098616842d582690b160a7c0da8ba320d21fd438b814a8c0304243178b28812b019464686f700ca0a8c15083790256081c07485ab04d2162c4e18a1110e6285c43b81b102124fb4834878727e601143fa87f100521e0c32887c100ae35745e083ab0e3e032c04a417b90621fe4266817d02f6202a1bcc5a100ca52ec36c812b01d207bc10385a10b5601942c5837914d6168460481b10de6168403280030db20a7c83487f5105a) (ReplayFast.packedGroup 6 0x3bcc893821321753b8678790cf22fe2ff48ca4edfa41a094c7b64ec9a81a3b0e77d821920f13b06760930c9147228c5504ec1a5fa2dd20acc1591cc1395e1ff83f31e4d37761358bfc8413416c1048ec8956b2ad4567829515c9372e28a90b29b4b407c81683f9204930266d28ed118123c326d2cda520ae084c8444da58432082c8664d5d8a22142c8584d058a1a144c28c91bc991f14c41004c71a29e10148064c09841a3b825fec21325652f8e5f1840507f646325f1d18107fa45e25f0c049038e01a491e4bc997923afc76083f91d8d2f265e4840507f63c9a5e4cf1d07fa3c525e3c2531fe12ee65e08ef917723b325e0cbc1252641525e0c219041642fa5ded2bf07fa10148974bb98432083476f428584ea0a12428c1d310a11d560668754976f011c0228f648bd7011c02290d881c317ac0704bb5806a3afa5d2c51124e12e8e76e8064973f43a4129906e90471be42ba882296fb1bdc5be4b958dee06c497d4b8b81be0fa25bec57525f52dee82283f920652dd637c85c096e348c48034b5f8dee4bea5aece91098d2d0e0db8b298df64c4a411c5c110461e741a54b1ba5fa4c32587c48107dd2aa62fe860317ae0a4c5c549c19382209a533c62f147b1bcc9674a218de64ffc22d4a1b8aba0eb41bf4a0f9aba060418d4a0d89421ac2503c5fb092a4a7241dcfad27d620ec1cd8397235527fe6ce93a7098d27f621481229383323ca6240c98c5a042c06449b5a1a633820f6c04903d925c61498b9892db15c43464903893e4c5a396ca7d0e5a271a328c6f50ca123e624688d691c308ac1758224919f17f437481b3104e22ee64793f091735264a6248b5899e47b2444cda511122f4a454c829298922365e090e291130a4c5c34877943228b414a8a0290e7199c5dc486b836a41a2432c1b709992176412868690a3138401140b18dc21b7c05892dd0409101e0778607080d2036379885c900715c48cc40e181c20fb23e5c26b17811e1e2fe860314611dfe444829510e91cb61498a688e2f492402c470f8bbe4a42347c6d30db250fa328c6e917d5193628d857e89c31b8436f80d909c1152e42891948a731bd41a44537871a40da22ed0b5084b3f8c166908488471bcc37a8be688130b2c80d404f813a013a1d5c5291aa50e86015924c81630134058437980320b121b2c18f1e05043e3bd879481631b8436986df0d96043a036c55d0705019e2f0929080b701b403581a88087010c2d085ab00ce016c05843638dc21b7c13a827718e10ab637086df0466520c91d429d8012002c056417b81ba0c8415f404380863d6c02dc06500b60a8414c8067037e010c001817b0b42027c795909f026203147df8451087e2bd457589ff0a962b120bdc043078e0b4202dc06708a2019c0218065055a16bc14e836315aa427c0df809f018a01f42d280030b5e160c79581df0776019414e80af0dbe162c0988acd1f7e173402d8275176d016e2ba829d117222d4378812508962b3c249817b14e214e429b87f30f7a0e841cf835f06e61d1c38f805b1dde3b6a1b1c0430e1d0ab61e38bed00ce0f1c21f8be7078e019c5ed862d06f10a162af824483f301dc0d4404380ce1144021417b8aea124c9a3404380ca07e4021817b05422aa20bdc00300ca07e40338043111a310c4328fbf0db236342d58269040e0a141518c8d142e284450f862f067612e437982a30da6162c0bd86510f8a1fd440184b114e205f424283a906de117498b8a1c82f718bc37982a30b16286c0bd84370c96180ca6b4285800601940fc80670086223462188651f7e1b646c68bed17ce2034510862f0de6370c3fa882d0ca2192c30183648087019c2288042821f4abc102404380ce07e403280030db2010c150810f0b56363404f8f2b050a26ac6128bfd176a3efc21f8c190dea4cbc32889ab037e1b8436f858b0f2e1f141a4817d0112021c1d4921306e206a40a98c1c850b17d4021410f80ca010c15081f90bea2e52021c067037e000c142806703f20194087804317da2fa45f8857329de1fcc412844b0d1d010e03382ad013e000c997928d06c62e9c033843f00850d8e087806506c63b0c5d6436597a610dc5ed436380ce18bca69844b1d962f5a156c00303f2043c3eb840900ce01943268b7b16fa2dfc2fe857307760ab452b861c821f102403381f900ca0eac5f6886b17d22eac5be809f265e01f421f8bdd0c62043c03285750b562f24001896f1f7e17344b8896d00ce112c5ea849314e21fd43f987db0f7a108c212839f07420f4c1b2836306e60dd41af835d24790eae03380030756027c997928d087e1c5c5d3804380ce07e45f386f117b218b4225878700862f4238bc067075610fc379871708961cb238bc067013e4cbc00181f90b4a160c946862f08961c5c3bf87879206505238bc6f30e2d1dfe7658bcc875710245bc8b6d0c5e0eac033440980ce06fc0018285081119362af89fc8813019414581f904d22e540fc806505162ea403381f900ca0a2c5f6862f06f33b2c2258bd283f3019c22885a100ce019400183c7094e07e40dc828483f31684032837903f217d42d08b6d0c5e0eae765844b16e50de62d0806505120a1c9638a110c5e3b2c2258a1883f3282414f861680cf01940fc8067081201020fcc78708120194326828703f20eac0018bed0efe0de42568be70362)))) (q (q (ReplayFast.packedGroup 6 0x34c080813725cd193e2ba8b74817f011c107852f00ae50e49e540b9817205f405f45c38de21e5c3cc882d103a170c3274741867604243a04e1389120dc4234d2ef26f611a23e8c38b0fa1383628e822a9bef4e2441b4dd38512024405d4dcb859a41ea6e2c585229d13662b984d892db1bac4b6411d8482090c00c811c9b67142c0f14da5813e4e5c91381a90b5250ea6cfc4e709e6188a0fcc24100e607e26c5c2a50699361e14b85930dee51fc8d54be397c6369208ec4f109f20b1408e4d7b81c233826b5c31305f935960d793849a7b31543ae4d398ab20e12692c1af23c906ae0d581a899fb13f4277858699d30754809926299771444285851523dd328e2858dca98df15d42bb8c1298d74f945b385771851315627d84ed0afd2c260e8918a938f4b242e5475d899e20ea0f5c34106860ad458040cb83d6388c19f80cb2546343c70683931945032e0f58e231b3e0cfc1a083431af6032c1278b0316021d749d089c68ebb0d041a18b01067e2c0c674875d138f0ad46e2475d8dae0cfc3678341068635ac6f08e131c520ccc1fe86b1095a2c220f5cd9f19aa35ec0f5824b0ff634920f5cd9f03b23154107804519aa032c6bd8c6b1c521fec692802b0eba07ac61947fb867e064c0cd945506665144a29475d867e0d049d087fa819707641358d7a80bb06bc0d989c68093032c70d875d1a7a373c01b86b500a6142c1a883610f4201246b290571d1634e46fb821f00ba39546c594411b0e2e6c742405d8eba34f41c6838b19764bb474240499c361b7c0d384bd0982079c024805d070239541c6838b00d232ec742948d1b0d032e3ae8d3d1b9e386c1f88cfd07f631bc74540499c361d7469e8dcf006e032c1a881c70e16012471e4c6fa88a39a252fc0b30a4d1d7670d8a5f0b5e31bc28c875d0d6a374c02994791b1d297e6378a5f0a3200e43ae84bb09820f2c0578db3042a493267ec40507f2521c67e4a5f808e38f23aec75d1e02297c74b4f019b0e092c6d94e979d160b3c67e8db304ae3a5a3aece8504b236ca065c0cd01961d726e9c6b5042e36ca69cc5d10b9e1d766e994911cd1175e37782a10ae648c482244dd8dde209c3cb94210f2913663768f00846f08dc80e83f9202d08de20283fb22d107ae03084dd09b2135c0f5823689bb47ec2eb874909ba1d7411b4a0f8a1a08646c7935b1a71175e2eb91fa91530ad4317866911521e043c48a0ea78f46ac92d9200a783123c41e53bb868616a437253b38d3e4a0a9d1c83f105a21129c3ce7107f638929bac43d0c3d4d1e1ac851b268d4dae0cf842ea6cf0664241533182b64cc233bc6770cf6140a965c51525954d8e03c83849aa7354c6d053478ab2140a1bdc4b9096a01a42a9837aa68b13c42c1534181aa040299cc2cf19b94b2e1fc8361259612d425b85cf07ad4cde25c84b728c54cce9659327896a12dc06683d8a6271c34a235311808e0da297ec7511b1d4bee013805684df02641374bb983922ee297cc60d0c2614fa7bec3410c721b9272dc07b1cb53aee75d825704963df264bc00d192d4bae007801b011547d68fa8204a5bb13ec2768586a0274b7416782cb20254ba619393c0a5bb3f64166907ea5b316849179275a4ea09f2967c5e505814b1e3c38a2ea58b4b144c9860313754b1630385fd1321412e82590370712410295fc0130146080c91752b3a45249fc1c145e38bce178c372529d87ea4242853c3f9214d4a4ea239223a44630fa948ce61245249fe0519226a4eb028c123526f8aae161a931d039059245722eec5dd0bb61b92925c1b311771bd445d834aa493147c31152458cea0cba921c0f701fe4b5a91ec1b3053e0d2a91dc09925b118d62cc81e9105d18ce31a86330a0548c635d8688a43b16442e0520d8366506405e520185564c328f2c10b0c5a1bd41a587970e7a1f6c4168c2b28260ff432551b1a5f24c328d5c6f71b8533263798cc908b5468637e86b08b871afc2e148898376514a43bc88910ed46362c8904498eb35a43398c750d61053e07c80f506864b5c0d4814f26952ef65de91b12069462e0e78282a2f306cc760506783660d2a137c59926c2419c1375105822a0502881d10522060aac14f8b4ea20b441450c516f94860a7c5b35105945a0a844f75103965a535c5e94bbd977a46fa876cb37191a2fb2793cf27226245242029008a1b3100489750cda26244fc1fd9008a17f1bbca3893e0a16315841bf509f8aae1602844c6d30d8e172a842c115062505e6143822f0df2164c0bc826d02fa060c9ec41798ed21d9c3c58793063a05e49865069a6be4d84833c7c90ed9415e02f86b4a08b1be499383468a4f011c2db85070436149a812cf8b04a243b26fcc0d91bf1313e0db8c4e8fb3121c3ec4f6d9dba3db2777c55f1ddd357628c8d5c974b15a45d246518de61942211c6f10845118e3218462a0371664999484d8abe2132472c67311c920663218818a02b15749374ffb8dd24d027f1c359285d3d962d583591eca01b27b6d20d1dbe3db41288f8c9fb72c640f48b089fa7266c4d283cf131d3eb62ae837e9ecb006c7df4bbda3ca0fec8284b71977a2dc495f4f279e4e403c1ff90009e4f100c2009136851b0a341538b869d231bdc7488a709e1b027c0624bb98aa649d440f4b5d8dee2d72104c20917713c0e37b937525dd3bbe29893389dcb) (q (ReplayFast.packedGroup 6 0x24f4670899e8f1b096c03e85691dbd0e7624487c282631e341dd813112ee0d6c1ce87ab12aa259c0988977012e243424487c30f1d1e363c689670f5704c44bb83b70f551e36098897706b60e7404b890d0f1a25ac43c813112ee1c6c3c7c33112811e363c688790786259c0da878f090a025c486881b13fe257a40dc13112ee1eee1ad8d688f1f262404b835928fa4d623c6c3b912a904c6098857711cd04c6098878d29de259a098c78d12ce125c3768131253d1e362678683078625ac62a8571243a257c248835923ae0dc41db895482630d641ad86692919025ea43809712aa007427d835906b6239c3c7897702624c141e4824712ce4cc42bb84970dda503c4af4131812e1e3c4bb878d11ce521c4aa809f09da007427d835906b625ac2c085910dd615cc09881ef272e4b9c9a186d92662257c44e8485276e0c7c42082f9103a0c0c02186e28263239c3c7897712d615cca43895509da13ec2c0835906b604c43dd933112be0dc489e47bb91ce04c44bb896b0dd616444a086e324fa206c4af8825273612143dd478f89da13ec3c78583012e007427d89368f1f025c00e84fb0f1e24de9828331048d1e3ea43809712aa0d64472895f06e21e34473809f003a25ac2ba913d066204c40f793428f1b025c473948712aa007427d835906b61e3412393310662257c4bb86670f1e0f244b3857709220dc437694088f1f025c4bb88e7290e25540dd809f09da13ec4b585810ae61e3c44ec35929611e3604b809f09fe00843b286d3113a1e34496c1511ce522760dd878f82ea03123c6c09712820d641ad87650da637cc4af809f04f6079c3659305125a521c4aa8333274a1e343c787830f2250a44b9889d0c2a255c2468d98913b13b427d85830d6121b6045885586b234f23dfc2ed04051ef649b8ce113311eee2b9868c8e5f21b4670887e8e3b1bcc26245f78bee26bc37b89b68bef1bc437989aa8a7b44f48a38389226914b61ac835b1d190e962c88b5e873f3f2c79680b32291025e04b896707861cba04bc879290e255427f84ed06b20d6c0da8fbb090a0e7c4af93311282025c29689770dda19a497787f3104a17dc1d2853d12e6128c4ab861b0bf61a1c1c591a28a7b1cbc7dd848510f206d429689770dda4bbc3f9882506b60d641cf895f266214f44a045f79f76121443c948712aa06d429689770dda4bbc3f988250fe20d6c1ac839f12be4cc44a0872f097250dc2fb89730a7b1c0c29e868c8bef0d6c317862d125a33844ad452d86b60e7c1cecd6912bd025ea43895510f2024c0da8fbb090a025c1cf895f0e5e21541ac835b11ca128c6f9897712ae198c36386ed25de1fc43f987c1104a33641d4852d0b2a0e7429ec5691fdd0e762d7834f06b20d6c1ce868706ba0fe42fd85f70e8e202429e91ce873f3eec2428879036a521c4aa809306e21c742b48097113a0e7a04bc7bb0f7e1f043fb809707511c76a43895506e23eec2428879036a1cbc7f192ef0fe21fcc3f087bd1b32239c38e8941066225da7f1c6e71fdd3eee43c801d0022022ca43895506b24e6c4af848906e23eec44ec08311cd1cbe4b588790e5e0a8c473417d891205f23d5d21d0956110c21c8fe28e5f5254a43895512d6164443c835929321cbc3d588210b8215c44bb912d09561f423d5c0930f924c541b894a88e5f024c39787ab017606b4228889ca953257c90ec49f27351eae049838d07324c543d5921c8e5f164439787330f82208498a838b0b815266378844f12e552561e594878b56521aa46c9410cce4cc44af548786b202ac1da539b82a64e6aa3fc499091a26a2a3ec87911ce0a24486544589da13ec1ac9444a44b02ac9124989803a00440454931926233844c453d7a7ae49624e3c4e709e6271a2f3c5e707cd5066a0c89dca65706e49b64f59a6563d629a4c1b9269151e6372847528c551c635186970dc9518e2f183eca88b160c41d543f8d321612a1cc563064e0922a17c49709262b9aa13c4750839404e4608493119133a68098ce8a84315542ab86e4a82350441685419853e2b528f3c05b23cd148e28c8522a82347e402192e691fb181c47e5401a9a227729ffca45054a2fba9fdc2a714314fce51189e1053227e29f6c6c70bd945be2aa855b0ec9425e9cc806d212d174e27485d2a12f48a413e4d5d8bbe0fb2682cd051aba425c2839094a1db18343098502991b43b48b78c8d29994f9651693e515c94fae9cc9228a7cb0a945e953d985520aac567428d851a2dcc1488bd2a70b156c9c253a7833e0a029c4c0a101360e0a9c2d4a7048601cc140537b8d521932973c09f0501498e9d391aaa49b156c32452318dfe3fba8c5c0650b953c863218f20a2af446c164900e99d333a484c4e69a29e3e3c12a90f087a70ad49d294112729001e023852906ae009c28381c900c2153c3ff87430f5a001c1e994468ee30fbc8ab475f873244448ac839922aa45a477f4411882239a2158c75f0ee20ac28b4c02714bd40762b084710709405e72d92f107013c0603a83af07013a5e23890b09d171c346ec4e8587463762734c5df08da0fb272ac1ef050138f627484f90c45001610c80048fcf1f9c4f182ab15b51f9e15382a914491f1e13594a88c7712fc31d44698aea44f20bec3710cda05246cc84690fce05f43e383a89c530484321923705fe388e0f783129c37) (ReplayFast.packedGroup 6 0x1bcc25984850b660c7419c9487125213143f888010772164c4dc426d84da11a2264c4c9036210fc45745b386b20d6c331866d1be626a2234c439133d119e22888ae817b1eec2d980bd028604142338485091a23ac38d813112f21bd41b88469079221f4049934c88d323ac27684fb06b2263c2c182a108d1119e2d980bd062a1cbc23381308e5f041427f802109da00441ac84ab0c420b1490c871b12f20dc48b191d90596428238dc01d00220efc1de808b2889119e2d981490cda02f438d879d08cd1c6e05e85b30fd6366441e83b7087225ea233c4ab0286041427f84ed09f613d422883b7078610e41e28467079e3f4c450887f0cd706bc900446786b20d6c23391cd0fca0dc43ed897b2826227a0bec143020a0d6c0be45c18b22235a2d9c5b3134a02f418a801d09f6170447882470aea1c6c11789170cd6025a38dc359243d19ae4d281051316050c2288439078a22944ca8883035a0aac8f245c18b6613b427d85828b670f0c05e4465853e025a05ec143020a02f4232898b134623c437984930b66220c0da84a1099a245c3fe80970f3a48f22d9c315003a13ec12393050262245c14392ba88cb1de423244a1836a21ac04187f70e62374a232c0bd020a11941e381430dea04144c6848d0772221c27f84ed09f613d44c08d990fd61e7491e8c9c88cb263404b891f091a1f0c1dc898084db0f3c776417d8c5a18bc49840bd82fa001e0a1810506b612842329487000e263c4d589a51246222c3ec84b3029202440da899b10d633843fe893b0e8210fc455400789421194a4385f70672050c0828007096a19b405e87bd131a247c49b88870d8a201c2468091052e1cc440e87e30b824c8441e8393133202ec21f81ad114d02f60a4866d096a521c2fb8339028604141ac8489098a1ff43fc80bd100a162c2c983b5122221a404687d9036a241c4898741087e226205ec62d0c5e241c38d872e800f0ce40a1810506b20d6c4c589a3122e139444184930966131404882971b0e164c0da84cb0fe21fdc5ae876710021cc41c9839904da19ac05e919b000e4692250c3a3079505f61dd8465094205f42c88599124505f62fb810502fa262c4d189a5122e124c0988295257513961ad862d0c5e24ca250c097077611942fb84a102fa268c4d281b709ca2df447844e5934a025c15088f082fb05f419c8143020a1ef447c898c89431aec2c889ab134a06dc0a48e1288cb17dc19c8143020a25e44c0898312fa12cc3ec84870cda24bc262862f0fea1fe4402882d0b26243c04b94850b664aea0a1c10506b2264423289af0926128427289b714e21fc43f987e1104a050c4a7896d1065050e2728465020a0d641ad9331066212bc0a14833937623944d38d9907762612272c3c70943223c27d84ed09fe13d44808465135e04144c88493036a131c3fb87310106374c4929487012e261414f937889070d641ad84831c0611ea232c3c308c9050e08284ff09da050a232c105132213fc27683b7130a133c21c899d08ca269c29681438c36050a232c35906b650b20a1c9b7020a26441ad89bb18aa12642b891e123720fe48f64105820a110c4d78143124a17d404b4143820a13fc27684fb09ea2404082844b115a06c409886fb10ca0a1c95c4105889610cc221883309ca041427f84ed09f613d44508143036212844ca92390fee2074256848913361bcc1ac88970ad2226c4bd83cb06e2239c0578f1f2386469c29d84649137521c1dd8913276a21fa44bc48913360d6441d807d112e521c1dd89571225225e1ac899b12f60dc48ea91d70b6e44ea42fc50b1b7614a493c4143888620cc2728105095a12844ca83f106b20ee44bd848906e2470c8d38f1f02864752419c96b09cb112c272481b8086172a3c7c1b7144115be1ac89548943128429644e5820a139422188a70ade14b4452877989125344098456f895a0412272c10b0c5a041409881af0dea0d6c1a48c230f2e0394416864b0bde53ca18ec35b0c5a257a082c1051376112c457878f09fe13b430e835b02621bd40d7834918461e6c07287f9083a121425492d313650ae66c189fe8303439c83682532251050e40d8836820b112c098814309da004490c84ff0c3a041445693e10f2e1e6c39e87f9030225cc4d789a709164b4a0c0c3f106b6227420e843101ca26740858c2a820b1bbc0828181298a20cc3ce83470f3e48f415088a710be22aa0c0c4ff09da13ec27a835b0c5a18bc4508ce1113504162fe86ef069e0d6c9f081af16de1e5c3c984dd0d7218a4315862f0e7a1df43c4856f174a42fc242841d01ca30ac16b82d3030204140e2825309ca0c743bc82b882871bbc27f84ed09f613d444b890102862dba4ffd0e720da09447c04579836215e24c4c09f1ca925de376923d24b6370a4b9c4a3273525ae21989988f7b0d6c316862f0f79259e25b84b51329217e1e4885e925f0d6c4978ce112f51cbe1ad872e828718b431781428f1f0d6c08581090f1d116e379835b0c96116c4afc62f0f1d241e1ad890719c2244a499c99519c224ca42ec85d0fe5256e88e9121071644a24abc4cb10fd255605083b49283025c48f49378b22164c4c09487123d2436254897891cf1644781489d8952264243cc19d0dc90be631c82f8908309ac5dc43df896e12d41ef481ba6261e823d5c51923f507b629781ec8f1f))) (q (ReplayFast.packedGroup 6 0x1a05ec6032495025e3178844802f0fe48e24007802e025c05e809704da005c0038143020a13fc276835906b60c7430d82c7095e4cc44a885fb062a474c8d68fc107f605c4821431d84da005c08284ff09da0d641ad8621058e0c748d291ad07fa05cc817431d802e09b427684ff020a1884163835906b60c748e98405207a05c47dc83990d5e474218ec35907f20fec82181710d5e0d9a163c35906b6469c8e683f923b109b613680978786025a136c017058e02f624280bd0a5a09b2163c2c70f76050c003835b06b20b1c998894b0de613143f98825012e005c082848312a2198c36386d30bf61a1c2b485ca858f025c1dc8007020a0c7419c894312fa0d740a186f3002e041427f84ed069e186c4c385fb0cce0b1c8dd434f800e0cc44a1433986e2025c19c83c711050ce61b881430de613143fb873111e21284041891708ca4de218ec9a306e2260204bc017000e050c082835906b6025c4a69331134a12d4246831d0bee26ac19c8fd319c224ec19d862f098a1fc43fe834f08be11841b888011306162c2b783b5087e222c04688ab036a1d021a7c143002e025c18e85f713560d6c1ac8007129a4cc408283391fa6269424684c50fea20b41a7835d234d0ce604b835b0672266c18e89ab0bee005c1ac8007129a4cc44d2848d0286041426287f5105a0d3c8d7835d866212ba1a7c35b19c224ec317843f11560424a2e864a8673025c18e89ab0bee005c003894d02864fe42fd833113710c7604b831d076e260a18ec09706b60d64003894d266226940828371063a005c04b835b06b2001c4a69331134a123426791cc863b10e47e9417da40a3e8a04bc017000e025c1a7817d06ba14b44a3848d063a1aac19c417d869e025c00b80070286041427f84ed0c3631540be895086bb12141a78097000e12ac09892bb12950d3e04b8331069e0d6c1ac9331002e041427f84ed0c3612bc5b8817110a90d3e1ad83592662005c08284ff09da0cc430d947f06730d6c8a4913f07f244c218ec3590493451c3e8913a82fb17ec2b8914e812f050c04b862d0c5e092446d824911d9025e04b817d02863b2c00b4249854204c20bec4ff09da13ec27a8c9d05420a2c4a040bd892612344d14097802e001c0a1810509fe13b41ac835b012e186c62a8131055602f499889510bf612640be40bd89fe13b4082861b002e050ca3f80bd0bf605f62b888b4817b0f144494097800e0cc405e809712120a2c46f40bd800e0aac1e28870803b46dc7d883912351005e08280171326001c1988944802f04c4082801d002e02f41de8979079221f4049936911d502f63418468803b041400389450d060d6c1ac9331095e005e27f84ed020a1a0c30d835b06b2001c4a29331131612449628248800f04140038017063a00742b883c3131d00760038017020a0c7490e898b092212d40be81430dd219a427f84ed017a186c19c801d00224b141248687108620e43c888011b32162c48683bd0ade21b218ec0bd020a13fc276861b000e050c3748017258a263424b8249063a0d3c96e91c0869f0d642b4817506cd0c763348359058e0c540ba8fc0862b0d6496e91dc858f125c1c5885d29dd092627684fb06b2132200bc00709fe13b408280bd0c360c540a18021002e007427d834f09ea0d641ad85fb09320ddc163835f063a025c124820509ca0d7218ec31d0f7a119a272c105017a001c0a185fb09fe13b430d835902ea4b741b3d2f51f8246b41c98fb486bf050c05e800706ee487427f84ed020a186c1b3859486bb47648f191bb238e45b488490dd0bb2033c1ae835f0a5e154c5f04367893217ec31686290c5618bc2728853099e0d9a2cac49908cf1ba49d1930286ef0ddc9cd84cf06b633840038499028617ec3748131063a4c0c4cc883f105a4fc21bbc35b19c2001c24c81430bf613fc2768105017a186c233862d0c5218ac272885706ce133c2574367869e0d648ec91bb238e0dc41bb835d03fa0d9a233c0070932050c2fd84ff09da041405e861b09f60d6423384c9a3b246ec1c5858723d9119e1ad8ce1000e050c27f84ed020a02f430d84af08ce11a60ba885488cf259c24c86e90cd20ce41de846712fa265423488010b32245c04b83c9119e220a234c5fb0dd21a2a233c4990bf61ba4233897b1b321f8441c930288cf1264334835906b60f3c9e091b523a61f841c588390d0d0c7633481b7140d001e05e835b000e33844cf8143020a264c136831d13521f6441e83cf13661f943ed941308cd0c7605e8105132609b41ad800719c2267c25b83410b66050c18e833906b212f490e8df302a611a44d986d1130e1bcc26287f50fe21ff441688010f3a16644948097099222bc0dc81151b1a06a4469809f1b16224a264c1b70de64272136c485273651fa003c0bd020a264c00389b3243a51fc05e8007136648744d48143020a264c49e83b7130e0c746cc87e50fb609b222dc3390de21702003c0bd0b66050c18e810513260ce425984c30de6116c4d484870fb2267c26487f11002162c2ca89870ade0ee40034595890e1f644cf84c929da1fc222dc1430de612cc05e893d0b660c74082899310b60ce41a7939b08d212144c384c50fea1fc43fe882d10021e742cc85910b2a165c49489b9012e521422d85ff0be61ffc1e387111126362c2a04469817a4e6c0a1921d1366) (q (ReplayFast.packedGroup 6 0x62a1e0c18b077213b422783c089db1404277862108860f0627683c111f513b627a84ed0dee006c2c983c111c64aec8bc839b1b9914c60da80ba899715c4760422f9d9a4ec477841c3a1721cd482a418b8036062c0e18531052e498c5a185310316254c98081c300361bdc1178821276a0e3c1c984ca8a6321d443d81c30036062c2c9829525760d340db8ec10f361f241c79360845f1fe48d541c38316070c117853111d2241434588e28a6316bc1e041c3803608bc048818b052e164c0e681d10386254c8bc94330f1a23a2276c01b01220a5c2c981cd03a2258c8bc94330ad201f47b688f4838708bc341801b0122062c14b859303861be48bc943320ce1e6c3e48393260108be0c585af003621ec44284ed11220cc429681c310de218c117817920d2198c336836f12062202276c5af0a5a13b227ac3c110c513b643a86eb0036164c1a38799103a15c45ba43598c5a531218bc5431aee0162147d00f1ffa0b2c7ea426d8212042c2a2418b90ae21540c58885168621d20c5c01b0316070c5a189b112fe0cc44a488f5045e41a49af836f0ed223943c593231341070e00d895312ea0cc449f88e3045e41a49af836f0ed223943c5932312b9062e00d818b038612cc0da86ed03da254c27a892b0b32216c45b826d039a073c29841ed892e4aea0e1c01b039a073c4b1897f0dde3734833879b0f261ccc3e487670fd2406c91d80270a62073c0e989351e42265c00d859910b20cf40e188c903da13b43ab89ad0e4a0324622418b8036062c4b1897f0dde419c3c98767051e120c464418b968606d400d8953031624fc1ac88e312ba505c71b87f10fee1d9c398935f04aa4de20c5c01b0b3213d437681b50966024419e81d3039e074424188b703d20a3c85b90b9062e062a42bc01b050f0a1c42b829311c5216e00d833d03a6073c79084ed12b225bc316924710d5215e14388628f1f17f43c7485590aa0f0c1e04855878623ea345c01b05261bbc6e690670f361e543e488251b3a4d84477839307220d6434588dc90a71bac2fe8689269e51d2428c29f1f911596419817680f701ec2b28244815302a401147b3836a281a36dc08701121de21b5c6ef0aee2d12158c24d056235820fec1fd06d50f7606683dc8a8f1b64365866085bb03bc08582dd068915163d981ec89af151c26b8544879f0f3c36d4007800e43b2427c007138d2116003939c8cef001c33b483f800e490a41cc00724c920ce00393728c67001c319414f800e053a411c00725f1201e00388508a7f001c29f45b5800e16d2402c00728351fae003934a8fcb001c7df47e3800e4b6a3f0c00725911f66003884e8f7b001c93b47bb800e49423d5c00724c11dfe00392148ef3001c909411f800e047a011c0070045140e00385028e7f1cfc905476da452405c7d6927e8ed709d45d1474184ae09647d9473f84ae09647e847358596430a397cdcb20d51ca61c9839921a11c6e29d85c28d8b066c43c468d8de63b9a27dc1b309f51a2e377868c8c6b19cc506462b836e4f1a147c28f0c690d8e1b182ac8577055415d462980721eaa30dc5a11ca917fe28c8ca280bb06dc02e45f7836648022f9c06f25d11706003826900364b5a2d9c1b11ff5165e01c8728855b157c15645958dde2dba0ffc5df03fd0cee19d90188a63416c5e040b18a6202c22b7c1e9056a42e20a4c149272114b600d852d0aa70a4c14b89688a5b1dfc00d44ffa2b61d7c7c944fb85260d2a16dc0830aea1cd20c5c76d0ed6062c16d86c4850f006c143828910e913d633186670cd21cfa276c1d3039e0c0c17c44e58f361f249b0445b8dda133200dc01b039e07449cb845a899306b402a86f704d912a60e681cf041111a60e681cf08d1120e0e681cf0449116e00d848308b60f2c0e781d121dd1286049920c890702ac2d58b0888b713bc00d81cf2732074487794310da609ec0cc85011eca074c19786d3039a073c48184430872113c1048225118a230446188d1117a22cc466848d0c5a116a00dc4a111aa006c27e84ef0b06120a250c8d5003624842ba890b054213f4277858303a607340b783c9a01a41e41649118878313f42778583039a07449758f6c8037242c1e0801b10ce06cc1e18b291235006e00d83c91235006e1e0890b003613f425092ba87832354485829f10ce07340e884a91dba33f41e4891b003613f41e0838311ca534424489148953242c97583c91236534497583c91236006c27e84a1892e1224493891507820e0c4724483839a07447b64469860e089a233c6eb0ae61a221acc15b06b111960de84a902ed11869f5939685770aec197445f8b5601b21bbc6530cb21b921afc5c70b921772106c52b0a1a08342a1435d8a32142c83b435b806e2a621acc1d303a219fc19743399f0e44b41cc913c82634f949ec93fb13ad04160d791b11855004628a8360800f001c229810500220ce44534011820a00440984021808e36ca008c02100220a842fa81af126e208a1a7c6f7283d0086003844f09fe13b427d84f52a063272008c34f000e114c227844900222d0c098401180220084080800706b6229c4c68b7101de19747ff434f800e113c27f84ed09f613d41a783c702620ce4443829f19390d3e003844f13560ce62fa8130863b124c95d43158f320d12163c7030cc109b604993bc82870a4c91d4105889e) (ReplayFast.packedGroup 6 0x33602f804902ea115c02c814719361ad421083872632081c06382d9011e0dd46a187570e4a1e9c97d883706e5023e02c81470a3a017c02486af019a161c2a4845708420e1c0e386b5018e1b5464284e301ce31fc62f808f18b2173c42f41478d9a1b7c2e5805f009205d40d38195018a12ec26083ca819b0d441a98e0a818f016436a84e301ce12fc25e80c71bbe4dbc96040c780b21b5464280e707fa101422c408f897e12f4626936f18d1016602f804902e6138c06384131a9a334c02c86b505be191c2248d2907fa0d5402f8049097612f46dd87a5102e340c30540598826334c27180c71a9a0ff42e68c41008e00a468c808f00b21c9c3d480111a51016602c821b0d69023e2098d1919a6310401485cd008e138c06380cd1a9a0ff41aa8357011e115c07384bb098204940948d290a2a0d843d087a90f461f34393871107ba0f6c0a38d1105ca0c3c35a820703c6515c61f4147a4361c3402381c70a5e083c660870b00ae4f2c04981470675104e20982cf1909104e27185450d6a343420992c11b761ea439387a30e2231fc2e680530a32138c686803500be012425d84bf0982011c10c805728b231142a080af0c8e04942d794ad08a9173669684e319e20b3c726454589c638b41678cec8a5b00ac022820b00b1104e02f8049079a35d420980c688af12f4260852d08ae348c9468ca10a8a3804a1e8def071a37922a2c3991bc9115e22b84e31c0a12f402f804909760b3ca458ce688af138c702805f0092115c6f2805f00921abc700852d251a15122a9c019048d15161cc8ca08a5b13a402f80490a5a14740ba84bd09820dfc18c452d89c6381402f804908af348c167817319cd039e29680e7059a138c70240e78a5a0394159805f00921514296805f0092352435a82cd056631fc2a98207043e35c46e080e7251a333471680b31bba0e3422b40e78a0a14740738e2d0b6e1d4c135838b08ad154e16682b3251e4c647168ccd0732039a296c52d190915166a4808e8a5b017c0b9804889eb002410044e380be012425d84bd082e37f21eac3d5006e00b461e43d599da00a462c43738166368a063c4bd097e023c9b780c719ed0d562e785d11a6e524468e42b7812616442b98cac839328a424a8a3a838b3a1c10141278216507a073cddb059a3a72063ce79059e34da047c08f1a1a334c1658ce4811f049c271406989f213ac2c1405f811e039c25d84c100be0e441c4854519360f2c0578c591b46382c02380691afe156c92685830a3614747168d29063e0b2c6e440698d6a086c1aa84bf097a072403482b71a52373c28e80290b06015c27c871f0e16031c06683ef1c2d023ea2084f480bf1ad407384bb098214b47088e5f072e142c65883cb015e318c6d5821b00be36142ad93d504d2160c5fe851b011e399402383ff03c5017e35a821b0a16377415b808f00be34c40238e651b9e100c0f140e78dbe1b342e581c5098212f4073837f1c22071426084bd01ce0dfc1cb837319610dd60228047011d0dce35a850b098212f41bf8dab00a616bca288d31042e00e42a0880f0f4e0d842008d08856f00ac12587ef000a1d242a9808e838b0adc1e381c4856f0e241c78e26838b0e4464d94510d6a014c1c483550b5e12fc25e8da318b234a47058215008e00ac0e2850d0a82202440887110e1a1d446ec94470fde0dd41b98d7f0e161ffc9268c97056e17341ea831f0ee108e6a178ae2833b2be42fe8af681cf15142ac80e7033a38cc0b782388cdb002461642398a8a321427c855901ce156c6c28dab033a1ad42a484bf097a0f1c64b83ef1ca20fdc7088353039200dc6dd885f0f52173c3a88e650fde523c698419d890a06540ce8cb1047203940bb40e78a8a0e440738c9a8aa7486c3e342df8a1214346a640e787120d542a286b50ab613e425f84bd1afe368c0e48069078e039c64b8025007600f41f78c8518b234a470b8e0b008e0b7c3f744599c2e52446e440e7871215142ad8d7f0392368c0d392f309e213e427e87e30b5e12ec25f84bd078e325c04583ef0026385c22c80e71c5a415c1358b91092e2e4a073c3550d6a014c27885490a12173c3a3874310121f4c2a080e7040e085c1088dcf040241622a2c4f50a5a397c1c48e268a5b0e541c78e1089eb12f4260926909ea389c1cd8ca689eb0e541cb8cc688e311c4a1344258c623bb2204c425059e10221edc0cd07f60f6a276d253266112a684282fe83170e6c89a400f8316003a234c2cf20210bde375857127690a1e6c7802b0e921d3c3a5921b0e4a1c446a182d9062d003e00781cd039e120c1048860803f3c84186400f8906007c234800f050e0c4c276401f88d2074c0e7801f05ee0c042548451116e2d0c464401f850e11a4007801e88d3154c00d401f8906007a0e1cf4b1efe0b2c7c7401f861613b2007c00f08d20a1c296801f03a6003c96a801b0122070c0f4892b127206cc2c98daf1d8250cc12a88d88387006c04888b7119a06cc2c98daf1d8250cc12a88b0803f074c0e681cf0385003e29682870952074c00f81cd03a2003c27a907b20d60b347ea816f02e63d2c83a839b20f213bc27e858289eb13d48789157020205bc1f88f8f04a2148c89b44f585960b3c8728ffd020205bc1f88f7f04a2148c88844ed83a607341e0d12b20da0b2c887428780360a1c1e0418b8772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b9c0f8802301be11fc72d8223013e4844a47817502de107443f92e7043e19045f188ef0aee412c8a982cd233123561fd84051f8922ce06f92aa8eeb223c646877511662352481c6a7028d24067cd8fa51d563e7465d805e8a6f14dc82048f99e7e3d141c58f4091eb3cf412d902a91e3438c12d8f6a91df304c1508bd691a7234c14f82a1148923b6209864491d723ac2008403230123ae8bd8405232523a61ff9026918b3e6c12690f48faf43e41268fa28c83088c46294550a3a09a400d86410fae08a40f79219001a23a49138199032205dc35785810666427c27c892c91d31474737464184462314a2a851d043e03ac2c286af1cde09ec0c881768c7b190431e8502918b5144111488d911a472a359ced704963baa0f1cde718f22b44674805f808e20dc0f187a30546017a110c6b30441202e37e82690036195425d8006884715840a342238446089411581ef08460c1c447844f0892202c88180ef0bea23543b9c4932869108e11281ef03ce08ac111830d191a1144211880b118a17d446a862f0ee5234e51282a317dd22ce5d0880b90160a8446947418e824292403c2c922a51dae27486488447089411188b30ed608ac02182690036000c3f280c30da61b640f8809f04d2006c1a1815f0112021c07388070046036c32e85ec9167027c45992108cb7195432d8146916708940f7822b04d2006c06387650be60d0c45948e7880a100c8dc486384d2006c139823b10c5237e1a188ae91bb4e1413e48db8ab6140a46cc0190245235e832824d1ead235650882a31751234e1518a1e91a3100c7d748cda11a092c87e48c5861a3234301844b22051dd614f82a10ee9216e0a3832f06aa1912111c85b044a07bc11588c50686195c32f85cf287e088c0a3486b8676059c0ae886a91930c9c0a348c580860c3422888c1118702ac1e548c18686489c25f88b7864a01dca5348ad8856048a42dc85b013e06348b7822503de08ac1a185830b0a000c34c88b4914f0a849d5485b844a07bc0f9822b068622b442d88b725e2160c2c284f90d4a0f2c2e78439114d22f634c86a5028d22de13a88b6915b08940f7822b0686000c45688b725e2161434c86a50796051c2288657061922de6ac81ef068617cca538273064a22d625f88b3861a22be32b865f028d22b66ac8765294e22ae1988584914f195c32248a589d249aa3a3c3430ef21d1a450c0730159227e36786e10b952276016850b0e99226e2c3866f0a0522663198660827704dc09d80e689c7173c27185868a6b14d43d5486d9d663f347b48fb3108321b41458840912f01e473047d78b521f5a449c54728551efe29987be91231bfc2e5800300861f843068546911f223c1508a6a911f270c1518a7e91170a245b648879fea3fe41c48ff6910b079c0ec835505e6173c281488383ce0764073877f07b5220601e809f03ce076493584e709d2000c6ac8765048e21ec026831690ff000c946487da3324644201902a90f7080c419877f01cd21e636886c70cc105860b5816101cd21c61f68fdd17a22f0c4388bce90eb0dcc92a84ae90e30dc424490a08faf1b643658003008615543eb80070cc121be97883ca90db21041518bfc90d7048c07347758eea284a434c51b164d219e28d85870fb315f437f80490d221f62432c6330329218e3bc854490c3107488147df8fbe133c42fc3b50795216e8b7858290b300e42868c3f101e1c943d38c4501de20da42bd16f04461d9242ac3dd0a05212e0a883da90830114295821b005a142c3a9854105123c9241ac0450a563192410c1a70409205e02d808a8fb3069c281472f8fb21cba3ffc7ab0d611fde83d9209229d1fbe2cc93a88f9b1f3469747e981b2048a3ecc2cf22ad094e83a90eb04a6451a074c0e9280644a23e9c01910891f1e1aa82c288f311e436247bda1a617149b747a58232038a063c1bb013e031c062478d83224cea3c5c341022a039a3b8c7031fdd1da691c925b06991d5e0dd83168e8f06fc04f80e68cf701540d693350bed0df61be867b26ce0ed23a1c5c105051cd6026804b01cd1c2e284945e8dcb145497246df843614ac68946d58032040235ac6b50d9a411c1ff90308d9b0fcc1fa90388d6b2dec826468b8d32161a305c07701cd17961c183810ac211fa1afd37126610126024835e86ef01241bb45e380924b3a2eec04923cd173e02494208b9b0124a3c45498092518a2a2c0492655138e0249470835701240d544c18092386a25fc0491c7d07e602481f8897b01246d244bb80924eea22cc0491715115e0248c36829f01240a7405b8092016a209c0490bc50f7602485dc87b701248fa43d580923df21c3c04918910dd60248caa86e701246db43558092179219dc04927b50c5e024936c81bf012406f430f8092212a16fc049106906a602487d8834f0124957419580921ef2069c04901a5051e02486e481cf01240d440cd8dd238e2063c0490112021c3bc81b90686027c0d4932b106607c4774408f8092178ca5a405f8e2230fa02cce7f09d24a32029c4f30c410126047845700b2051c35a80490a16033402986d507aa4c6410380c706ea20dc3d487a30e4e1c4418b4049828e016422b8421034e1b7c140851d2432002c9e986b500a6017c024817519360e1c26084bd287a138c0738e2d1b4611647088d7f0a12173c1ab824d1081) (ReplayFast.packedGroup 6 0x33a420e85ff0c822f445ea836118f22b4437993768c831ad420292c28917107424585f5046e2862245c41d046e28aa232c1910332524a071c0e300450726075823b21de07cc97981990b4209a400d834303921bfc9228fef06aa1f8a0e4c0eb04764bcc0cc81c91fde1b1c19787070b4250ac87781ef0096028c98282690036494c23287eb0f1a087c76e817508fe112c30f8641111a0a7c5eb8bd5179e122c5e8464184423f74125825911ce4432232c0eb047643bc0f792f303323fbc363832f24a61684a15830d045621840758fef0e0e1b242d0942b04764bcc0cf820704d2006c217845507e220fc20e817508c907260e480eb04764bcc877804b014609a400d87eb0f1a0c1c10f81ef03e606642d0820706860f0c225843f03c60c8c2e4885a83c7187c6b1867f0cf20dac1f38505095e078c11bcce91fba1ad4164823683930724075823b21de07bc0f992f3033209a400d851d06d60cbc90c800d28de0b0a0e4c0eb047643bc0f992f303321684134801b068608ac0e4836b065e22bc8fe436b8aae19e428141c9845603ac2d083c3047643bc0f79305040e0d0c28284eb0a360c343238703089210f432b88af10ea495419183e7039231e46748ad11bce00b402f92a901de1ad20e4c0e502de3aec0e4860710ca0a7c32041c983920a7c5eb8beb175a1dcc54141c986d60724520463f8c7618fc281488f836a299a446ca190bea28aa43ec4f9048d0dae2a3805d29a229041b58a368a8f289450e8a1f0cce151a432cbd7179e2f345e88a7709125222420c87d177908ee075884110ca08ea43ec88d0a563faa432c6ff1fde147490c800b0662529a3d9c1b50f661ae4723448f891e2f7a3e9ca25143e288c50e848b8916528a11dc0eb108221943e9826900360ccc11d887d1fde0c940dc8da70fd6031c10383b90c1e48a40bb888f250a117a447c0eb04d2006c0638fef0e0e087c225861f0ef6223c14f808310da15dc5f8860317ad223e30f92c7111e181c2fa8a40918306d49f4488f944a288c2fd836688bf23d423294c9080a117a320c641145522365e494691fd521962d0826900360d0ca1587030a3a156c3198147064e0cca3e9c84101d616843e9886528551f4e199823d063e210407587d310fa0f1c1dc92290c1e0c6243ec84110cb147473a47d3843e0c34917890f033e147417f86c91fdd119647a84652992117c12d85150fa521061128273045607bc0758841061a168443286ff11823fba432c22504e608ac0f780eb10820c341a18333064a12fa420c1f30b420d0ca15855b0fae0ccc19388ae8faf1684134801b068615f44324775943e28445118ba11385121e243849517c91906a6881c98392121c2458a308a8f151c2cac1b11385151e50f931d144909967ee86b504ae23544688fb48447104c20e40eb844609942ca864104d2006c075938b0452079c0f987750fae489c36980030a8e1f9442085e11ad91f5e3ba887d0fae1e3444788f501de22323ebc269003600fc6b7883f02e6170488180d7118a47fc3eb487d814606443ba803d291e4a340ba816f046a223c44680ef10fa093c7f947758086489c0cc8191014621fc3ba8d6f250a05da43fc03d0115165604f876510fe4842075c22304ca190410f939704fa000c021887f26ba0c1c44780eb04f606440bb939725e252b488180ef04eb165412d8274911b11248814861a52a4cb40f24775991a532430191030896110c3ba484184d2006c02185a50fbf001c2a3467d8cfa140a3bdc8f10fbe096c3bd91ee8fbf3ed47e788411d691f4e8c1917f1e1e017c8ca4275921209d47628841206d1dee87191c110823cca2cac9091e863a7c4208f3e88cb23d4a648f9b080a240222fcf0722ea45fc8be8f9b0052297a13acf4304b6413a132c641044623bc132833108be4a8c13982750ed61192132c595066608a411d831f0b2a0994111864104d2006c0f8827310c61fac2a2803d19be114c942890a8b2b23bc1118641043e117c199823b0b2a183e01e93288bdb10342924595a732425c3ae83ca84cb23bc111864104ca0cc4951845f043e09cc13a8595251a0c622cac331254613a432484658fbe20ea22fc33125464e6422f803d277220ea22fc2690036486427480030fa6091a132c2230c820ccc18f823d08ca0994004800d007a076c114890f061a1974199823d04d2006c1868633064e0c9411d831f068622bc13b87e50bda243422f883a84cb11941998327064a0c7c47788d30446190410382292432000c140819f04d2006c422851f111e08b40ea860f061a323471482ff0dd217f4313864b106220ac3ee877b05ae039407183cd04ca504c12d888c84cb17f4374864b0b2a20c441587dd0ec6504c132857317b5183e90c800311bd11961998327064a08f418f88ef11a6223c320822304d2006c0f3821f03e607bc0f8827310c200fc01e81db11ea140c077910308ca1dd4319860f0bda532420582cd22a21a148a9486184760c7c134801b06864864011851f06762184485c90b2991218619d816902ea037c5f18860921f09a400d94b90c7a010c9d382fe921b05b44fe80e6921723d4166915304b63e42477c223013e23bc19892110ed71dac94649099e6e096c7f64907a4520c62482ce5b107523be04f81bb06660c9c11d831f02a2088c134801b0686484401e887f02ea)) (q (ReplayFast.packedGroup 6 0x53e150828b16e504ae07585bb0ab64f4c66a824300260c9c737858509ce147400186a5044a08ac0a382ed040903ae09581c901d609a400d8343035216841e190ef260a09fc0a786390e060f547f785cf0cc61a64433824d0666198498e9255060a06dc0da8546829f07240d492f3033e064409585a1279e43bc134801b03c63fbc36386ff05320ccc6b1814f05ca4ab214cc0eb035216841e181c9260a09fc0f18fef0dfe093424b857725e20c4c14c8edd03be13a4959831885334a3c0ba9107049642b20f1c1c903524bcc0cf8191025643bc0fd85a1279e4c141e18269003616a417d8333029e4ab421f844b08420b940f18d6305320a6c33f87d28b531684134801b068612f62bd86ff0afa1a641b9c63d028d0bee07581a903924bcc0cf8191033204ac877831306660af46b182f30b920c3a15ec6d106460bea13fd41905320a6c50f41a9825607240758269003647e43b286cb0da6000c02185a90b4a1f940d481c5000e1ac40e480eb23f21d9400181df02ea3b720e2c333057a358a0d4c1c901d6215c8fc412b8256114c075812b039209fc42392f321de012c10184e703be14cc279834306e63b740d480eb039204ac13f884721de4bcc02581c486e704ac0e480eb04fe211c979819f032205bc185814084ff0d0c04f81bf04fe4cba188c34304fa489c025848084ff057c25e412b839203ac13f884721de4bcc025820309ce13c409587030f661a2c7f7412b839203ac13f884721de4bcc02582030a6613cc273831102560ccc0e490ef04d2006c1a1889103531a640d4412b81d60c440e4827f108e43bc979804b0406139c09581df057104ae075827f108e16840e490ef25e6012c101853306e6093418884f309ce0f0c93593fd2832187409588cd0bfa2b6213fc1c901d60d0c04f939704fe01341ba815f24211d1e846907d059a3f5a245d39907950e1e044887a83931d1c1c38fef0dfe1b2424581c9022a0ccc18f87cd0a8907262458747070e3fbc38186c90b4203ac0e48281033e35aa0e4c2730e8e0e1c24581c906860ee4914883b02da21841758318891707243a383871fde1c0c2d080eb04d2006c245878b0ee509361268299053628923c5c0eb04e61d1c1c38fef0dfe1c0c0e4848b11021c1c3638343077210fc914844b0f15220619283328f1704ec25f81b902ee4ab42578111287637cc27992aa8ee70a040c8819f014e0c2c0a792ac89170c44178c3b9120d07261788747070e3fbc37f87070e0603ac1e3928f0916082412694190bea112c0e4448b870e1d1c7f786ff02be0bc41e380eb251e1c1c1a1827302ea12fc9fe824d283215dc24b919085e31d1c1c38fef0dfe057c38386c90b4203ac3b983c7251e05d40b7816905e20a04104848b033e493a178c747070e3fbc37f870701d60d0c13980e705e20bac9fe824d283215dc24b916b077209342bb922928ee0b24825477381d61d1c1c38fef0e060c4438383c7251e4ff43b994188e8f03ac8fc809f0f164cbc07591f90f1601bc134801b02be02243a34861862e039c95187d782c620ea3c5c0eb0f1652fc8fc478b80de03ac8fc808904d2006c0dd8343013e057c073877f02ea0e1c3c5909710c11e2e3c580eb23f202240378269003606ec1a1809f02be039c3bf85f30e6a120437e87d690c303ac8fc809f015e09a4140800303be0c24770825928ed1f5e03780eb23f20224134801b03760d0c04f815f01ce047c3bf816f070e220439a87e906124ff43eb88078aea4a923ebd08b100e40aa3c5c0eb23f201bc0448269003606ec1a1809f02be039c3bf85f328221cd4240943b09e2091c19883c50e111ace37e83d4870f0e1c34c86a50ab603ac3eb878b294e004c35947d781d647e404f878b249a48423c5c331070f22dc2ad80eb06860ccc18f83270b0a161c74385a10a3a146c3eb886105320a6c51281d7118a06e43c5870325aa0e1c104478b944617f4859908d04220c2c82e82730f1523164628313144617f484648c58e060f5418493fc90c303ac45b8333064e161474387d7063e218422885850b9203ac45b8333064e161474387d7063e218422985850b420ccc1938343028e189c45b8e870fae506412685f513a62b640da8a3c918310fc322486181d609342c283c30ad203aca0c88610e061dcc71488c1053e27643c793f290c303aca0c85a10ad221841ea85f511832b649c78a4890c315a407585f50ee6274c0da88fd08922b3a3ebc5a10686027c0dd92d101ce1cd410182f50b92051a3e6c27305fd07264e981c915b11ece2d0826900360d0c3818633028d1dce0958a4915b24ac4560412b853e26f49f9812b139d1ace134801b068616842be823725b1122e126941909160a7c79889bc8917274c4608ac68903069c101424d95b60a7c4f14237828e069c31e820283931ecc567405f846e235c0e48509187e017c4049091212641fc3e6908e8477092c12b8f751eee0e247b942378496095c1658f6e80bf235c0e4805f0d663b541c88ea083933d44126906281d703ac0e482371fde1bfc19942378ad20724075823b21de07bc0f992f30096028c0c88199260a4bc42d0820704d2006c1a183330dfe15ec34c86af0d561f8c2f192b30fae1204209846504560c343f5817700fa022c01283c3083a122c14f8773046e2f3c2448bd0907f100435a47738d66) (q (ReplayFast.packedGroup 6 0x37c43a08f591076096412b81731e8a21647db42bb844a39fc0af84f102d21cd415d83da80bf03ac14c805f1eb50c9e00988d8857b039c12dc2ef028d08ee0af805b0bba00240454221864e090a02fc041044215ec34c86ff00be1474a2a8c5b0532003c07585c7028e18f412d8299001e0104110857b00be147437f945518b61a6490c85c7028e18f431980eb07860ab400583b91cc21aac3578025001a087c186824b087e17d411d826588264aaa11dc12501d60a6415680410772081c23d833104760a244208b728477285450b8a1d073a2802110c33301d6017c28e921900164f4c0048299001e010411082291d0e161c1b582050aaa358c2e4888484430ccc075805f0a3a486400593d3001a515462d8299001e0104743858706d613e46b182c305d217242e7405f844a079c0ec822b057a081c14c800f008203ac11d86ff0d5e1aac34c857d0af608841dc81a70a06081400993d31cc23aec02085af0b8e22bc1aa8413061a017c09e826484770ccc07582990456089415e80410b92171c1dc83c3055a17d411d824d06060c04331867f0fa60f9414481ad263a2dfa11dc33302a23a1c0f381d9040a0f6c1258013002a012c0b3816d27a6398445a85c5047619e443842fb827e04f40bb42bd808203aca2882250456079c0ec82bd0dfe1a6411081a702d2057c1ed42bda8a208940f381d901d60a64020833302d2057c0e29451044a079c0ec83b91d0e212c15dc8e10bb90ab630b829f254d0a862fe8be885330f1c020428b83260694062427f8482090c00584e9243109d69ae815d09ce0f6a12dc229034e08ac114851d0e89093e00c80ac838b057c39a414f87ba1884273864481e30024009937f243101be0dd8176809f079c0ec86990d4a057c14d4041808203ac2dd8c4300de013c07881c5049e09fc1dd818d242206ec12d8177094a3c0418c404181d616ec621806f009e03c40e2824f04fe0eec1e2818d0602087c02092110376096c0bb8275095a03bc0a7427f831a5154444424f844a08ac76e82218d321a9412641c581d6310c02783c501e20d041b283330b7601bc0c685851dba088415e8229065e0bcc12781c50776484412d82070892492422f424f80861c240a3422186820c0c10f80430e12088419782e9028d0886368832305fd03c60758c430b76013c1dd83c5031a01bc10392110376069404d8221049e0cc414c825b02ee1a6c35386ad094a0e041b3829b045209d414582cd024a0c1c021827f0bc6182430180f1080a45648aa92a91dfd0a6e0d383da851703ac020824f009e310c0dd818d0b760eec908806f034a088414c825b078a087c145827485331abc232424f81d616ec0278c43031a06ec90881a501360eec2c2824f04520f6c27883830631093e02780eb188606ec0c685bb0776484403781a50442161412d817706660f1410f8275049e0c1c225861f095e09fc3bd867f07fa180c202832f18d6494c8d9424f81d616ec037804f188606340dd9211034a088410f85850776096c13a83c5049d0a2e077827f8496053a12dc1cd013600fc0b9880501ae04aa110c0eb044a3b741ed85850d321a940d3412b8bca20ea027c0eb188616ec09581cd007a013c11481e703b2057c94684e70376021c13f83da809f04ac01e81cd01d6310c027834102be038e043827e809f04ac94684eb09d2514407585bb043e096c01e81cd00de310c0af8087066205d40b783bb07060b044728221078a0a2c21f877908960f9c02780e2851703ac127425b825600f40e6806f01d6310c2dd945b06664a340a881bb010e139c12d82290e6a0f6c011877f057a0aea12dc0eb188604ac043833302a2516c01e81cd04b609fe3bf81c884b701bc0758c43025616140b78175010e0eec94684e907060884199815128b600f40e683c503921de4127c041061a03bc224814f829e229c5e94221910e093c825412b80de03ac62185bb044a08ac0e781e703b2088412d81bb010e02240af817502de04aa12dc1e703b2073c07586990d4a069c12682050012004c04e81bb02be220a126c1e703b20bb41818043028d088607585bb044a079c0ec81cf00de310c19981510376021c044817502de1614095c3bb0e6a008c110824d03ce076407583db09e2497c095424b8892112c186412ba8ee0724125825905920364879406f81d6310c095806f06ca48440dd8331034a07e20d4c69b120501be0758c430b7601bc2f98d0f1cfe2c2c12084f109d20c949468225045606a4126c8e10393030c06080e68353081404e88b4825704ac075807b188602bc2dd820703520724126827f04520c0c199831f242220eca41817309d2174c13a921906ce0094166828b04b615d42878f971f2a1d34754428b90da456c1c6916484ff09340758c430b7606a40e4812b00f6087c18c424d81d6310c2dd81a907760f141a0822504563bbc176830306661c2446441c99cfe13a494681c883c7055c1f341c980de090418f8e7f09f213c40af8b0b0be60d040e8822504560bb41818147037602240ba816f0e12220c4029325088610e41f387a4835303ac62185bb03520d941e281c904520ccc19f8327242206eca4182ad09e213e44578709061a23040a341c981d6310c0d48e49031a48440dd948309e20f6a0d4c0eb0b7639fc27494f501d639fc278815f1a1e310c102804d06e9) (ReplayFast.packedGroup 6 0xf54184472f868218e42e7428f8e5e0a3a495d2051f3524a67af875f21891ca63948f62924f40d464a840123d5249635d935086e70d041b9492192424d947c6492187162482491c06d203a051a490c3931f05247e1668d969237453c80682cd2231245e0a392e728710a361468ab4922b01ec7b649138332489a488d12b1ffe101488e41f58ca619640fa490f94324aec515490d88be22f2485c7e5050100be7c1802f200124268df8403236d241e0d385029207139c9a24901a01641dc164911691fb142c736836091eb23d447e909307223d3a47ec389071a3d5247acf53211e0e5c85047f7a2423e041c6911c8e7f0b2488746e98e7e1fda129c00304a50f3e37a83ce86b70fec1ad414b8dd2052a478c00323e11c2e01b870a908b50c442248418006462a371c0030dc5098e001826284bf000c12f4261800609822f4c5e910810df62d1837c91df00e4a0548e79e56003a1bcc31f09d613a41bc824685b715f42bd83c7001e140a0d3c1e7034d0a8e15182da91b306bc61148d7894a31d246ac1b719911d4e109875291a73ffc83682cf225509467ea8ff104a23ce2032c00300c907a60f48cb491a32cb455288cd854a27ba464c0ad01cd2316837913504ba3e0a460c0031faa403412e8f38916f44dc83782cf2001229e5f5849917a120fe1fb883f23692266009820085430a845f5489387164612446c0dd01cd222e065888b072a0e5c661488b9d020e6465b48879b720e6464848859e0e0e647874881a6ae3b9243dc26b056121c6377949b104d21b64368eaf07163aca436c399071a3c8a320d2c30c824b3435a486781be152242ec6ed10ba4bba3f1c49709262f5a31dc57d0dfe1f8c3d5863a909f4c2442788670451213e98486ff113e5094427889305be001a433c1e703b21bfc2be857b0fb22262430caa115622a940968aaa894f1bfc0f381d9039e129a31fc63f028d215e381884e909723945ad472f81ca1cba26ec1af09b9138627082be833729640cd8a60908f15049ad862890830c8c160483980f20e0241ac73504011f5e043808900451f4e2a88b4c8f9b125c59c47b38646115a033c15300cd1d5e3ab83328f4b11bc257478b963a07a4586419b833653423bdcb4316c5066e24b8a6480cf066c362815100cd1de6a4d834a8eeb2a845578a47154e349455241a783b2069a3b9d2670fad0b760d782dc8aa3124c2a847458a1216ea3a0d0c704263c1a345c0191cc11a061618d6c8cfb2bfc5298adb15ce34945764679a23a448430ec3892249185e7c7907b04a243c2304c33f01cd180e17381228b03143401585808b77084c41a44f583be077427384f48b0308643a645678e760bfa232c00308c9151e2b182428a2b2be45a18ada864b000c6488db904ba345215ec1df03ba13a4005838284b7096c1a08155064a0af212dc341048607e42b1825a88cb119489a44a783ee129a22fccd508bd129e2bd857d0f560dca23dc69924dd11960018b9e8303000c0c0445f800635cc9ee8c90884343a47c1825522690f96285850722690e760018e6886bf000c15dd0e7225209547c042ad806e3f5205bc077016d0a7e9e2922e853308f418f863d05fd088e1ee82228327064c0d08140851301dc1234275959219a457c42598a2a14645d290b4849b0cbc33c867c847f057c0e442218baa0652075c6d101d507d628d85cf0b010716043883882ab158c11040eb8ace18f204ac67f2091019e2e7868080bf1bfc2e5404182aa039c06c832e8007019c02f80410dfe172c02180030532003c2ce859b000e17542cf8891113e03ac21e8453012a077c90c83030012003414e816d024603c60b180e680cf010402f829901d6025403387030b96166c2cf80030da61c0c007884f07861124946921900160ccc12283831076358c1af84ae80cf03ac14c804100be010c2e58707055a129c7ad86c7001e03c411f8067045207140fa83331ac637e412683e503724ab42a28ecf04af1fac03a883a849b3cc491c87f3104a0934144908316fd09368418a24838b03ac14c804100be010c7ad80670452079c07885cb0e0e1b1c04a889f049a06e419982751ac637e4956406781e2017c11f80eb0532010402185cb0e0e0ab42538f5b0d8e025410f83331ac6019c3bd85f5038a17f4512423f81e203ac020805f00860a642e58707055a1b1c04a889f007a325c0ba808b02d205bc038805b262e08fc12c8257220a0f94798854684af03ac020805f00860a642e58707055a1b1c0ba8095007a022c038931704b23d6c0788c97113e05a402d823f0452079c0b7815f291e0f6c12684f3087e112c1f7825684b30a7c14481b516fe42045bb425797c62232126c2ad094e0f947988ba111161dd211fc333251a358c27582e7058503c6075829900be03c404a860f00f60c62078c04100be025414c860f01d601ec02183b90b961c1c15684a71eb61b1c44f821f06660c7c41d848529a203c41808f211a9211543bd84a30fa6071614485fd16fd03c60a880f1038a08fc05688b4838b520c45a40958082017c14c800f01d60714381884f0b961b4c2cd80951eb60894115824d040902560048013048a02520e2c04304ae010402f83b91dba03ac14c8f5b044a227c0b481c502be1774470819f0456172c36388b484af03ac14c804100be3d6c10383b9113e16bc03d82bb2456)))) (q (q (ReplayFast.packedGroup 6 0x39c196894a8f9719cc2f345c38b86253a3bcc5ff0a2e14348df44e58ef213943e547eb857e178c16080d90762295a3efc0151b211f2e94e90988ef342bc85390928e8347ac8db83f923bd1b7e72b8f1507ea3c7235ad2351a9d18f68db8fc7071a475223ec15308f9123e2478bea8a832b8ca17897c89cb0ffc1f990a888f30b0452b85e288b31b4436c86dd0c7d0d762ac936281bb0374161435b871a0e648ed42398242190c219847919c1089e91b8433107d08363f592ac822f059440b4111841a114c11c81170af608340dc83c70b5e044407a80f901f651546048227026e064c40b84c10b82520c7ad82b906b9064e1a18f5b1b35044608b8239041a06e495b9453041a4ab408883c7001e08e408b857d0af618f43c69451044e0cc415f86b50e7d045e11c811702de0f1c007889124ad045e1e3800f0472224410681b9256e1e340c9811706b605dc9428485095612b42528459078e16bc5f187790e8225d21adc2390dfe05d436f889284730834228823909ca515411380f901ea0f1c0b783b912d63d6c2a04239841a064c0dc92b70f1a045c956811109ca0d6c0bb93c308964aac228898b220a4a1ca2882c30c822614113823889cb083427280f906b60f1c4b48725a60e224a272c20d0f1a114411484e486b705cc106819303724adc3c681170e4a04941e382290d6a4f0c893911d1ffe112c285835b1166448a392c2290e491de64a28083121d1c9610684cf02e61e34272c3c7110248bc35a9129223a0ee41c584e48ca317bc33186508dbf40542e5463d8c7a4c7a305c0730c15173606a84568b770cfca0e893e8a5b44747c08397224908361e1820c84db109c2e6420d841a08a4001888111450836114826d0c8e16bc36f931927fa449c88e8ef321760d74836850d005a083429585bb101e23f404187251f0214b4077816f1ffd1b7e114826d0e0616bca1285cb0cc21b7c9c093fd0a2a44a42bb835c8ea70ebc073470b8d2a0dda36fc3c7001e166c2ce87de8c3b2ce45a18b6485e31bbc3bc42558006095216fc43504464e7a12ad00d1fe2095479c426d85be0bc41dc888104520f1c2a0800313962aac5578a470de609b48778f5a84db156c914817d10d218747d28eab1f363d847ce8fa9005a142c13686df0e16507a30ec0b31e0e0e347844541910208a41e385af223a3bcc85d91271f02447c28580270e9a1d4c134838d010625ea178c22905be4bb42a090ef077234ac11483c70b5e3d6c440911d05e244840b8861c86bb447485d912720da0d7429588468a8308a416f92ed11020f1c2d7932900760bc400188a285e344747799127223e41b442c8ffe85bf08a444083c70b5e24ac16f854b12d20bc492b94c30f96107c22a83f1083215044ba8f0722d245d216fc22911020ee4a12889f078e16bc4c790ef12b60dbc92f82df1eb613924c7d229131b05d4449495b92b626348ca917f219e3c3c87d8955131d26364c6899122fa431c87a8507131d26464aa838b230e432487b898f84d61d4a4c6cf0707163c22408c811187d24ae4e985f513b91f2e49583991ec23e743e58f7091d750044e948e991d6407c474902c90f7221475547ef816621ea328c49710b913ee4f58b4313e9139628a87ef13ba2bdc55c8add15aa194427284fa8fdf07b437689d315661fbc566498b840e4bb4604498780ea039a4c2d193204e0b348a8496992d226141cb8399232126167d383951f4525ee5578a9b1556272c4bd8aa293072cac6a38b04930310cc2138dfe92e713ac90c4893930225cc1ca8892930345fc8c88389231125de5528ae7159e2b8c4bb89d692ff2a845a18aaa92fb2b3c95d8ae292f71bcc3f74979807a4c1a4bac54b0a823e6a30cc6110c32140a408d2fd102125ce8bd838f22ed25a68bf917b07363e6a2a0c95512a60d843d187110a8214ac4b48f6092df3c441678ebc92db0ebc056496b8b4221120a2c14523f525a61cc90ce92cf4f9c5564963871244f24afc1a7106910b621688b292bb03641614951878616123a0c54b12a21d0444283990426433a23cc47901cd25660418bfc850716ac055828292af0e8ca5549558a1614448ca4953805a00dc75e49519f4a3aac1098f60929f06bc986494d8aea44a2233c6e30d76119a4a5c0d9058925265108b2e928f3e4c1658fb4928b2cb495d8b4c86430b9c19080e681e305b4078429180060a4233bc3c705a20194973447f8cee11fa48fccdb123e36f24a1c16902be039a4a0cacf16862b8a075c6d901d5223627392e0907f35ec22a4291803622c414888fa81b3036444646b5a3f248bc7ad40d381a60402320c6410d6a100c41f492ba2ea43d43e590c691f3054c47c417da40a05f449583891f3d23e6251806e8a6f23e429b8393073240ba49fc42306fd219e80083f3200d11e623c88668c13402c49f914c81bb037406c8609058124fe1669116927b108c1c2493b9ffe44ac166910e831724ec7c1818b226124ee49d8395072e3e3249dd14707323e2249cd2290671249e18f8f6c92431be4250433992420ce2484d035124e2422311c5e10c451cfe836873f1ffd157652b83dc884715742114935926a3c9a49bc0650eca0b422b0c55d0ac222ba49ac46d16e100be017803700663ce2499c65d250504be09781b11e9924c65b883eb051d24be71e864c897712ec945830e925b) (q (ReplayFast.packedGroup 6 0x7643d98535087e04f4100863306aa178c00a82db0cea07cc41042018402190434c841302ad14d60f381d90afa15ec00785348d031abc00e463393621f1a2ffc017003a17fc11285c7094e092a2ffc5c7002e007437f857d001e087c033857b06e6092a0d1c9f113f226fc0d189f48a6b115422c88bc80cf1b443698534803b172400b83b9278625442e3801d0bfe04f4a2a8455044a079c0ec86d5061a190c4a7806702ce23222a8c55109322d922ffc01d0b8e254400b83b927863a1c2d78207279a18cc11281e703b217fc180843f0b0219140a38681000613b47939359192e33e410044ed895e1e942768b7104011a0609f8681107e190445982650332325c17d483f96a22d245968b530f1e2d32340c875066517fe11281e703b2081c22a830d23fa107c6708643129e051c3d2828f0bfe11ac4848ad12526379a319d3c3003a171c4a88e87002e147410f858711b648642ab800d0b760c0434045bb92d60c3452f883e8b034a442ac9467070511ae001846a803b005c1dc844b0c66103c20c9455044a079c0ec801d061a238417681170b024d6200ec0170772112c3199455044a079c0ec8419081e106c1f885af040e000c18691fd11c20bb408b801d0b0316ec199401d91ea251c2918c53135e160400e41178076045a319c3f10b5e0c349e193cd040e18cc11291fd040118ce9e18e870a3a161c46d8557137635b22a0c17326b108062ff8c7915a233a46f38df7187d005e100865d0402114c00b44bb95422ac41388aaa83870ffc1f99142802f08042a09319002e1124227865723f248fc25d89411e4e0cc40b7892b12fe070c0348e2089770c2437e899b04120b9434c89ab02ba059c25d895e8a83161400bc201001e171c4cd863313360ee41e18201087a112432b93c32632171c3818647028e0c2450c9291066621d433f83e70a8203940b793590006218400b88cd10c9286618485cf028e4f0c98c8f5b066621d433f83e706fe15040b793588c6715ec2be86331179285e034862093db024404c89ec935301ac056463d94322d0c51545a9942e4522100c63d25da325c33685a90b0a240c03491f906261144225843f027a0f2c9558d69132e0804104894116e2146c31045a98c7a19b464b92ed00fa0f0c1dc85c90b8e05d40af816f02d230cc189844b087e04e413285dd061616a49e192870a83190454c8003051e26a42a04a99965a20162fa8b4c8c7b2a648fc863d06261144225813d263248fc3558f2729be261c4a08805132214ec1cb8f8a953318f400786ff0b8e15ec2be869906e60c2a538cea704263d7231ec58526320f0c2e485c70c7a0ccc0a882fb062529ae00193588387020c0e14a5f812a0ba492a463d890a35241998313061605cc225887505d20bb4104863d0dbf000c147463d95562abca518ab089af23d464091fb0e961c4426b801d0c7a1b7c2914a538b9e02a21d8c1470762039a522c4b3096e12e45fb4a3b8daa0e0a514c5a1191d251e47a93590a46251c05989ae944b00ec0804a0f8896242e229861e844f089c22a48c589222f7a450c44906251d0689f83f92291139613988a0802f1b7c00b42878a1a0a1a0fac1f51c0d005e00b84e48dbf124c24684991841005e36f8741141e467400b91c684a3000c12847d9800623123d9c57b0fb10ade37582b68d8f239c485445f8d8e1eca192c45f0649215e27b885684ef157c13b48db83a2236a47dc00f078e23ea143c213050d0e1e0dd838690b70cfc42d414f8d92053a0fec35303f91dce0af87728533074414c47d9839e1f62441c1cf1105099e00182668f671b4c3d94a2397862f4c1d28bd0943b2ce4a5b8b68942f402416691148e87000c58989fb052e2da207fcb0516862c3207bc1ef0e85008e07f80f70045285652c8b4314c1284e032827d0eb128464fa8b6105562cca506c9f505562d824c3cbd51686303213bc27729050d761ae89871a71281e1809104940312941f646259c42189408a854493ff3a2c3d044598d92116236fc6df1e2d27f606c82be938f1aec82249bb86820ba42e749b987b609e442d49b78e7605da4dacfe7059e41523f3c7e727fe2bf21fed13f20120ff48a444f3801a33e42798d908ef3134c38445ff8ef217fc84c850921290dae19f836b115d25ae186896b136a11524d9c2e90646051a4d8c33f057d251e2918946935f3c741658efe935b10c49cf44ed89da0b02231c45508c60c3241fc30d107e007a270cc610bc609e427049ab97120a3a4d4c2e5041109ee2e0827a934f06341ed49a5a1a610724d1c6f30c9526862678640933f2dc4929828e933b086c10b8ed293370d0418443f5a25e44dc1fa91309333113c1894997a5e2396c9124995a19a0fdc86c4993805a00dc75b497d92fa3b5a06bc0d704d92646837913304323bd24c7c2e518c1262e12584491c4526162ae862092fb426c75290aa92f70bb41864975a3fa0a3a464c73505d623224b5c3010606007a42fc1a510bd007e00f845492b70c4c4a7c1ef044923f6112830307b5205e2e09226900b41d48a282191ded1d4e402932e8d8b01d4730432d85ce0ba419686c501cd02a640b8146814b0294054468b88960c4a254c4a9061505660ac943c82af0f9c955868b02ad11ce2398752913f164c8224859826a039a423d167071a3e6236ac00b0da9205e0d385ac865b) (ReplayFast.packedGroup 6 0x30ca11fc07d28a230ca11ac28b018d07460ae8858837f15d48c64113843e4a3a063c453018e05bc11f80c7878a06fc08980c708960f1c0a0933d0112021c36d8175046a074427e81cd0f8e4ff42c1901304a5044e09e8112847f0eec06380f501f206fc1e38753052205cc3f141138226030409c89428227044c21f83bb078a031c0c6806f078e48fc422921108f2027c04d844b05a209142ae820908760bb449187d28227031c1e39211013e4c640ef84e927120b4419c40c7818e4c2411585b5007e03d411f829f02261f5a11fc0f501f208fc14fc379053d031e1e283bb087e04e409e8483018e08fc23cc18d1a9201ba063c0c7060208fc122c44b037e0f1c908818d00de211423c8333095e19fc27f829b048913fe33f809b089602541f58df3271201b4278885a848b026c122827709e213e4322891688f348fc19884a508f23c0419c846306ce14dc20284fe89c321b427048458d4e1c2221dc43b13211f4e1b383390fa614da41fcfab0a4e3eca3f1c0c503161b149ac47d3880a0a323e3c1cf039a302445847bd878e24da3c5cb711549157649889408a4b1574292476f8ede2d3a160c2bf058218d60068972881310248b990b50592414a12cc25924e1053e0a781468b5b147c2d645ff80f20e0a2a8c5510fa5014e273805286532d345a18b2c80ef01dc194887d1295116622c842e8b5b1a844c2439f81b20e7a2cac17512861d5c36786d70d61145e8a58f2f041e437a268c4d10e110e7e4ae8a570c650e6e31a808e86f307343a9435b86b60e4c8d4431793fe20da14fc225039e1d4a14cc2991f623f341ca8fc685330a648de839723d10a661cd8399236d068e1d081a30a2647b20d1c5170741019e02e8066832301742d681ad143d03c657a857115f1016602c8017083203c40adc6ff21121ac2078c059081e106400b80f101aa35e40b7845f04960ccc6a782e702ce0c5c780883a81e301642078419002e05bc199941d211224146b640598496112422584330772005c844815b01e2325c0c880590dfe38ba02cd26906820c4c0ba8169083a1ef411d8d6d00b223820c8c44908960c4c12585a11316253c01e884481e3056c00b942504960d041dc80f10dfe21042ff40f182b6005ca1290890892112c189824b08660ee41e180f10b42262c30d829f04fa067c1998379053103c618980f1083a337c1e6936f03460dcc17f40f186660d04242819124523c046b182e701e1064619c800309161e2c1b3415b802e422412583410892112c18983b90322056c33684a3262e01c4045803d129e2384056894283231bfc31a415b802e11242258313049610cc1e1833302b6128c20e8177079a064430d818b0347000c24581a3073e16545aa8b65119e2cca1cfc39f0f1717f4340cb6529a22ce233ad28f051d17fe49f833889ff0b3427f45e7864a07e22ddc78b155516b602e806714f916562fa87cc8a83000c49c8f6c8a6b44040308fb28877267421d44ed872a0e2c81f44e19e363c4c1c98eac89af409483b448b80062972231c00315310ec628d8a1686e7087c4ba415980ca39543ac413f89da27e208bc0650eb20d0c0a3401d88c6115418682eb085d005e00b86ab06e5005e1b981170dfa005c1838303003a10f432b844f076204fc0ac9455044a079c0ec8699117a05740b3829b0e6a09e44354159889e11242b48f2702b208940f381d9117a537c2c5904517a22e5453b41598a3a056209fc759027e19d49df43b18d5e0dca0acc903089e003c2c18737032a156442f413f80ca237c3ac411786e600743578159002e0c0408b843f027e04f41d8848b044a079c0ec86a50d32069c14784e102f60c7c4dc84be891714743fd85048763019488187590c820d0c1d8822503e61a9447688bc87630d0c28e9219001a1a941324159802e007408b83730d5e0ec41db843909aa0564a2a86d5044a05740f3830d03b2253c464415980d21a640ab864102b20894881897482b301a434c815702b2240c28e821f251a236c39b827d10ee4d621d8c373002e1a64352811708aa135c11281e703b2122c36a815d02ce0c344a7864302420ec4464448b802e135c112848b12e9135e00b801d043e147408b83730d4a1cdc73785ba822f112c186834106e6005c00e86a50a6a1abc2a0894f11c2089417681f7117a173c2d683ad09ae045c9ac4541886600741b986af0a3a515490c841d001a01a42c183ef0ab2239229ac443003a14d2245c01d0eb2005c18681ef091514d63ac844b1316122a282c90300d21cdc32288bc89db000ca638b6689af107421987bd051d104e79c8f8f059a3dfa1b9c01d0b0908063f188a680cf06d42ca401d802e007403386570b8e080411281e703b222f21b5cc97144908062e387fb1179019e743801d0cae197421e800f002e112438183b9089e0c1c18186470b8e019c28e822503ce16040ec814706d6325c5128633051e000c100436b8a3a08940f381d9040e0dac1b980030a810dce28e85050b5e0ccc0b9925509ad0dae0a393c30b5e0dac00184ed26b10dae0a3820186662a6443a92550bce1902033ce8706d60cca00ec5c70bfe005c00e86ff077215f42bd800f07861a04100822500ce4a3490c8373001600341868e61087e1aaca2a87fb04ca19045358a9884031a0400b801d0dfe0f0c2ff83b90b5e081c0f3821f094e))) (q (ReplayFast.packedGroup 6 0x15649018177076e497a024c0490886035c2ac8193018e0efc51d41938092035c2ac844309aa12ac11f86c50706002ca2a84c1087608ac0c9423f81ae0ef40348049075e0ef4255823f06861d6421d8d9a847f012406b85592406110c26a813b01ce08fc6b486d50709070e11f80e681af12ac0b7818b00ca222c22180490e02070c6b480d711ad070e22180490e0212ac0e190db0e164e0c1db837e8387051c85884d5075e24f400584c081d7105495a866f0d6102b61fa81c30e8101261e2844f06d604f41868313009210a44704049888612ac1b5843b015a1974029842f0762012416d40ad86d604f46c086d5066212ac214843b001e135438084350da619c42e68247002e057407383b713324fdc056852103de03aa21ac4ab0e0210d221dc7010dae513c21ac0170d610dae22884ab078a110c1b5817c885f05bc3ae442982de51543ae4277a5d209dc0a3441fa4d220e40bb43ef992e05da196c4a502a619cc472870109aa1ac40bb83b71a55037619680dc873f13ac27387df19f10e6e929941d275d07f697491a080a301440fe4059878e01621bcc06528561d621bac18527910dc6153834a865f06bc45d414f8c3e1a540a742bf8b22132a14dcec10f361ccc3e4854d017509fe13f86f71aa109fe57a86f115ed09167b689270aa60afa003c3c7048a275c003843313b109161e383c313ba124c475400787860f1c4ee800713c61bfc2e58fef13a6167c4e6935313aa1fc43e0936106de0dc447289da800f001c3418244800f107c84483c70e06172c7f7859f139a275400389e3078627743768449285e13143fa87f10fb61f049b08d9d06de276c6f983cd07d610944e792d513a63dec4de40078e06172c2cd8857078e003c0038ed9125509161e389e313c218b412283c70ff20f0ca7789dc848b20c4a624241828e0ba42f1422180561c5a0fbd1171de2086483541a3a57e529a097c57704fd04ae39a87be824f201c4b34107885e1152014d2990a2d00961e38029004a041c181945502de240c0dd829a820f00a40b981bb06f2009432f8657018a091441d407b8d924fb2012c0c7061a00a40129455078e161434c86a5129e01ec112402586f200a4012803f24324844274938902e620ea012c521044a073c01480c706ea06ec0ae837906ca30bc0b983c51e1a360436a8207078e0c348fe82ed03ee0cbc19885d50f5609041cd86e71eda031c36a80e5078e02bc11a8a99031604ac05a803128860884249812f024e009408381a312f90cbe1998709065e09321bac379005206341b2839f039a0dd21cfc37906ca06340148225039e0dd61ba92110136008a1cdc14705da208214dcf0d053503ae07582fe86f305bc014403180062ccc0188b6086e7238c14a88fa86af1f441ca912c869f0d5c3aa432f82aa0d8c0a3427f8aea2fba03dc2ed0776294a014c07b078e48fc014804f831a01ba014c27f00f60f1c01480c701861614112804f06060bb445e806506e509fea5f802900f60f1c4a7809f0186036c03480dd065e09fc147432f818e0c3214dc9a704490886110834f1665088637c88d8832f1dec59b40e393421074148407b878a01ea06dc6d30be61d9203dc3bb00f6030c0608029044a073c063852101c60c0c32b865f087a112406d81f103e605d44a187d704421fa406f8641032d036e06383c7073e057c0ba89430e6a048c06d86df0c822a62071c029044a031c8fe80e283832c4c59c829516d101eea5f807b0052089417285e9018e47f40c6832f03821c1414d432f80520894063807b23fa0b942f4898f124e09fc224899f065109fe03288ae80f700a479a828f015e000c03d40e386e6000c11a8c790b6e102203dcde718f22b44002852708b900a6014945100f502fe2678f2680f702fc0718029251a13ac01e821f039a0304061827f083a037c3ab8333010e047c3bf83ef01ba171404a846100f509fe01480bf01c64a34275803d039a030c0608757010e047c3bf88b301ba19041e28197878e2a640018c6f1235038e014928d09d600f410f81cd017e436c2ea827f083a030406180e3086a197c1cd40e3818e0c3407181970acd09fe01480bf251a13ac27483c5018603041e3815f039208fc320922d1532537c92e80030aea14f211fc429116502fe0ba8028816b000c06383c7016900a611f818d078e00a428e923f2432107400687370b0a01a42c1847b117a15642138b0e805300a411f88f924223c0419c4029847e23e49088f01043e081c05f83f1015e138429b836700522edc02b87270f52004441f8fb0817f08fc0c681bb00de23e49088f01095a3c341f8821f040e0f1c057824b08921de416c804309c214dc1b3832f004e09fc4d982cd12521d7c05f915e865f000c2708367004e0de41ad8399065e1ca21bcc0270bd6015c39187270e561ea404280110a690cbe2db8744853f143c283914c847f06341e3806f247e0634037921103760d9410f84cf053e0ccc11f83030cae197c2578245266211bc92a925306c60cba11fc333099e031c1e3830d09a2115400f86431366091411f429f831a01bc908821f018e0cc4252869b053e3c0411f88ae853f133c4b5429180061dba122c423271108fe0328338846b031c1e390a283433c942a140c78342031c0b7828a8343031c11a807d0112091406381a1034a08fc2ca424583ca) (q (ReplayFast.packedGroup 6 0xcfc020412b8dba04aa0c7c18f0859019e0c884c300cd012e02584e48a0b4ca4248c3c7092113fe47e822a89db1b444c04387839e0e1a270c341119109b61368264838b06ec0e2448f921a3db2243c487091d10b60cf842c89a3005c2e544cb92b60c32255c0c7004a0c22248c58509220cc49aa44918b0a52fc198924c891b089418944898006234205dc1b5267e02ea1b5d46108da13e478083ed02d6037a002d039000a414c1ca904d099e3b1c81d9051000a414c81c836b201e11ee01685b70a4e255c23c4005891211ec7f2900f00060dac763822b000a02bc8fc448988f63f94807800306d612248fc80af000a3b1a244cd0b004a005a23dc51d20720daca288f47071a160c2ac9042800b4144002903a86d73b1c1b59053201e11ec7a3905122d240ea23dc47b20860dac829838b207111ee23d8fe5007a0f1c983436ba01e0dac763821b20a10dae828900f00063b1c2d7848906d63f92244c48928a23d1a244cec70b5e414480780b32072227481d447b9d8e41442d7900f00060daa23cc50b0436488c6ec436b86d640ea237c55908da357c50d801907da152427586a30b92359a230c04728e6511a22fc68f1be60ed4368936a82c31c1c40d404d83ce0764025804d02c1088e37f857b078e003c2be801708be4d7408885c703ce076435786990446241a22fc3c7002e08aa22cc11f08b111761ca8962887705144254435a1823d741cc90bc885f444480082cd226d09de0398276885312242488af8883f031c0128312881f00941154021804201f4a28840f004a10560b78c32881f112401080c706250086198802087eb5144469402187e249341fa80af272e08a418a802087eb10cc0f381d9249a112435283c701820fd42c185050b9e0bd44a143f58a3a08ac3de835582de234a010c881223e449c7798021223903761aa80dc87df0c9c30543cf8d52105c43493c31d0e155468f851b06ee155c44d432d880a1b9214bc40f1fbd012688d83cf00923e640598f048093446c8b8832d0b6e45cc1e782ab052e16bc057800307de1614024886f16090fbe455924c865b0cb4843911b22e2085c286800322ba18a43a58711187e45821e7cf05065a421c88d800322e200148b043bf808e4bea1b5c50d04322042110c50d0432011c110432da2ba0cb47cc945122e60e540ba916c865b01f48ae8399072e211c8b9916d0a3a37b218bc46d1cb50c5633b8f5a85bb1bfc8fc42db8b0a0f1c00b424fa2963bec18b91388487051c1bb93830f7507fe2f08625268106fe47f9238817702ec298819080bb01741a54157808a082c11041458786012207bc51302890056007800d002a325c2b240e3936e035e64b82c481731d6414740a980a6147c42a4049876e12ac06b8701009213541e28443087202a41a181ff1ad2107c41d800f089e0cc464b8243049e0cb405c85d50d62115c33792810a06148401e80f7251d02e606b84ab009213541e28443087202a41a181ff1ad2107c071845102ae0b6c05c8093178603bc53a415782ae1c041e284430872113c05484ab01ae012426a834303fe35a420f883b291e0c542f78451037e02e40d9809306d64c343cc881d05ba2a249258a8485bb12ac06b84510e02012426a83c5088610e41a181ff1ad2107c1968331089e003c121824f11260c4c9ef858b0c9e2cec16e8b3c86d730049258bf8837f055c38083c5088610e422780a90956035c02484d5068607fc6b4841f1076523c18a85ef08a20cb4198800f0486093c449831327be162c0df81af068a1e6440e836b0c9e28b451c8a43079e28ca1b5c43908860f144f882dd13dd055e38083c5088610e422780a90956035c02484d5068607fc6b4841f1076523c18a8331192e35042f78451065a1dcc071808d033e028c05c88930626055c17f862705b60dac0dfc9bf138a06fc4e4436b835e333c51782dd14690b6ea6d89c281731c041e284430872113c05484ab01ae012426a834303fe35a420f883b291e0c542f7833100fa038c22882db06d60ec437880b910620efc07793f117990efe9f88a7881731ccc3c880bb017204a453b8a7914f629cc246883c87632f540778a8086d72f4c0778a7e865b4fdc4494315868601948fc894f029d0b6e0d980bb0e620c520ffc0d70092135438084ab0f961ac40ff8c3103320fba127c04909aa12ac0c9424389e213a49c187fe832719240c940e3a09613b4819838f205d02a607181e703b2114438084430662113c21c83c501ae1d64054824f27062614121851f27fa08ac0c08774849f079c0ec84d509560cc406b80490e021ac4337893b12960b14025824e81530f143ac80e308a21c042218331089e0124189898f061a087c176828f03ce076434a93830151038e227844308a20f1406b84ab01c61b7486d85ad044a4eb416d40e388a21354380844309560cc422783c501ae012416d830d06260d0411285250baa1ac419690b10a8e1d641a087730316038c173835792360d5c2d442db8452282c11fd129224a0e5488e415783de2322071c2ff04fa117c00a85dc81af0f0c03480490956055ca28851d2432003435580d711ca26b41f680e326b1055e1e186ab0d320edc02484ab078a110c21c801700d2055c46980e380ca0f0c35583310092135425594f30c82038c881916f0eca49340c9c0b702ed035e02484d50956) (ReplayFast.packedGroup 6 0x16b6001859a8a0b137c27284910a0a183c68b803b26711396248801728a2000c2cd822b23f1137e63e8e4b1d2a13946a593370f6a1d4426f8d8e89cb36fc00184e50b3712e425983c307722d02272cdbf000612e425984e507760f145a044e589ca3a6c28e8e6f1b2636fc2c185591cc6000c1bd87b90ec2207c13487588acf1b0c25a817f03121adc2598b5b146e0a8c60e44e598fa159c6658e2b0a220e2c731839509ca3a222b3c3991c5514be25c84b72621137e0018dbe86d3000c01c84b9096e085402391fb09be0da2272c02d02e200142728e7707f64c9c38a8bbe88c711ac4a2428d8cd221ca110c1b9018e03d400a41ab85920b3c02441919e5a42bc11091c682630a340988269008103665b980d90bea0f0c5c240d980822dcc5c38a030c562e1404983b71701010606385670082064423183c5078e03642ba83bb03561be49868ec10f3616443fc84cd17e5118e1e283c70ace010406c8b43181506ae0db81af151906462b38041154a0f141e38b4f0df2031c52d81910f361fe49a98b4c81b3000c5a782a7154901062b3852f0082036400183c5100903660d580d9043e031c32e849c838b071490841ab844a027ca47921081b33bcc10380af224e44746d98047223d0106297801b013e031c0dd8041078a484401280891dd207bc0f881c50fae20cc0d580d908c624ea020c59503e206ec04f83c706624844043817501b61f5c2c2804101be08f46a78385004a224a2cac025045114be2b383c50bea2e12069c1470ce614ba062c0c701a600ec06245678b2a2cb42cd856717a1166e0018bd5078e2f4c0a2861f17ae17f42b98dc48b2b16542278bd08b2b2cb42b3c3c717a615d40638a770362130c00183bb14451586001857316b90ff66ec804719e50dae1fe836b0d9a401a108c1f3042111a63a38469000a0b240244469859611a22aec55d25d10dae1fe83f70806450a065c0cb06d512ae06584aa8a27032c28944e581961392237c0cb08dd034e06580d287df032c1f7440f8196103a20fc0cb083d1576065860a8477032c11d40a9819602a20a7c0cb029d090e0658242879f032c1e7402581960092120c0cb0481037606580dc8643032c19041d18196074203bc0cb00ed155e06589fc8aab032c41a44bd819612f21aec0cb06b908e606582388aa7032c3f5426d819609b2239c0cb08e513fe06584fe85bf032c16f418f8196063a2a6c0cb12bd099606582648a93032c4a54547819624f206cc0cb01b1071606581c48a7b032c2b04535819622ca298c0cb1285108e06584228a5f032c49f4527819618ea292c0cb11791486065863e8353032c0d4438781960e1a0e4c0cb039104ee065813a8a2f032c45a448181961202271c0cb0cb5130606587b2897f032c39a44578196138a047c0cb011d0dde0658376882b032c2f143dd8196173a0d5c0cb03550f6e06584c0873f032c25f41f9819607e21a1c0cb08ad016e065805a8683032c1ee433b81960f6a192c0cb0675037e06580de862b032c4244195819606520a3c0cb028d039e06580e6846f032c11b41c38196070a14dd3fd12fd0a2ea47822a850f2afc5504211a4ea1b1a107c2a5054e27ec1e38b68812706cc155859101260a6c2fb4209819622ba079c1a7045103ae358867301d50136026835b01e50136899804d01e7452c00b93fc809b032c83b8029040e0e641ca8f8b228a0134038901502e2407480582cf229a4ff43df865b028e1a7c1649117073e03ca0fac43f07d500a610481f5050e083c1039319073200a2107c1f50422086c10790d4842307d478c82111dc50a1e14381f50412081c1458211251e3a8a145c209040e4a3c758428783ea0824103928f253507d61048207050e07d49478f8a83eb0a1c0fa820704124a5c98c839922950a1e0fa82070412084c143928f1eb90a1e0fa820704124a5c109839926324302118c5df0bd907d611881f51df508c61048207263107d677c820903ea00f453883991de907d610381dd0411078610f839f03c107ae5eb857117a507662d094a4834b032c35481f482af35946154117824a055a065c1171b36045c0ec81a50a56311c022828b01963454143832501061052065c117019608c40f5428b822e311c14581a503b2084c06581e706820684323830b044a08c400b88868463045c03e816f291e08c448f428b834a076410980cb068202bc06394490341045e37086cf034a0a2c03e816f18660c54a2885cb0462076410880cb0dae0d0436e8117291e02bc063830d0c8e06846258c39059a31ea18ac1d903ce0d0c1148314867f18bc4d1428b867e1b5c36786dd0a2e0a2c08b45178dc21b3c1e384d0867f07640f38343045204441458a0a83d71fec44341a5819607ac0d28173072e39ea0d2c1a51a7e33fc19f8e931bc20b246ea433f834a34fc1678cfe834b07ac03e8db50dae1b840d286cf0dba1fec90885cb022d07ae6da800303b20cfc1a18231197a37546878d8904d607ac58141a1808a00b4285852b0341144e28d87e106ed143e1e380c7149d1436059914a800f001c4ef4507808e14bc107946c89cb102c1b5442d96260a4c4fd438f968e09bc589435b86b60e2c1c791b706b60e2c1c981751f61038625684a501c10d6e2168fbd0ad20d6a216d1a9072a05d48ea4277834a09da1b8c50b187d06460d783708083))))) (q (q (q (ReplayFast.packedGroup 6 0x73ca328559268e11d426f81a680af033c02b8011081a177c310865d1bf5033e02b8011081a177c2858529266e1c344048621019e191c32e8d2128b23142067c06f002218849358647040e150a02bc011081a015c008851b00de3a3c1ad8395019639f202bc0110a3e146c274840d0bbe01bc99b870d0f42033c6a288ef02d6397492e925f00ae11dc1d7840103860594683416b80de0e240ba8e82819f01bc1c5839500ae05d47294057a66e1c3440487a10f6a1c9c29480110a3e146c206806f0d8205fc0c386b7019634ec01c88ef0ace516410c8739188900060008011019e33ac20d8056819f033c99387cf0f5a00040b540cf800201bc1f8805719d60fdc0ba8e1880af00041e6806f02e2015c06787cf0f5a05ae2978c5680af039400884b5096e12cc6e3920701aa39646708057283a114460b405780de2894675400180020fcc1fd83f1079a015c19a80ce80af01bc361817f03121adc1c9802d0a5e011c3da870d0e4e1d4440483d703fe338c67d81d302d600f466882191b1e0dc4151805682d7133c03784b90966069467082d502d614145d742d5802217bc25a817f0d6e12cc5d9843f087a2a4c16a8c1e82d70df40b5845f08e601c408f41a5899e004425a84b70966291460b83b9034a306468385711ad2306a0ffc06f002212e425a84b7007605c46e881d3240e035472c81ff19c250740528bf487af01bc68081711cf90e4e0378c3b02e231b2000c0010f421c341ef4001896a12dc19a83d907ae000426d8360866b1f3c3d683de80df01bc267833507260e5c1ff8cfb084e0e4c73e84031c75109e1c9801107e2109c20083fb1cce177c24f851b19ea37d2213c3ff07260cd41cb8cfa80df109c24f80110d56165c037442780de004421386a90b2d109e03783ff07260cd400884b5096e12cc1dc843b182e0e6423e8d07075a135425686930d3e301c0a38427270d135625984b5096e305c21984ae887701bc1dc847d094a128c03783b9090a12cc236927307fe0e4c00885ef0d861af435b84b31a0e39149c384031816303c2de927b0d0d01be1ff8393066a12e425a84b317f615fc1cc806f08da128c2528bf308764e1c683443b866a1354008406f897212cc25a8bfb02a60ffc19a806f087515fe25a84b309722fec1c9833500220e341cc857f1cba128c2cd81a487ff0ffc0b9857e8b2f0ee42c2457f87260cd41c683971ca511f61c9833500220e341cc83971cba11f4729454797060e0a282c0110bde12e40bf86b7096610fc21e8a8705aa2ffa26fc51b0d3a17242bf44d58ab2166c32643ff82e60cd41ff849f87260cd41cc83971d05126e72c93410662242a23ec6a90b0910ee2cd83ca837b127c0a981bd02ed0ff63da83fd0ea2020c6c74393866a382470f93370f5e1edc1c98e0f0e1a20242948c5707fe354c71243ff8022146c2ac859b0b050e4e008837b07260e446be8e251c32146c3548e7487bf4cdc2978c72866b32941ff8c83066a04f464f4335802214146628395197232a461a852f0f621c5426783ff1906106c19a8cb30876115467092071932033e2ec80cf07bd10ee008865d193d0ffe65283ff19720e546628011087632bc2ac851b077a324a1ffc3ff082e004221dc3ff002210ec20b8cb888770e2465243ff997e0ffc65c8ca9194a100420143ff994a0ffc1fd8cb3066b133c00885df087633141c58caf082211b419a8019095e109c34f85468877133c2ef86a9125e347c3d285c706ed0ffe1ff8c34880711f46dd43ff99523294297870d0f4236ec65f401189aa137c008843b07fe329470c840302de33aa1ffc43b002213541ff84de8877004424d859702de004424d85ad09be171421d85b519f5126e008843b09be12d42598e251c321a142e687ed0935173638685ad0a5e38222dac3951a0d0ffe1ff85b502de32e22e2c5c50b9a0e5471d45cd887639122e2c52f24820cb22d6c0110876159c62b459789aa10ec66283951971159e636839518ed00460ba80108a430e2c718401189aa32940b98c8309aa00dc26f84051952004465f44d5887613547128e091c3e315c8b48da089ab135426f803308760e647228011080a0ffc68381731d05135621d83991d1d10ee26f843b0b5a13542908033071a166c9658e4f0ab2160c735851d1a6a38d46338529266e086438685968a4332cc965802d1869135621d84d50a0b141400b8c9e8a0b12e425983c5077614845a044d589be16b425c84b5096614142ac859b00d20e5c26a83c507764e245fd8a45112e0f842368bf30386059c2da44d580d2005c26a83b70ace11b46fa44d587961b14221843909aa14d22cdc4b909660f1c2cd83b90786020c51345058b5a0e342e285050b3517162d6838d0b0a0e5c3578e528b5b12e42598e1f18ae378c00b8025078a0eec98c8add0432349a290c003192514160018da8877b019400184b9096e12cc2c185870b5e172447d85050ce6148459e83bd16a9141625c84b509662cfc1de8b5a8023004423ed241266d10ee23e8d2b077610ea23ec43b08fa161425c84b509660f141dd88e517f510ee23e85050b5a161421d8d2b25e21d6221dc003096a12cc21d45b587fe101467d45ad88fa16140a2856711ca4c1c00b803b007a234a23ec3c30b5a137c25c84b5096605d40b78db119ba100c1dc8d2b148a2fec5f983e108f9) (ReplayFast.packedGroup 6 0x5cc2ea802100c647e416e85ca80c7004c0b990db02ce011490b8021001e05140318aa5169a2cb44f7834d0f261d9c3c48087045e015452d81d101ea03e409a85c1014a036459d814303ce0bfc7ed4063802601140b992890dfa03ac0564045802605bc0b98968802701a4001833100261b2436586fd0d4a1a9c022828f066201a400986c90d961bf435286a7008a000c469806900261b2c37e86a506621b24353804500ee434c0318145131e00a4001836b0135018e13e80630006234a03bc07702d20cc403480130d921b2c37e86a50d4e011400181452896192427c828f21a615241b582730052026e20e894080ef004c352806900060cc436486cb0dfa1a9c022848f01d20c4c0dc8177033201dc147404580064a3c0ee81df0016003427484eb048e0b1415d8313095206e427a891302ed004e0348003016a004c98c81dd03be002c2748045094a0272022c01303ba003419881df09d60b1400584e9048e139c0049319016a026c010814519be175486d85cb05fe21bc18a4013816a026c03480030662008402280dd19be046400986d9109a005c17e4013a94e00640098525270a0d0c3df893a82330374022809b00d2000c2ea86b10182055206ec045016a026c0348331004205140b686af01ba179c119819f0232096c1a1846881bb000c91883cb01824e62022c0dd016a026c034800309ae01a4128816b05b2000c1988f35051e030416789b521a63d2c82f8ecd038e14ac8398061008a0d3c9e540dd813601a400180c1005102d6034800301364a3c0a28021066205a40ba80b501830a3c17288d2816b4a3c03e8003005202d42ea86b10b96198c33985f304fa0a3c46982b301ba023406089d3158e2b5c5698149156503060608af115ea2b2c6278aba8183000ca3a87930f120304a1989d0818305e492c8ab6816b000c947801711a5026e034800301364c64a7288d28137026c03485d502ea129400180b500060a3c7b6855f0489026e03480030662105404d80c10d3619d4001818a82ab1b440aa82770501030619880690006105404d86b102ea1294060411f897e080a060c28f016b07740ef800b09d202761c28338813710540019319051d01a61988021001e01a48fc8f5b00ca0b744208699097a149446e83110a66068a044c9f5054a2aaa034c331004205140348089051e4c640ee81df001613a4123809b166627ac550802909ea48c49788453166a2cac2648a5881370a3c0ef84e903ba002c123897f051e4c6401484f524624bc422984fb168628543328b4100aa2482044c33121a62dc4034808908922cb2044c14500420cc415990d31ad202240d983450f261e24a798086811327ac4fa89e913e64f5c1a6406980d20cc41f88b7121a60a3c0ee81df1e4e00342758a0080d305140348328810f0cc459282b321a649646b48b4a80d30cc4256868b134a24ea027cb711289008e4ca88672199008602780210836008c0608531009e008430a80c700d20c34011808701120f1c3bf82ef0d421a5427b84fd11ce4bdc0a34069804603040dd804f004218441988549291e05149fe828b1146000c39f40218042013c04d80230182021c04481bb0baa05bc198815f0a620274034876b251a4a3c3b284e7110608a204ec5d50956107c08c86b30dfa19cc16f406980460304298833102de021c04481bb00d214043bf855708d101a6198802302de03040dd854908d1008602780230d560082027c023018206ec1e380c50662013ca2880690a921aac248828f081e1ef2027c09b03760cc401180c1018a021c044804f0baa057c298809d0efe155c05a84e709d219243b288830b2a4a3c3de828e816b013c01180870112030429881bb018a02743bf84ab0662155c9468468813b07340e9801b051d013e0dd802301820314063948f009e13bc0e9850100361884241809d06121cfa04ec1d3039e197417c404f804603040438089009e1dfc298404f8046026c04e815f0c1a184c37e8023018206ec04d80c70112523c04381c9023e1a5429a8d69009e0eec1c0824300ca19e204ec0c727060c346ab8892813705d4011404f8612138c11287e50161008e0278173077605c400d804f02ba0cc400183c7028a484404f809d013600c405a802303620a4424994d1098e2c8c5828b2b0fe21f0c3e08b3126c20dbc97f4171a42206ec05087e2809f05c4027401b8036000c1b94171878e12942569211031a027c7808889067202d414880ef0a6d03860708b7082d7000c30b4165937e1bcc0d8860113d606c43cb8538819f10f4597406f80062aac5b082a71665015e4fa80c714c100461e3800f0022015c30686910a25015e008851b0e06194c1ee858680230f1c3368703002e198443c863928a208ac24081108003000470480010022015c677401182d6000472081650022033c71a840d00de38ec66b86ab072a3912037c001002210342ef816b0cba01bc68f80cb0a4239120b5c0011bd105960008c5c819f0fec999883680af05bc03740018002015c70a8dad019e34d428c836918cd033e00080571b5a033c72781651ce2319c297870d10120eac73541658022147c2ac83bc819f073400080571c2a00441c58e71079e0e24733405780ae315c29787b50e321ebc3db80cf1c4a1c344048da10756387a067c0110bbe01bc6d084e51afa141c1bd8d5b1c1e)) (q (ReplayFast.packedGroup 6 0x2e40a28021016e004c30a8c8d0006019c2f78a2101ae18aca5040d7804210cc4f840b9802602b430a804f000602d40108c8d028a019c2f78b331442111a05bc003141902d600e805e815b00740098021001e02b428f86a10d2a090a056c01d009e02b400940b182de3db2056c6a10d2a051c031c22b044a138c4bd401d803a004c356806280d31ab466f401d80d2013c00e84eb016202d40b780ac816b013c0b48021001e004ca4785a70b46186441180b50a6214d4090830d045502d60098021001e169c2d186190766239464b8d5c81630cc401080d6815b00840078013291e169c2d186191046019436c81450e7e0c349fa8454803b00840078013291e169c2d186191046051429f816f0bc2019439f85df0db20072034c013015a523c034822a815b01a4032925680d3011403186d3009e004ca4780690b4a202c24e406982d2057c009948f00420894058822511c2016c270404f815a1b640098069009e057c34a86a1291e06e405a822502720c3a05ac30101620892056c04f0026523c034843f00261a841a08695028e0c0418386450a660892039c073055a41ba039c039006a4002034c04f0516004a027c045002600840278d6f01c21a84183844b001e4e0c054806380ca062a027c0450372004c02780e1060e0cc4225938300c6064c7b64063809e011400980e1060e1a841808063087e053a031c045009e06e4009934902ee05346ae814500ca008c194404f827a08aa022c6ad0025007e800900507164032009c04502e60114357804f0042004c3ac804502ea007c92b4013803e004c42786ff008a12b4252804f028a018c2e5816302da1674034833b022101a6503822680c71abc022c01f002608ac022804f003e008403180690baa0cc402f82c10eb224ea034c04f00c6007c00986a50d324df400480f3040a08a2031c04f0042003c03180690eb2019425e406980c6514400f852c80c7013c00f80210baa017c3ac9257007a4474892930707124482022c06302de008402780690089018ea2a806280d3007c00986ff1912029c2e5404f803e013c034807301720382039c0730026007c0569451045501ce1988069009e007c0098021001e02d42ea8073016e09f2039c04f066201a40dc92a311ca02e40c984f900e6112c11083ec80e7008400f8069009e0cc495180b929e6190403940b982ba03d407c85c1027502d605a80b9003e004c053804f00d2007c06e80e183724adc0bb40dd80ca0fd205cc069003e004c010800f11ba02de91381f1033e028c10640b580d206e4027801f0026156c92680b702ee029ea2a822a80e7440c33c406980d200840a281d880d3013c039815b003e01cc1988013109e00840078145044623740f9852708a9018e00f822b0025013e357923100e5007e00f80a700e5007e053833100c6007c03480130042013c18081b9016a1a9c2a980b8816b06e40bb817b0171013e027830d0042029c3ac8331003e01a414790d305d20b9c0278069028a53cc08340a78042005c1988063003e01a4010814500be01942ea85a1090a12b41198f6d08c60a3c0708f2680c70cc406e80b500c6007c0098021028a0f2c05580a681bb007c034828f016a018c010814511861d6205ac063003e013c0348013004214c409c830d05ce0564147406380c602b637f80b4803f007c37f80ad28a202d6a7385ca815b007c37f80630b9601942ea859f094a3eb419c409d9f922f4200fc0690026018c0a28021043e0f2c9cc8759013a02b40278331008a1294353869b02c60ce41d68f0104820e7c00f40ad804200f4983928d192e0cc427582c502ea0d5a04ec013043e01a401084ad083a092c86d85d50662434c17f819f19be25e41da404f80c6195c19880130042003c027949d013a0de40328209032a19bc3388210813b013c009830300d2027414786fd0662051420a90d30baa16940ba94f316e20914194409d809e0cc4009809d014f263c112409d809e01a4147404f8662004c18180690042087c02782c1013a0de42d4891b072a10ba04ec5d504fa0a0405181fc809f195c02780650351013e0098303058212b4252804f087a026a027c4ad090a01a4010814502ea013a04dc3e90c6a0f9a027cb71121e104c041804e810f021c25f8224810f127447080e700ea25b2034c02100c601a40b781730baa50ac0228073866200840a293be80d3018c0b985d521b60cc40b780130042017c034935d244213ac710813d061a0bfc0cf8159031501a603181730baa017c0b78013004205cc09e849d008b1d640c54013808a018c03480450042003c009807323f23d6c03282dd0afa15ec05580a70d8a05f40888697046d004e0b7801280d3004c0b780690042021c04d807380e6004c90b81450535026e8fc92f31eb5021e19880450ab6004c14494a7254604ec36a84ad02f901ce0228013242e01a4043833102de059c0ae852500e6039c215813b0572529c9c282f507dd01ce1988013008a05bc0349217057201cca53408780d2004c90b833102de021c15c86d9000604744268269224e3e0485d8ef312b24472043c003242e4e841e04077861e1532034c04500c7008400b40458026485c0b780450662059c0b985d500c63db403481d101ea03e409a85c10bcd01a618483130d661bf42ae82eb02a9018e009804500c603ec45040638026) (q (ReplayFast.packedGroup 6 0xc6205ac0650eca0eec91480b9131a3c3204fc3c5018e000c0a68a608083112404f80b5003601940dd809f25ce07c447392110fae037c134804102ea190406d837682e32c541558b1e82db000c50e416ba51e523c0124167a616527a0b2c2c91d71056e2e98e9882ab1db4a35415380260b6a0a7c41b0026335a0a6c0c714b24d4c3fe879d018e1e7c52c4149a0f20b2c88c41418072264a01ac037006a2a4209dc6f50dde30a209ac3210a9104b602d88e1064d01de214807715e504ae32f87088247051c1918342819750bc57c849915c502260018b06809f407c8148fff0246013c8158ebd01963cf404480b304360e34811855926f604ac6d98047204104ae044804f20560fc42378be28247032c79e8ebd0b5e3ffc059821b113a4082065c1750111013e4a98ebd2052013c3d187111ffe0eac81040b78656091a044c0891e7a409c1cb901e8113409c80f8089203e409c03783b91a560e248114089872a40aa037c0130b09013e2888361009e0fc4002901f07320e2c1ca8f3d2046409c038901d202a0ddc26790211d7a40a42b48fff0b6e11ec23c805f0746151a027c5ef07e2407c5f188e907320e2c79e80cb2045006e001804f078e04ac044806f1fc2013c1e3801b05a209a405b8449008102de05b82a70112000c1f88f28816f006c00180b7019f113c59940b7800604ac02783c705a219dc3de827300ca06c425887f50f06033c58a93cf03f602dc6ac8386819f000c00d804f0cee079ca0a80ce816f013c33b83c705a21ef413992108037013c0448003046a022400188a30006019402783c705a204ac05b93cf0cee1ef4139801b054e02240378123036214ec40681c5165d04ae02780c7078e000c52c8a47054e298a05bc04f078e0224037867703ce000c05b81231742322a091c003299502de0018aad163e1a345b34089878a013e04491f905ba01942e5804f011302dc2448449011102de8fc8003016e04d405b86fb036e13343fe879d0246000c55880b70112114c9f08a46824702dc044812b00061bec0db84cd054a1fd43c180290246079c09d9415087a27c2091c06523f21c0c1ea8663092a172c2b4860710b902de044800302822ccc4f58b390dda2a848fc870300ca172c9e1845314b201549368b2f0c6e048a044d1f900060224721800301122cdc59c80b713d606d40968a590bf628843bb412d8006022459b80b7167205046eb8b32811302dc001812d1562000c4e581b302820224a608b5882870f0c451412d800604b40a08088825b04ac09680b682830f0c8fc413b80062a7415289e6816f02dc2258488826b0f0c044412b8006083c59c40b7800647e41e183b90626228c08c93fd0256086c44280b7114a3aaa095d1950a9625e41ad4123a3f2019426885cb1d0e006c00183dd0a0614749fe84ba806700cc01680391d4104764b78ed082334c649fe410f836606b452c40f3899e37fa075c41700b10376371927b1bd5035e89a87d1225903161f5881924a502e62488764816f3c1c7878885055d02d60dd80c4815b06cc6994077892e2bba008c453078e004403b8771016a0ee44d4843d192e50940568303024614c205ac3c70cd901de008928f016a0f1c38188410cba325c33683b9087a114c0b780770b4226a42988603051d02d61e3866d022228a403b40ad85160b1a03bc0112855012615a804880d327e44f3816513e9018e0158bb480a72fa41498a3e808b0aa4379805506ea4f8a010d1fd091900765978b3314422cda009c145003a0114027805300264eb4198802100c601a49d693fd12fe060492b93bf289501a69fe923100be08cc0c0897e80c7003c44891f880a7112c027801d0042014c8fc82dd1081014e03480130042014c1988c971a81014e029806900c606e4022801d00261a8434a815f0e7e114c09c807680a702b403481750026176c02980630372008c0c78140815b01a40af81750026014c03181b9003a114c095830b1e42008c1108c3080ef01dc254405380c6011439f80130cba01a403e81b9009e00740098021028a0c2c08a8531011a0664029812b0d921b642e58029154a275c567827f10a1014e0cc80530952155413c80b480d3018c0dc804f008a004c2f7814500d202b42a280e702a6053405b8d41016a01941b18f6d0e7e02e45928b4b165a2d341a687930f124e9458c830516a2235421f8b488173004c0318069037202b4073814d016e02d403286ad02a6357401140b780261ab40dc85db00c601a405685450a92007401086c9009e1b642e591f901ce05340a98d5d008a051439f865506160bb40148023128102b60cc86ad02ed018e09b80f901ea06e4009816f0936018c19880e5009e011400e80130bde008400781450d421a5405a815d00ee162c032836301ce09ec17f8f6d014a02b405b8b05164615bc58a40b7816e27d42dd8cb5161902de1a687970efa0b4c16b80b7056a2c0c0f489e8816f0d343c987670df62c5c4f38b010942082c41740ad95562a8454e8a9f069a043c54a406381f205bc198801d026e03d40dc804f008a00840a286c90da21b642e5815d23f2039c2e0854d03f200a47b68aa515560c74550404f8d56004a022c01d2702004a00ec0130d560072000c0011001007600980ad009e011400e8695016a018c009948f031502d63508695028d02b605a80ad009e) (ReplayFast.packedGroup 6 0xcbc98d94230a1217c4028408380ee032c1e1813080ef121402680a7092e110c03b8ad50dde27740d980830d72198c6a78d55079a039c5748ad513ba006c2299067149a1e5c08592bc8107110c0538497009a01dc0668ad50dde0cdc4ee808301e2006c833879b0f261ccc3e480010c4e03d455c8d9507224d8407140f58e06168492a833281e3029c221804d092e020c56a86ef066e27740d98195104e1e4c000862d08662ba2041c6bf0886029c24b804d00ee033456a89dd0366020c073c9c10329020e24b89dd0036020c2bb8aaa81071c0c2c586bf15aa1bbc0d9906705e21e5c3c987830f122aac0418267269a0b2c0c1818505c20c6c561818f1591038e1dc8adc819b2b5437789dd0366232c46380f115ea0aac8338ec10f321aec2c6858f103a214c17885bf018b17e4302947a814f110c05340b188920652026c3c5009a029e00d8514809b0f1403b80cb090a125c1e38af50dd6031c52680f115aa11240ca81c50f2e1e543ed8825009a507413a819d0d11025e2278194809b0f341f0941315d1012622880179666004c04b8451086e2f645f58049009a114c5f481b9002e2b540258a07174e18bc03e94c5045a20a441587810ec6505412f81e71025025e228804d045a06e400b8ad50096281c229804900fa2fa45f58bd1174e025c41587630aee098a026c45108a62fa40dc801715aa012c5038ba70c5e0124026833117d653144158825014e10dc5e880b103260252058cbeb17be121c33392a0814f1144026833117d6005c56a804b0372281c2298be9174e18bca6288290f0220ac4128bd9272a0acc6b180950cc62314950404d88a2005c56a804b0372281c5d3845317d22eec45480a6802f11442298be90092031c0098beb040e006c59980b100d64ff400b8577014a0132058cbeb040e006c5998be70b0a14ec2b9914a80931144053845308a2112c5e886830092031c50f861f1666181c0418fa8809311442258bd1009606e40098beb0c0e03140bb934902a22f7c243828d177602c4024830517d203344218791107a3d242268bd88163187c18280b1174d03162288013089606e40b180c50c3e367c182830715aa047c01440b181622f7a062c45108962f440098beb0c0e031c50f8b330006020c7c74049974e05ec02440b188820f4c5ec40a780262faa052cec30436085c76d404b814e03d407d80f908a2031c0079217026e031409e8013031a114c2a2861f014a038c058804b181206544bb81a302de1ba2071c61f0036059c89540c5827a029c07a80f9026e06e40ae80e70b82004c0628e870aa9031607d80a701ea04dc0dc801308a605bc0b9801b242e038c06286b506ba4d62071c61f0781029e09e80a7045205bc07d80f90372031c007817302ba0f6c25f825680d700f41e38135002648640ee945109d6422464b93290116205c035817502d235b4071853083430f0c1e3803d011601ac007866d106604d49948c97102e004c983801128a2172c373848b131a0e7c0d2800300ce13343fa87f3105a20942fa8b390f9a22e209ad4510269038e07192df1bf20b9c1144135878e167c2d0866d1352019401e930702ea05a464b948f02de19e490c84eb06ae04d416140c3813e030a044c09f011104ee10981a080c71be409d40398072018a0e2c1af0a7107060b4823a837710e427641a986a61182054c1cd0151069e14a889e834b000c55e41a387e253aa091c63305e6048a0cacaaf032a2bdc1e18afb034a2bfc1e289e10106114452881ad056e068a0d2c195028a2bda0d1c3b715bd06662b88499124a3b020cacad90036004c0f68afe832705d41cd418f8cfe0f52071ce2101c506360098332829f0f1c03740fd85020bac07340e598160aac5e840cf8006070201dc01b007e08ac01d814f004900ee01d80fd007e006c11580cf09961d640a78058819f112401d40a381461d6201dc065000600fc072818f007604f4009818d0412198c06780c314b226fc52d8a65285606cc303856910e1033e032801b0606033c0c9816d002e50aa0c9c6ef0006162446c40cf80062c545968b3902122a2c067418d8026000c2658759011211ac245818d16720f0c6eb8abc831b004c00188f7085900ee0c7801b007e00ec0c68041004a06ec0098d9f09fe187a0c7c03f016904fe001813e806700cc6408ed3004e3d3a0c4c5df03c5061e2d0859d0b3e2264036417f821604120bcc5870ab21fda0b8cb35078e27aa0acc00316ce323459b8041164100c61e380410061036e00180db1129053658e85f51629036e051804100360194001830d03de186c13e819f0026036c5b289f5166617f4a4b82ff0c4e02b206dc0db00ca006c18681ef04fa004c02080670146186c0cf949705fe189c51e40db8026000c59c8f3114c902de473800b1ab21592051c0410036028c646830701860c0c05b81090172004c0b68a8b0496440a051c0410146004c0b640b7800605c44f340a38c8e1a0c38480410172036c051814d0f3e06dc3cd87f916b210dc88140a38082006c032830d02b207bc7148643014609f40a38563016d053602080b9000627ac0da801b0602299c58a40db8c8e02e400185fd01b61e3c4f882ab16ad036e4f581b50039030e00194dd14c502e60018a10816b08ac00d40418082006c0328989018e0c34032876501720eec91480b50186)))) (q (q (ReplayFast.packedGroup 6 0x121400181e70b0e15640dd80950892114c3978dff00ce0f340cd93ef029a0b8c3c287f90fba131c2128b54812b054c70693c308ae14cc24280030c8a07bc17a81a5091603b437984c508aa019c3f887fd09461f043ce8349130500660a980631c1a0064115806b0d5e05e200cc06302a608ac0358e0d0b92171c9ac8559112e50f47308587245a0064111826c80c74c640a9801b0b92171c088806302a617242e381110682130468d84492799018e46983c101aa048a020c6d5021100c691c87f3104a1fd441685fd0ada16dc0df401f926a007a012c013004a053c1e280c7078e018c00180f90062027c02080c3092e06c47bd845b07762c143f88b2b01321f0498a836f026205d418c4063804a053c03180950aee44a204ac063004a053c1e38095025e44a204ac3c5078e02542fa8c26812b018c012814f1299018e012814f22520f1c03b8025078a49cc0a5911c804b02541e380a100ee018c1e280c70036019407c80310186009427185710362194204ac14f01ba018c32e83bb24520f1c0508077078a031c01284ab015e00a4172809481bb03340ba8338815f042c09b4095866635b404a83bb216102860a483c7078a0374939800300c6191c0a780af014204ec10f922100124e0448d40a186ca053c2a080a10ead05261e383c501ba49cc001806302d6191c0a780af0cba453c255813b05ca052206ec00301ba0f1c097815d0892018a0aec15d02ea018c0a79211067214f49c4415d878a08040a7914681bb000c5a14063878a0f1c20f85ef0306018c09785f524e5018e001841f0bde031c1868313078a0f1c0ae818501ba018c1a38795104a175c54b84dd184903760a7841f0bde031c189830d02ba061400185d3078a0f1c5f383bb178a164406e848501c5061600181ed29a6125c06383c715022fb40d884d882bb06140ae85f517e1061600183c5078e309c5f581a7208a2e642c5898882bb000c06383c7030a1da40ae8bee830b17d4541415d800606c43b4815c83070f1406383c700ee060c0c2861d031e2d8c0f68b36831f064c599818f14b1064e4e38852831f125c2d986bf1d2106161e280c7078e056407c8031241e030a0c1c3c700ee0f142b880f90c3905f6016836082f7006c19c411982a6081c08c4163963616fa0aec3c707762f2c09783a4829715c41ca92bb167104ee8a58efb218204ec89a413795b6292456a8acd154201340d885910ac1042e558804d257629340858adc826b174c446837f0bfe11fa098d18f224a16dc8c840a5814a503208fc35b2195042e0d782be8213116422a40fb80964d0207cc3c70082033a070c04b01c103d687a8f71073243ea069c96902fa1564296801b00ca08a470685830b0e17241dc84a701a614cc2c040e5836606dc4fa40ab92922cda049cbc71fa9024635f93a8806b00d47ec405d88da104400c83808003004c19980f117a21be451581b3000203642c9809105462d32000c0f117a228ac000809317e5000607a8bd1000203e4085863901e21be451580e5024a01743ca8763015616ac33d8ae327be07bc18180fb05f20cac0a340fb969a08b407886fd181e15cc13081d503ae2b8c181822a8003000407cc43d1805000607a8bb101e22f4437c8a2b01ca049402e8799103a1e5441287630f2e1e0c3c98631272a50540f382b317a21be419b8331181e000460380f90129000633380010b222fcc14180f9845a2d3423385730596098207ac453151903c607880fb151d03c607c8a2d01ea302c0a28c1317a603c46088439119e3012078c0f101eb03d45e940fb97a611449d540f997a603e403b40f59ef603d207cc0030026304c1e281ed181503d60098c1281e3113c60540ed80964ab2073c0ed0689038e066925f0315035e28f8622819b092422e80d68163006c75c8ef1059a0b2477e93811d99025e06680e7149e038c57280f1158a04245458af50162277c0d680ef0296025a078c0cd01c62b9430380e7149e03bc05889df035a2b5c37793e10f2e1df416982b301e2065418985b9246e2baa078c44f29a9039e56b801b08a22bd400981ed15f9038e0098afd089206542fe844315ea038c9878a4e81c711240ca801315fa17f405889df08862bd40da843714422baa058cad701c62b9405880cd0a1e4f843cb8795105a209402688b881c7143c0718af5089e06540a288f715f9038e26194bc819b004c57e40cb8b6e029e001809e80ff112c0fa400983c20024279407780ee032c0538a6300fe2d9c0668b4f01de038c5ab948929c1033603f90e0819701fc5b38499092e11145a7407f81c62d5c0538a63013e01fc5b08b351a4a0db203fc0770de6029c53180e316ae01fc2bc40a788a2199204fc09f01c62d5a04fc01b0196027c59a830114c606bc05380e716cd027e0538b67166a03343ac809f035e038c5ab80e78c5a270403b40e3a3ee3872066c01b019601948fb8b61166a01044fb81b3271a189c0538b67138205145b440cba3ee2d8458f872123ee2d8459a801316d2114453193e10f2e06bc3778600814f47dca70407780262da2028cc6f169e31bc2b88b52809b004c02680770196014424c80a707861f9a053c451089e020e21c867c80a301dc0658451009a2b9c5258acf13ae06bc227819501060f0c572857101263b042c6858f035e321c3cb87db0e7a22fc21c8ae10b86) (q (ReplayFast.packedGroup 6 0x2f7202bc04300f61b9c00c883b090a13143fa882d0196014c043830101522eb45f8833f0bde016402b40cb80a6010c05483c30bea006441d80bb01b617f404c4087803220ec242804301520f0c03380870176032c29c87970f2a20b441288b901b725c409840cb8786021c02980191076010c05480c3854202664998366810f021c1e18067003220ec2428053008602a42fa80c307c6026407583b08187006441d809901de03ac5eb4099803220ec0b98536810f006441d848500860f0c0e685f50786019c0548a8107c62a0a029c04301520f0c02984330896019c043405381860f0c11580430152026406980cb095e05cc2368be301b2015c0298bd504e23052065c019018f46047d483992331026604c870f0a3e0ee409a40c380320c62043c003038e069404380ab1ef6030c0c140ab967217f405540c380060a4c7bd8b128177014c5cb40858032495a030c10d035101761dc846d00ba01642574027817600441dc8019004e000c061922906b6452a013c3b9017600640138fcd05320d6c74b8fb124520f0c7bc8eb1005a03ac0308f57043e3e2c00990ef1ece335c032826b1f9e082458985fd1621018605d80eb00323f341dc92291ef2153c10385af0a4603dc34184af08da3f0c1fc8d491f9d009e1dc8019004e48a408f4027804e0e648cf80bb040e16bc78c90ff008e018410f91330fde4352030c2070032341484a83a1016644ca013c0192216018410380191e5e47242868027010a52041df40bb803202ec2a540c3803223c205dc06b045502b6167804e813f027c0378f0e813f02b404f40b7863e0632056cf07072a05d4785409f8ad221ea000c0f10c56000204ec06501f5023e0508255080a0e72045c03d0185021e01e808880fb0064918407b8032172a031c0191fdd017e00c877080b7006484440579552066a024c0db007b006c01e815300b6019402f818d02a206e4025830702c2000c0088177090a1a0402485fd166e53445b14049807a006c02d8307000616bc1808057166e05c458a888f0091015e00d803d02a6016c025818d02a206e40088177090a0c1c0b0800306020494a688b63163a015c31780ac80b700f400d80a306024fda01ec4530006016c00c8161112a016c0018019003600f40318fef0dce05849188065009603b411582290f1a040c0d081e703e6489c0709497031a4ecc0a68863047a18bca0381db0f020574414807b0c96102c0b3405b802601bc001844b141e059c06e403d8372019400d8003035a0064a158161038e06940258115255a4adc1158229020606840f38177090a1c743fa8783280e053201cc44b01b100d606c8431027d00560a08039006900460a98015007a016c008816080b700f400a810b0022000c009817502de016c092844b141e2a642a881670322242202dc0150216016c01e83b900220c3424e88e10381016e00d8014807b005400d803d0026016c38484510d961b2400a815f02d201f418680fd03de06340cf924f021101f60d6801480b7197c01ec01502ea05bc0b481530376069c03281ad014602dc228808b007a253c319944d18f2032c204401580b600541dc801102be05a403e80590866523c9d6944d025a12740e2822480fb016c00a83b902a60f0ca1280110026057c0ba816f02d201f430f8f2703a2033407180710bca13e421181c30dce023405d809c80b700540a99425087e0ee41e180110026057c0ba816f02d201f42258139073e187c02d808d1e4e074406680e30bca108c1f586e70b523f241004015802605d40b78153002a113c224865d1e4e00045a181eb0402451a00ac15f02ea05bc0b48153010e03340389015011e0edc21c84d30bca0054132408f82a605d4043816f0026187c79380cd202a057c0b4812b026e0ebc298839f08aa08e408d8633013d021e009817502a6110c225812b026e021c066816f02ea1074225843302d240541d7853101be023c238814705de06ec456408782be05d40b48153291e0334a2680870625027e028891a804b00940634069804a01a2020c025013d003e007804081cb00940724135801e04d2000c0250001028e01280a283a3009431e40b9804a02e20b6c02502d9073e012906080a700940294087804a021a003c025000d0736012872c8177009405d4015804a00520e0c0250381069601281a480cf009403341c9804a27b20e3c0250915071601284e0837f003c12641bb804a19b20dbc02509f506c60129306835b00943ac41a7804a325a0d1c02522050676012829c833700943c3408b804a022a0cac02523e5063e01289ca830b00944f74183804a27ea0bcc02513e905ae01289ea82bb003c281414f804a27920a5c025141105260128a30827f0094502413b804a287a09bc025079504c60128a40801f009400740fb803250aa01fc03f01f5048e02c8454822b0454076411380325092088c10b28a2009401e8175260e0332085c0250c1e01ac07c81130213009450940f9a8a2009401e81750e4903768cc80cb232d035688e912902ea0e5489240c78e8617f409f40af815e01c406640af804a21fa037c01900dd02a600c805e8143000c210409f966627d42508b408133105c9d993830151002610f8008812b00642c24063a7263fba00cc3b902a6171c2e48063045601ac00c83c301a61abc0a981111c1a115c3688627078e) (ReplayFast.packedGroup 6 0x1a013c0010085007e00d800100ee01bc00c8013003e004c225861f0896006c000801302ce4532012c013012a006c000805d0031008e0ab941f1665007e03a853b00d9003603b8b6b156201145b2400b80ee00060098095000205d40068001004a05bc00180190016007c129840108c90036000802507e205bc00180231e4e17cc0138189186200340d84027804a000c00083f102de3c9c0099374804b0094005800300020d540088000804b0004008800100060064009800b27fa06040b78025010a15cc573873f0892056a012c00b04550006000800b002600941f880270c3e1ba2013c003003217bc04740258016009c46080030032004c00092e30049009e00587d91eda000c00c8027012248cc19c40278016000c1cc82c91e95007e00580030125002e005801f02de009a00fd455001700dc00980030222025400580a1016e10ba005c003002600dc0888095003e402c8a688f1059a002a00fc003006e0444045802f040e046400f804f2256021c1af401f803e044400083128117000c488808f02a60062017c50b00060444017801306c21e8c388809500320e642ba8c3f1f09021e16680b7221d007e00f803780de523c01b80031a92062a01bc00324ad0096012808a803f000c024843f089601bc00180990c12007c2298451085e04940018037065a101416687a9010e3bc48898727188a14ec4c3401f8006006414f8eb9200200147fe900303961744294809d16e2007c04d409d86a2021c0be856b24f10266001844b00de006403f8b710115002e05b91168003000432e80e900021964009865d03ca0ccc005938102a208a4224851f01ae367c92481bf050a0d02000c013000600642278449011e021c2b9814900022f5a048c0030121025e20d8024811f000c2b4808f0ad2009e0018026811f3c9c5b8808f062e0ce2048d06b04ba3dfa045c575010d01e60c581530a5901c61db8013012a01e421c84cf019a062c071926724d201c427c85e5052e022c11f408d81de05fa045c011037901e60098078800f15c400c4001800e0002043c00701e10216003809680a3001c0284081800e029a03bc00700ed01f600380b880f7001c0454079800e05b203ac00718d501b6003812680d7001c0674063800e06b2030c00702b1017e00381a280b70b3c02440258886004c012805b000e025402b801924e62d0c02ec00727a1016e0038013012a009402b801924e62d0c0974025804a016c0b78013012a10640c5405b80260254469805981f2495a012c01b004a03e411540258892001c0538013012a034c2518137132e009440180ce80af001c051405387323ce2024d12b02a6006489b839900223e3a019c007026d00b61d781ce805705bc037802782e6062a00ccefb0032001c83c802b014a452c0198f8d0316133c09b913907460ff46ec4017a29644a477d80270022001c3a4870d0316133c00b8136804f006489a8027005a00ce0089128805b006419c8f6d24660f22013d0790a3200b476491fa8033006489a8027031605cc8068c7107f645041189128804f05bca478c708033001c89a824f074604dc26780af0315005e1d18dd92271001e0038027002e00640bd4007877200cc00380170285001e02493fd0026499c91480270066005c02d800708a206e402584531ada05dc18582e5090a00a4143400780b6005c00c801b00660dbc2d780530b1616840c38029000e2a6c5518aa1021e072407383a880a7005c1898703125a0c4a024c0170579010e00d809f0083228c0db8055142900ce019802700323db400b81df03ba13a400583b9070500ce1dc9228804f0044013801901a9009e00d8017804e08ac0358016804f004400bc01700be009c1e180490065009e04f8033002e09a410380190b5e0c641dc922901ea009c8bf8f9b01660ac2013c01900660c64069801707721db4236922901ea027c01382070b5e0d444aa802d00823e747d38fa10a5230fc404880f0e1a2e6c3d3944707a20d82020c02d0032255401382070b5e0e64059874d230500ce019801700320ee4020922921de087c92b404180320ce2019c043044a079c00b894f0066018c373805f00fa0f0c01380190772150419c818b06de0554914848525e602340208b37166605ac58a8b39036a1c4c25189448083039495d834b02f223cc5b18b1d00822d043cb879b1f9202043c187c9280e505403083a6808708ac00b805f0786012200bc3b90026014c00b8019004e0f9402183c3040e16bc9148057043e0174005807900ea48641cf84e90a3e0dfc02c86d5005e24d421a88150316203c24287a7128a0d84050405d80a6004c02b83c30086005c02d801900da0e0c07d84e90ba648640ce926703160e7c28b805d19c2048a02bc36f002e0f0c00c8225122a079c1c780ff04de2cac0f68b4080a7006400b83388087021400bc09d078606942fa83c300ae0dbc021807b0dce02a40018017007a071c0b58b3900ce0ee451e80911655005e1e1801714fa2de419e896512c2010c0548beb027602ec02b836f00a6044c18683b9178a16649b080c90f8a2f643ea812114fa2fac219820117a2041c1e68406802f0f0c00b405780a6010c05483c3003220ec06580c30196014c0438301003220ec242804300f61b9c05484c50fea1e0c02b8099027a17f4303853717562f541668437272a))) (q (ReplayFast.packedGroup 5 0x7544804005800a004402b8035828a5012008c00f000a35240088078800b054c0088004806300540994005802a06ac0ea8409000a33a416583991e7500560078014802f0b941828030802b005c0088015002e352432e85e10e76075417d8020802f005400981d504564ff45078016802b005400881d5006e00d400b80010036112c03f878a806b07541154015806a00540a981d5007600e4112801a8077006402d8052806b075400a815304b222dc01a803985ca4fdc02b4035806a075445b82150002089401c8117002d00e686b82cf1fd100d675f82cf1e39005601a806f03aa005401bc11d042a234a00ac00103aa005428c91fb0e9e1e9c027832d018d00d60569180806300a400bc017089e00c200bc001031e02140188017004a19ac3cc881d003e110c00382f7004a021415580310026020a018c031004a013400d92ba8063000455540178002291a005c0130016018c000804b00de005c22885711672060c3158b648057004c0364007806200ac01b800700aa06940a2806b001606549f08797105a0d6415588f7006900ae0158145006e001c0d7800b00722e740cc803a807300ac01c803b11ee001a01cc02b028a001c0058443087203640468b8e805700dc02a8042800f00dc01f8451000e004c0228b98800f114401b80070296069421f802b007100fe01b800b011229b402a8a69028a01745374037889e00dc0328647007d00de005862b006d00fe005803f173206940a5891d123215c40d981631d821aec2c6858f018a0bc2032c145008501762b8819280ab004c022c00700022c4a003c00700022c42018c0011609001e018800b00de001a018c081007a000c0188a5480870004586403f8016081c037801b000200642b88013162500ee22180d8806f00040a7402d801e013a015cb79172e02f45c6402380ee28549f78023020a1bdc599400f8056003c031801f00ae02d2007c097001e00ac00f8062801f003c0168229242d00b602b802a801f488490b802b0076012c0808325009600ac01d81012886004c0378d6f02de00dc27384f103e6003c016887901e620ea01bc02b0076012c08080d11b02510c009806f007e05bc01b883b006648946ff86d1062900de1d78032803f007c2278439028a025426984cf076e20ec0c592290036019413e92b303e607bc27c86450845009e0c18a6500aa2ac200fc01f089e110c0a2817502de187c00888e8803f113c21c8443028a00045a88b49165a2d4c4678184801b000400d80770026007c0138153003200dc2b88a65001a060a01bc01b004e054c00c800100ee00be2b88070804f007c0098001004e025403880770036) (q (ReplayFast.packedGroup 4 0xbc001800d08a6000c00d80050061001e0a28003000201dc2b88026800b000c000801b0081000e0018451000a000c01e8125040e002c007803300e6007a002c06f000600f402c822a800700140228003000e015a001c0050102011403d80030452004401680ef00be004c04f800708661124094807d00d2018431580aa800b00e400e8035000a007401c8015061a08c4670948f08aa105c03c401d8072003c0a98019003a051422180bf00a1007602480150002065c2fe80130c39005601c8001060610f4224844f142a008c0778a98800b00e400781530032000403b8207000a0894018803f002a16c40f38047009a0c34010804b008600dc1f88443086636cc0338cb50039013601f800f02a6006400083030cba1124227899f072a251201cc0130456025402c403780720b3401b40438086004c30f404381820892019c21f008600ca00fc00500620054622871f0e1a3a14019400b84d2002a003c01f000d012e2658006808b09a40314043a732001a002c00520ed00fe002906e8077001410e4039800a3f5201bc00520d500c60028ecc805700148364015800a41c2008c1ef000d00160378011000a006a008c015001e004200ac019000a00aa008c011042a085c0184011802a075400881f704320592002c1d50456003c0024011802a) (ReplayFast.packedGroup 2 0x2114400680030036002c00093190032485c1848313000e005c0584001801a000c000801b004a01dc37c800b068e1e5c3ad94e51686228c014871b03ce00245b1803b25aa0012006c0030036002c98c928f24ad002e001800100ee006c01581530032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38491 : (runProg 6 (evenMask 217) (s38491,get4 s38491 0) p38491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h78 h86 h88 h90 h94 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38491 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R (R Z7085 u88 88) u98 98),(R u1 Z5 1)⟩,⟨Z966,(R Z4802 u96 96),Z966,Z966⟩,⟨Z2154,Z5835,Z2154,Z2154⟩,⟨(R u26 Z2980 26),(R Z6488 u28 28),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u38 Z251 38),Z4030,(R Z7218 u99 99),(R u38 Z251 38)⟩,⟨(R Z1180 u88 88),(R Z5010 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2345,Z6030,Z2345,Z2345⟩,⟨Z3175,Z6694,Z3175,Z3175⟩⟩,⟨⟨(R Z509 u90 90),(R Z4306 u86 86),(R Z7451 u98 98),(R Z509 u90 90)⟩,⟨Z1428,(R Z5314 u86 86),Z1428,Z1428⟩,⟨(R u113 Z2538 113),(R Z6159 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4636,(R (R Z7651 u28 28) u98 98),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),Z5481,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2801 u86 86),(R Z6314 u99 99),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3572,(R (R Z6947 u28 28) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R (R Z7109 u28 28) u99 99),(R u65 Z32 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4856 u96 96),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2203,Z5865,Z2203,Z2203⟩,⟨(R Z3015 u90 90),(R (R Z6560 u98 98) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),Z4098,Z7268,(R u79 Z335 79)⟩,⟨Z1197,(R (R Z5197 u86 86) u96 96),Z1197,Z1197⟩,⟨Z2380,(R Z6056 u28 28),Z2380,Z2380⟩,⟨(R u94 Z3216 94),(R Z6714 u68 68),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4358,(R (R Z7504 u28 28) u88 88),(R u79 Z557 79)⟩,⟨(R u94 Z1479 94),(R Z5351 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6187 u28 28),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3352,(R (R Z6860 u68 68) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),Z4694,(R (R Z7739 u98 98) u99 99),(R u79 Z752 79)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5601 u96 96),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z6363 u88 88) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3632,(R Z6976 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3877,Z7150,Z88⟩,⟨(R Z1070 u86 86),Z4900,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2278 108),(R Z5964 u68 68),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3062 127),(R (R Z6591 u99 99) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4226,(R Z7318 u88 88),(R u104 Z383 104)⟩,⟨(R Z1283 u90 90),(R Z5236 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6092 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),(R Z6742 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4472 u96 96),(R Z7555 u88 88),(R Z612 u68 68)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5393 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6224 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3445,Z6893,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z793 79),Z4736,(R Z7768 u98 98),(R u79 Z793 79)⟩,⟨(R u104 Z2066 104),Z5702,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2883 u40 40),(R Z6400 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3680,Z7015,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3982,(R Z7190 u28 28),(R u1 Z200 1)⟩,⟨(R Z1098 u30 30),(R Z4948 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2313,(R Z5998 u68 68),Z2313,Z2313⟩,⟨(R Z3119 u116 116),Z6626,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4269 u86 86) u96 96),(R Z7396 u116 116),(R u65 Z452 65)⟩,⟨(R Z1364 u28 28),Z5292,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2516 49),Z6118,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3261 127),(R (R Z6767 u28 28) u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4537 u96 96),(R Z7604 u99 99),(R u78 Z706 78)⟩,⟨(R Z1736 u36 36),(R Z5412 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2743 113),Z6264,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,(R Z6920 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z913 u86 86),Z4782,Z7838,(R Z913 u86 86)⟩,⟨Z2110,(R Z5744 u96 96),Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R (R Z6454 u28 28) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3733,(R Z7050 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R Z7091 u88 88),(R u65 Z19 65)⟩,⟨Z971,Z4809,Z971,Z971⟩,⟨(R Z2162 u44 44),Z5844,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u26 Z2985 26),(R (R Z6535 u98 98) u99 99),(R u26 Z2985 26),(R u26 Z2985 26)⟩⟩,⟨⟨(R u78 Z284 78),Z4038,(R (R Z7235 u28 28) u116 116),(R u78 Z284 78)⟩,⟨Z1185,Z5034,Z1185,Z1185⟩,⟨(R u38 Z2350 38),Z6036,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3199 u30 30),Z6699,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z518 15),Z4324,Z7485,(R u15 Z518 15)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5320 u86 86),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),Z6164,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3316 u96 96),(R (R Z6821 u28 28) u68 68),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z739 15),Z4652,(R Z7665 u28 28),(R u15 Z739 15)⟩,⟨(R u38 Z1929 38),Z5492,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6338 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3589,(R Z6955 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R (R Z7115 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z4884,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2219 108),Z5872,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3019 63),(R Z6566 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4110,Z7282,(R u79 Z344 79)⟩,⟨Z1201,(R Z5203 u86 86),Z1201,Z1201⟩,⟨(R u78 Z2387 78),(R Z6067 u99 99),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3220,(R Z6718 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z576,Z4368,(R (R Z7510 u28 28) u88 88),Z576⟩,⟨Z1490,(R Z5360 u86 86),Z1490,Z1490⟩,⟨(R u49 Z2597 49),(R Z6196 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R (R Z6878 u68 68) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z757 79),Z4708,(R (R Z7745 u98 98) u116 116),(R u79 Z757 79)⟩,⟨(R Z2001 u40 40),(R Z5605 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),(R Z6371 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,(R Z6981 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R Z7167 u116 116),(R u1 Z104 1)⟩,⟨Z1075,(R Z4926 u96 96),Z1075,Z1075⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z5976 u68 68) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3082,(R Z6598 u99 99),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z411 1),Z4238,(R Z7335 u28 28),(R u1 Z411 1)⟩,⟨(R u26 Z1296 26),Z5254,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2477 u44 44),Z6098,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R Z6748 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4498,(R Z7563 u88 88),(R u15 Z634 15)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5397 u86 86),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2700,Z6230,Z2700,Z2700⟩,⟨Z3488,Z6902,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4748,(R (R Z7794 u99 99) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2076 104),(R Z5730 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2899 104),(R Z6412 u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3686,Z7032,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3992,Z7201,(R u1 Z213 1)⟩,⟨Z1129,Z4962,Z1129,Z1129⟩,⟨Z2319,(R Z6008 u68 68),Z2319,Z2319⟩,⟨(R u63 Z3128 63),Z6660,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z463,(R Z4282 u86 86),(R (R Z7401 u88 88) u98 98),Z463⟩,⟨Z1371,Z5299,Z1371,Z1371⟩,⟨(R u113 Z2526 113),(R Z6130 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R Z6784 u68 68) u99 99),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R Z4542 u96 96),Z7622,(R u94 (R u78 Z711 78) 94)⟩,⟨(R Z1787 u36 36),(R Z5416 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2753,(R Z6284 u116 116),Z2753,Z2753⟩,⟨Z3538,Z6930,Z3538,Z3538⟩⟩,⟨⟨Z922,(R Z4787 u86 86),(R Z7849 u116 116),Z922⟩,⟨Z2131,(R Z5748 u96 96),Z2131,Z2131⟩,⟨(R u113 Z2956 113),(R (R Z6459 u28 28) u99 99),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3739,(R Z7058 u98 98),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R Z7095 u28 28),(R u65 Z23 65)⟩,⟨Z977,(R Z4827 u96 96),Z977,Z977⟩,⟨Z2168,Z5850,Z2168,Z2168⟩,⟨Z2997,(R Z6540 u98 98),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z308 15),Z4046,(R Z7251 u98 98),(R u15 Z308 15)⟩,⟨Z1189,Z5041,Z1189,Z1189⟩,⟨(R u38 Z2356 38),(R Z6046 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3208,(R Z6704 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z539 79),Z4344,(R (R Z7491 u88 88) u98 98),(R u79 Z539 79)⟩,⟨(R Z1445 u96 96),(R Z5325 u86 86),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2547 49),Z6172,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R (R Z6828 u28 28) u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),Z4668,(R Z7683 u28 28),(R u79 Z744 79)⟩,⟨(R u38 Z1933 38),Z5499,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2814 63),Z6346,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,(R Z6959 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7131 u98 98),(R u1 Z41 1)⟩,⟨Z1038,Z4888,Z1038,Z1038⟩,⟨(R u108 Z2269 108),Z5951,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3037 63),(R Z6571 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z359,(R Z4190 u86 86),(R Z7290 u116 116),Z359⟩,⟨Z1205,(R Z5207 u86 86),Z1205,Z1205⟩,⟨Z2401,Z6072,Z2401,Z2401⟩,⟨Z3224,(R (R Z6728 u68 68) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4444,(R (R Z7527 u88 88) u98 98),(R (R Z590 u28 28) u44 44)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R (R Z5368 u86 86) u96 96),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨(R u113 Z2633 113),Z6204,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R (R Z6882 u68 68) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z765 15),Z4718,(R (R Z7756 u98 98) u116 116),(R u15 Z765 15)⟩,⟨(R u104 Z2013 104),Z5634,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2860,(R Z6387 u88 88),Z2860,Z2860⟩,⟨Z3647,(R (R Z6998 u98 98) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z146,Z3886,(R Z7171 u116 116),Z146⟩,⟨Z1082,Z4935,Z1082,Z1082⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5983 u28 28) u68 68),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6608,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R Z7354 u98 98),(R u65 Z434 65)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R Z5262 u96 96),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u104 Z2494 104),Z6103,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3253 127),(R (R Z6752 u28 28) u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4512,(R Z7574 u28 28),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5401 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2718 49),(R Z6238 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3496,(R Z6908 u99 99),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4772,Z7806,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2086,(R Z5734 u96 96),Z2086,Z2086⟩,⟨(R u49 Z2921 49),Z6435,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3703,Z7036,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4004,(R (R Z7206 u88 88) u99 99),(R u65 Z227 65)⟩,⟨Z1155,(R Z4980 u96 96),Z1155,Z1155⟩,⟨Z2329,(R (R Z6018 u68 68) u116 116),Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6667,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4296 u86 86),(R Z7410 u88 88),(R u26 Z479 26)⟩,⟨Z1381,Z5304,Z1381,Z1381⟩,⟨(R u113 Z2530 113),(R Z6136 u99 99),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R Z6793 u68 68) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4547 u96 96),(R Z7631 u116 116),(R u78 Z715 78)⟩,⟨(R u38 Z1873 38),(R Z5456 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2767 38),Z6292,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3546,(R Z6934 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z949,(R Z4793 u86 86),Z949,Z949⟩,⟨Z2136,(R Z5752 u96 96),Z2136,Z2136⟩,⟨Z2966,(R Z6472 u28 28),Z2966,Z2966⟩,⟨Z3758,(R Z7068 u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R Z7104 u116 116),(R u65 Z28 65)⟩,⟨Z986,(R Z4852 u96 96),Z986,Z986⟩,⟨(R u108 Z2175 108),Z5857,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3008,(R Z6555 u98 98),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z320 15),Z4064,(R Z7256 u98 98),(R u15 Z320 15)⟩,⟨Z1193,Z5053,Z1193,Z1193⟩,⟨(R u38 Z2365 38),Z6051,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u94 Z3212 94),Z6710,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4353,(R Z7499 u88 88),(R u79 Z550 79)⟩,⟨Z1465,(R Z5345 u86 86),Z1465,Z1465⟩,⟨(R u49 Z2551 49),(R Z6180 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3328,(R (R (R Z6845 u68 68) u98 98) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z748 79),Z4680,(R Z7687 u28 28),(R u79 Z748 79)⟩,⟨(R u38 Z1943 38),Z5505,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2826 63),(R Z6352 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,Z6970,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R Z7136 u98 98),(R u1 Z45 1)⟩,⟨Z1048,Z4895,Z1048,Z1048⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5958 u68 68),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3051 127),(R Z6586 u99 99),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4211 u96 96),(R Z7307 u88 88),(R Z376 u40 40)⟩,⟨Z1261,Z5218,Z1261,Z1261⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6087,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z6734 u68 68) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4458,(R (R Z7537 u88 88) u99 99),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5372 u86 86) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,Z6218,Z2658,Z2658⟩,⟨Z3432,(R Z6887 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4728,(R Z7764 u98 98),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5658 u96 96),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2874,(R Z6394 u88 88),Z2874,Z2874⟩,⟨Z3670,Z7010,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3959,(R Z7178 u98 98),(R Z165 u36 36)⟩,⟨Z1089,(R (R Z4941 u86 86) u96 96),Z1089,Z1089⟩,⟨Z2300,(R (R Z5992 u68 68) u98 98),Z2300,Z2300⟩,⟨(R u108 Z3109 108),(R Z6620 u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4262 u86 86),(R Z7368 u99 99),(R u65 Z446 65)⟩,⟨Z1341,(R Z5266 u96 96),Z1341,Z1341⟩,⟨(R u49 Z2510 49),Z6112,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R (R Z6761 u68 68) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4530 u96 96),(R (R Z7594 u98 98) u116 116),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5407 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6248 u28 28),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3506,Z6915,Z3506,Z3506⟩⟩,⟨⟨Z887,Z4778,Z7814,Z887⟩,⟨Z2105,(R Z5739 u96 96),Z2105,Z2105⟩,⟨(R u49 Z2932 49),Z6442,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3718,(R Z7043 u98 98),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4008 u96 96),(R Z7213 u88 88),(R u65 Z238 65)⟩,⟨Z1174,(R Z5006 u96 96),Z1174,Z1174⟩,⟨Z2340,(R Z6024 u68 68),Z2340,Z2340⟩,⟨(R u127 Z3163 127),Z6672,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4301 u86 86),(R Z7430 u28 28),(R u78 Z496 78)⟩,⟨Z1389,Z5309,Z1389,Z1389⟩,⟨(R u113 Z2534 113),Z6154,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4624,(R (R Z7646 u28 28) u98 98),(R u15 Z726 15)⟩,⟨Z1891,(R Z5460 u96 96),Z1891,Z1891⟩,⟨Z2775,(R Z6302 u28 28),Z2775,Z2775⟩,⟨Z3559,(R Z6943 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z960,(R Z4797 u86 86),Z960,Z960⟩,⟨Z2144,Z5825,Z2144,Z2144⟩,⟨(R u26 Z2972 26),(R (R Z6482 u28 28) u116 116),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3762,Z7078,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3771,(R (R Z7086 u88 88) u99 99),(R u1 Z8 1)⟩,⟨Z967,Z4806,Z967,Z967⟩,⟨Z2155,Z5839,Z2155,Z2155⟩,⟨(R u26 Z2981 26),(R Z6490 u28 28),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u38 Z263 38),Z4032,(R Z7224 u116 116),(R u38 Z263 38)⟩,⟨Z1181,(R Z5011 u96 96),Z1181,Z1181⟩,⟨Z2347,Z6031,Z2347,Z2347⟩,⟨Z3177,Z6695,Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4308 u86 86),(R Z7465 u116 116),Z512⟩,⟨Z1429,(R Z5315 u86 86),Z1429,Z1429⟩,⟨(R u113 Z2540 113),(R Z6160 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R Z6816 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4640,(R (R Z7658 u28 28) u99 99),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),Z5489,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6316 u99 99),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3575,(R (R Z6949 u88 88) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R Z7110 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4857 u96 96),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z2212 u44 44),Z5867,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3016 u90 90),(R Z6562 u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4100,(R Z7269 u116 116),(R u79 Z340 79)⟩,⟨Z1198,(R Z5200 u86 86),Z1198,Z1198⟩,⟨(R u78 Z2381 78),(R Z6062 u98 98),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3217,(R Z6715 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z562,Z4360,(R (R Z7506 u28 28) u88 88),Z562⟩,⟨(R u94 Z1480 94),(R (R Z5352 u86 86) u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2594,(R Z6188 u28 28),Z2594,Z2594⟩,⟨Z3353,(R Z6861 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z753 79),Z4696,(R (R Z7740 u98 98) u99 99),(R u79 Z753 79)⟩,⟨Z1977,(R Z5602 u96 96),Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R (R Z6364 u88 88) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3633,(R Z6978 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,Z7151,(R u1 Z89 1)⟩,⟨(R Z1071 u86 86),Z4901,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5966 u68 68),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3063 127),(R Z6594 u99 99),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4230,(R Z7319 u88 88),(R u104 Z394 104)⟩,⟨(R Z1285 u90 90),Z5243,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨(R u63 Z3244 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z618,Z4484,(R Z7556 u88 88),Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5394 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u36 36),Z6226,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3460,(R Z6898 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z811,(R Z4740 u96 96),(R Z7772 u99 99),Z811⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5725 u96 96),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z2884 u40 40),(R Z6402 u28 28),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3682,(R Z7024 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3986 u86 86),(R Z7193 u99 99),(R u1 Z206 1)⟩,⟨(R Z1100 u30 30),(R Z4949 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2314,(R Z6000 u68 68),Z2314,Z2314⟩,⟨Z3124,Z6627,Z3124,Z3124⟩⟩,⟨⟨Z455,(R (R Z4270 u86 86) u96 96),Z7397,Z455⟩,⟨(R Z1366 u28 28),Z5294,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2517 49),Z6119,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3262 127),(R (R Z6769 u68 68) u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u94 (R u78 Z707 78) 94),(R Z4538 u96 96),Z7608,(R u94 (R u78 Z707 78) 94)⟩,⟨Z1782,(R Z5413 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2744 113),Z6272,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3528,(R Z6922 u98 98),Z3528,Z3528⟩⟩,⟨⟨(R Z914 u90 90),Z4783,Z7839,(R Z914 u90 90)⟩,⟨Z2115,(R Z5745 u96 96),Z2115,Z2115⟩,⟨(R u113 Z2952 113),(R (R Z6455 u28 28) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3735,Z7051,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R (R Z7092 u88 88) u116 116),(R u65 Z20 65)⟩,⟨Z973,Z4810,Z973,Z973⟩,⟨(R u108 Z2163 108),Z5847,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2986,(R (R Z6536 u98 98) u99 99),Z2986,Z2986⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4040,(R Z7236 u28 28),(R (R Z296 u86 86) u102 102)⟩,⟨Z1186,Z5035,Z1186,Z1186⟩,⟨Z2351,Z6038,Z2351,Z2351⟩,⟨(R Z3200 u30 30),Z6700,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4326 u96 96),(R Z7486 u116 116),(R u15 Z519 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5321 u86 86),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6166,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R (R Z6825 u28 28) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),Z4656,(R Z7666 u28 28),(R u15 Z741 15)⟩,⟨(R u38 Z1930 38),Z5493,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2806,(R Z6340 u116 116),Z2806,Z2806⟩,⟨Z3591,(R (R Z6956 u88 88) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R Z7116 u28 28),(R u1 Z38 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z4885,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2225 108),Z5886,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3023 63),(R Z6567 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4112,(R Z7287 u116 116),(R u79 Z346 79)⟩,⟨Z1202,(R Z5204 u86 86),Z1202,Z1202⟩,⟨(R u78 Z2390 78),(R Z6068 u99 99),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u94 Z3221 94),(R (R Z6719 u28 28) u68 68),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4426 u96 96),(R (R Z7511 u28 28) u88 88),(R Z586 u28 28)⟩,⟨Z1491,(R (R Z5365 u86 86) u96 96),Z1491,Z1491⟩,⟨(R u49 Z2598 49),(R Z6198 u99 99),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R Z6879 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z758,Z4712,(R Z7746 u98 98),Z758⟩,⟨(R Z2002 u40 40),(R Z5606 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),(R Z6372 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,(R (R Z6992 u98 98) u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,Z7168,(R u65 Z126 65)⟩,⟨Z1077,Z4930,Z1077,Z1077⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5978 u68 68),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6599 u99 99),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4239,(R Z7339 u28 28),(R u1 Z414 1)⟩,⟨(R u26 Z1297 26),Z5255,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2478 u40 40),Z6099,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),(R Z6749 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z643 u14 14),Z4500,(R (R Z7564 u88 88) u116 116),(R Z643 u14 14)⟩,⟨(R Z1630 u30 30),(R Z5398 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2705 49),Z6231,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3489,(R Z6903 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4768 u86 86),(R Z7796 u99 99),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5731 u96 96),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6414 u99 99),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3688,Z7033,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3998,(R Z7202 u88 88),(R u65 Z221 65)⟩,⟨Z1130,Z4963,Z1130,Z1130⟩,⟨Z2321,(R Z6014 u68 68),Z2321,Z2321⟩,⟨(R u63 Z3137 63),(R Z6663 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4288 u86 86),(R Z7407 u88 88),(R u26 Z473 26)⟩,⟨Z1375,Z5300,Z1375,Z1375⟩,⟨(R u113 Z2527 113),(R Z6131 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z6789 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u78 Z712 78),(R Z4544 u96 96),Z7628,(R u78 Z712 78)⟩,⟨(R Z1788 u36 36),(R Z5417 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2757,Z6286,Z2757,Z2757⟩,⟨Z3540,Z6931,Z3540,Z3540⟩⟩,⟨⟨Z940,(R (R Z4788 u86 86) u96 96),(R Z7850 u116 116),Z940⟩,⟨Z2133,(R Z5749 u96 96),Z2133,Z2133⟩,⟨(R u113 Z2958 113),(R (R Z6460 u28 28) u99 99),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3741,Z7062,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R Z7097 u98 98),(R u65 Z24 65)⟩,⟨Z980,Z4835,Z980,Z980⟩,⟨Z2169,Z5851,Z2169,Z2169⟩,⟨Z3002,(R Z6546 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z309 15),Z4048,(R Z7253 u98 98),(R u15 Z309 15)⟩,⟨Z1190,Z5047,Z1190,Z1190⟩,⟨(R u38 Z2359 38),(R Z6047 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3209,(R Z6706 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z543 79),Z4348,(R (R Z7492 u88 88) u99 99),(R u79 Z543 79)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5326 u86 86),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u49 Z2548 49),Z6174,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3321,(R (R Z6840 u68 68) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z745 79),Z4672,(R Z7684 u28 28),(R u79 Z745 79)⟩,⟨(R u38 Z1934 38),Z5502,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2815 63),Z6347,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,(R Z6961 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7133 u98 98),(R u1 Z42 1)⟩,⟨Z1044,Z4891,Z1044,Z1044⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5954 u68 68),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3045 127),(R Z6572 u99 99),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z365,Z4206,(R Z7291 u116 116),Z365⟩,⟨Z1235,(R Z5211 u96 96),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6079,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6729 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4452,(R (R (R Z7528 u88 88) u98 98) u116 116),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R (R Z5369 u86 86) u96 96),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96)⟩,⟨(R u113 Z2635 113),Z6210,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,(R Z6883 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),Z4720,(R Z7757 u98 98),(R u15 Z766 15)⟩,⟨Z2019,Z5643,Z2019,Z2019⟩,⟨Z2866,(R Z6388 u88 88),Z2866,Z2866⟩,⟨Z3649,(R Z6999 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z149,Z3922,Z7172,Z149⟩,⟨Z1083,Z4936,Z1083,Z1083⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5984 u28 28) u68 68),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3100 108),Z6615,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4252,(R Z7356 u98 98),(R u65 Z437 65)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5263 u96 96),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6104,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3254 127),(R (R Z6754 u68 68) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4522 u96 96),(R Z7576 u28 28),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5402 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6242,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,Z6909,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4773 u96 96),Z7807,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2087,(R Z5735 u96 96),Z2087,Z2087⟩,⟨(R u49 Z2927 49),Z6436,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3704,Z7038,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4005 u96 96),(R Z7209 u88 88),(R u65 Z232 65)⟩,⟨Z1167,(R Z4991 u96 96),Z1167,Z1167⟩,⟨Z2330,(R (R Z6019 u68 68) u116 116),Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6668,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4297 u86 86),Z7421,(R Z481 u14 14)⟩,⟨Z1382,Z5306,Z1382,Z1382⟩,⟨(R u113 Z2531 113),Z6140,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z6794 u28 28) u68 68) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R Z4548 u96 96),Z7632,(R u94 (R u78 Z716 78) 94)⟩,⟨(R u38 Z1874 38),(R Z5457 u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2768,(R Z6294 u88 88),Z2768,Z2768⟩,⟨Z3547,(R Z6936 u98 98),Z3547,Z3547⟩⟩,⟨⟨Z950,(R Z4794 u86 86),Z950,Z950⟩,⟨Z2141,Z5819,Z2141,Z2141⟩,⟨Z2968,(R Z6478 u28 28),Z2968,Z2968⟩,⟨Z3759,(R Z7070 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,Z7105,(R u65 Z29 65)⟩,⟨Z989,(R Z4853 u96 96),Z989,Z989⟩,⟨(R u108 Z2178 108),Z5859,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3012,(R Z6556 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z328 79),Z4072,(R Z7261 u99 99),(R u79 Z328 79)⟩,⟨Z1194,(R Z5193 u86 86),Z1194,Z1194⟩,⟨(R Z2371 u14 14),Z6052,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨(R u94 Z3213 94),Z6711,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4354,(R Z7500 u88 88),(R u79 Z551 79)⟩,⟨(R Z1470 u30 30),(R Z5346 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2572 113),Z6182,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3335,(R (R Z6846 u68 68) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z749 79),Z4684,(R (R Z7733 u98 98) u99 99),(R u79 Z749 79)⟩,⟨(R u38 Z1944 38),Z5507,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2834 127),(R (R Z6354 u28 28) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3618,(R (R Z6972 u28 28) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R Z7144 u99 99),(R u65 Z66 65)⟩,⟨Z1063,Z4897,Z1063,Z1063⟩,⟨(R u108 Z2274 108),(R Z5959 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3056 127),(R Z6587 u99 99),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4212 u96 96),(R (R Z7308 u28 28) u88 88),(R Z377 u40 40)⟩,⟨Z1273,Z5219,Z1273,Z1273⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6088,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6735 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4460,(R Z7542 u88 88),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5390 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,Z6219,Z2665,Z2665⟩,⟨Z3433,Z6888,Z3433,Z3433⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4732,(R Z7765 u98 98),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5659 u96 96),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2877,(R Z6396 u88 88),Z2877,Z2877⟩,⟨Z3671,Z7012,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3970,(R Z7185 u116 116),(R Z167 u36 36)⟩,⟨Z1092,(R Z4945 u86 86),Z1092,Z1092⟩,⟨Z2302,(R (R Z5994 u68 68) u99 99),Z2302,Z2302⟩,⟨Z3110,Z6622,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),(R Z4264 u86 86),Z7387,(R u65 Z447 65)⟩,⟨Z1357,(R Z5267 u96 96),Z1357,Z1357⟩,⟨(R u49 Z2511 49),(R Z6114 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z6762 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4532 u96 96),(R Z7595 u98 98),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5408 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6255 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3510,Z6916,Z3510,Z3510⟩⟩,⟨⟨Z906,Z4779,(R Z7815 u116 116),Z906⟩,⟨Z2107,(R Z5740 u96 96),Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z6444,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3719,(R Z7044 u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4018,(R Z7214 u88 88),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R Z5007 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2342,(R Z6026 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z6690 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4302 u86 86),(R Z7432 u28 28),(R u78 Z498 78)⟩,⟨Z1390,Z5310,Z1390,Z1390⟩,⟨(R u113 Z2535 113),Z6155,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R (R Z6804 u68 68) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4628,(R (R Z7648 u28 28) u98 98),(R u15 Z727 15)⟩,⟨Z1897,(R Z5461 u96 96),Z1897,Z1897⟩,⟨Z2781,(R Z6310 u98 98),Z2781,Z2781⟩,⟨Z3564,Z6944,Z3564,Z3564⟩⟩,⟨⟨Z961,(R Z4798 u86 86),Z961,Z961⟩,⟨Z2145,Z5828,Z2145,Z2145⟩,⟨Z2977,(R (R Z6483 u28 28) u116 116),Z2977,Z2977⟩,⟨Z3763,Z7080,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3773,(R Z7087 u88 88),(R u1 Z14 1)⟩,⟨Z969,Z4807,Z969,Z969⟩,⟨Z2156,Z5840,Z2156,Z2156⟩,⟨(R u26 Z2983 26),(R Z6492 u28 28),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z268 u14 14),Z4034,Z7225,(R Z268 u14 14)⟩,⟨Z1183,Z5030,Z1183,Z1183⟩,⟨Z2348,Z6032,Z2348,Z2348⟩,⟨Z3194,Z6696,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z513 15),(R Z4310 u86 86),Z7466,(R u15 Z513 15)⟩,⟨Z1430,(R (R Z5316 u86 86) u96 96),Z1430,Z1430⟩,⟨Z2541,Z6162,Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R Z6817 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4644,(R Z7663 u28 28),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),Z5490,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6320,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3578,(R (R Z6950 u88 88) u99 99),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3847,(R Z7112 u28 28),Z35⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z4858 u96 96),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R Z2214 u44 44),Z5869,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3017 u90 90),(R Z6563 u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4104,Z7270,(R u79 Z341 79)⟩,⟨Z1199,(R Z5201 u86 86),Z1199,Z1199⟩,⟨(R u78 Z2384 78),(R Z6063 u98 98),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u94 Z3218 94),(R Z6716 u68 68),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z565,Z4364,(R (R Z7508 u28 28) u88 88),Z565⟩,⟨(R u94 Z1481 94),(R Z5356 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2595 49),(R Z6194 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R Z6870 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),Z4700,(R Z7742 u98 98),(R u79 Z754 79)⟩,⟨Z1989,(R Z5603 u96 96),Z1989,Z1989⟩,⟨(R u127 Z2847 127),(R (R Z6366 u88 88) u99 99),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,(R (R Z6979 u28 28) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,Z7159,(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),Z4902,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2280 108),(R Z5970 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3068,(R Z6595 u99 99),Z3068,Z3068⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4234,Z7330,(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1286 u90 90),Z5244,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6095,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),(R Z6746 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4488,(R (R Z7561 u88 88) u116 116),(R u15 Z630 15)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5395 u86 86),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2672 u36 36),Z6227,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3465,Z6899,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4743,(R Z7783 u99 99),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5728 u96 96),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2885 u40 40),(R Z6410 u98 98),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3683,Z7026,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3988 u86 86),(R Z7199 u116 116),(R u1 Z211 1)⟩,⟨(R Z1101 u30 30),(R Z4951 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2315,(R Z6006 u68 68),Z2315,Z2315⟩,⟨(R u63 Z3125 63),Z6628,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z459,(R (R Z4271 u86 86) u96 96),(R Z7398 u88 88),Z459⟩,⟨Z1369,Z5295,Z1369,Z1369⟩,⟨(R u49 Z2524 49),Z6120,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R (R Z6776 u68 68) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4539 u96 96),Z7610,(R u78 Z708 78)⟩,⟨Z1783,(R Z5414 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6280,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3531,(R Z6923 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4784 u86 86),(R Z7841 u116 116),(R (R Z915 u86 86) u90 90)⟩,⟨Z2121,(R Z5746 u96 96),Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R (R Z6456 u28 28) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3737,Z7052,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R Z7093 u88 88),(R u65 Z21 65)⟩,⟨Z974,Z4811,Z974,Z974⟩,⟨(R u108 Z2165 108),Z5848,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2992,(R Z6538 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z300,Z4042,(R Z7237 u28 28),Z300⟩,⟨Z1187,Z5038,Z1187,Z1187⟩,⟨(R u38 Z2353 38),Z6040,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3201 u30 30),(R Z6702 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4328 u96 96),Z7488,(R u15 Z524 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5323 u86 86),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),Z6168,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,(R (R (R Z6826 u28 28) u68 68) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),Z4660,(R Z7677 u28 28),(R u79 Z742 79)⟩,⟨(R u38 Z1931 38),Z5495,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2808 63),Z6342,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3593,(R Z6957 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R Z7117 u28 28),(R u1 Z39 1)⟩,⟨Z1023,Z4886,Z1023,Z1023⟩,⟨Z2231,(R Z5915 u98 98),Z2231,Z2231⟩,⟨(R u63 Z3024 63),(R Z6568 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z349,Z4116,Z7288,Z349⟩,⟨Z1203,(R Z5205 u86 86),Z1203,Z1203⟩,⟨(R u78 Z2393 78),Z6070,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u94 Z3222 94),(R (R Z6721 u68 68) u98 98),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4428 u96 96),(R (R Z7523 u88 88) u98 98),(R (R Z588 u28 28) u44 44)⟩,⟨Z1492,(R (R Z5366 u86 86) u96 96),Z1492,Z1492⟩,⟨(R u49 Z2606 49),(R Z6200 u99 99),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3378,(R Z6880 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z763 15),Z4714,(R Z7747 u98 98),(R u15 Z763 15)⟩,⟨(R u104 Z2006 104),(R Z5607 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2855,(R Z6379 u88 88),Z2855,Z2855⟩,⟨Z3644,(R Z6993 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,Z7169,(R u65 Z128 65)⟩,⟨Z1079,Z4933,Z1079,Z1079⟩,⟨(R u108 Z2284 108),(R Z5980 u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6600 u99 99),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4242,(R (R Z7340 u28 28) u116 116),(R u1 Z415 1)⟩,⟨(R u26 Z1298 26),(R Z5260 u96 96),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6100,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R (R Z6750 u68 68) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4504,(R (R Z7565 u88 88) u116 116),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1631 u28 28),(R Z5399 u86 86),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2706 49),Z6232,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,(R Z6905 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4769,Z7804,(R u113 (R u65 Z847 65) 113)⟩,⟨Z2083,(R Z5732 u96 96),Z2083,Z2083⟩,⟨Z2912,(R Z6416 u99 99),Z2912,Z2912⟩,⟨Z3697,(R Z7034 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4000,(R (R Z7203 u28 28) u88 88),(R u65 Z225 65)⟩,⟨Z1153,Z4964,Z1153,Z1153⟩,⟨Z2326,(R Z6015 u68 68),Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R Z6664 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z474,(R Z4292 u86 86),(R (R Z7408 u88 88) u116 116),Z474⟩,⟨Z1376,Z5302,Z1376,Z1376⟩,⟨(R u113 Z2528 113),(R Z6132 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R Z4545 u96 96),Z7629,(R u94 (R u78 Z713 78) 94)⟩,⟨(R Z1789 u36 36),(R Z5432 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2761 38),Z6288,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3542,(R Z6932 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z941,(R Z4791 u86 86),Z7851,Z941⟩,⟨Z2134,(R Z5750 u96 96),Z2134,Z2134⟩,⟨Z2961,(R Z6462 u28 28),Z2961,Z2961⟩,⟨Z3742,Z7066,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R Z7098 u99 99),(R u65 Z25 65)⟩,⟨Z982,(R Z4838 u96 96),Z982,Z982⟩,⟨Z2172,Z5852,Z2172,Z2172⟩,⟨Z3003,(R Z6547 u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z315 15),(R Z4058 u86 86),(R (R Z7254 u98 98) u116 116),(R u15 Z315 15)⟩,⟨Z1191,Z5050,Z1191,Z1191⟩,⟨Z2360,(R Z6048 u88 88),Z2360,Z2360⟩,⟨(R u94 Z3210 94),(R Z6707 u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z544 79),Z4350,(R Z7497 u88 88),(R u79 Z544 79)⟩,⟨Z1447,(R (R Z5341 u86 86) u96 96),Z1447,Z1447⟩,⟨(R u49 Z2549 49),(R Z6178 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R (R Z6842 u68 68) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4676,(R (R Z7685 u28 28) u116 116),(R u79 Z746 79)⟩,⟨(R u38 Z1941 38),Z5503,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2820 63),Z6348,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3615,(R Z6962 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R (R Z7134 u98 98) u116 116),(R u1 Z43 1)⟩,⟨Z1045,Z4892,Z1045,Z1045⟩,⟨(R u108 Z2271 108),(R Z5955 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3049 127),(R Z6579 u99 99),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z370,(R Z4209 u96 96),Z7292,Z370⟩,⟨(R u26 Z1236 26),Z5215,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6080,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6730 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z594,Z4454,(R (R Z7529 u88 88) u98 98),Z594⟩,⟨Z1553,(R (R Z5370 u86 86) u96 96),Z1553,Z1553⟩,⟨(R (R Z2645 u99 99) u116 116),Z6211,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3399,Z6884,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z767 15),Z4722,(R Z7758 u98 98),(R u15 Z767 15)⟩,⟨(R Z2029 u99 99),Z5647,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2870,(R (R Z6390 u88 88) u116 116),Z2870,Z2870⟩,⟨Z3651,(R Z7000 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z158,(R Z3930 u96 96),(R Z7174 u88 88),Z158⟩,⟨Z1086,(R Z4937 u86 86),Z1086,Z1086⟩,⟨(R u108 Z2291 108),(R (R Z5990 u68 68) u98 98),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3101,Z6616,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z440 65),(R Z4254 u86 86),(R (R Z7359 u98 98) u116 116),(R u65 Z440 65)⟩,⟨(R (R u26 Z1312 26) u28 28),(R Z5264 u96 96),(R (R u26 Z1312 26) u28 28),(R (R u26 Z1312 26) u28 28)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6106,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3255 127),(R Z6756 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4524 u96 96),(R (R Z7588 u98 98) u99 99),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5404 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),Z6244,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,Z6913,Z3500,Z3500⟩⟩,⟨⟨Z864,Z4776,(R Z7812 u116 116),Z864⟩,⟨Z2099,(R Z5736 u96 96),Z2099,Z2099⟩,⟨(R u49 Z2929 49),(R Z6438 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3710,(R Z7039 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4006 u96 96),(R Z7211 u88 88),(R u65 Z233 65)⟩,⟨Z1168,(R Z5004 u96 96),Z1168,Z1168⟩,⟨Z2338,(R Z6022 u68 68),Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6670,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4298 u86 86),(R (R Z7424 u28 28) u98 98),(R u78 Z486 78)⟩,⟨Z1387,Z5307,Z1387,Z1387⟩,⟨(R u113 Z2532 113),Z6146,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z4550 u96 96),(R (R (R Z7643 u28 28) u98 98) u99 99),(R u94 (R u78 Z717 78) 94)⟩,⟨(R u38 Z1875 38),(R Z5458 u96 96),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u38 Z2769 38),(R Z6296 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3551,Z6938,Z3551,Z3551⟩⟩,⟨⟨Z951,(R Z4795 u86 86),Z951,Z951⟩,⟨Z2142,Z5823,Z2142,Z2142⟩,⟨(R u26 Z2969 26),(R Z6479 u28 28),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3760,(R Z7072 u98 98),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,Z7106,(R u65 Z30 65)⟩,⟨(R Z991 u28 28),(R Z4854 u96 96),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R Z2187 u98 98),Z5863,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3013 u90 90),(R (R Z6558 u98 98) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4080 u96 96),(R Z7263 u99 99),(R u79 Z331 79)⟩,⟨Z1195,(R Z5195 u86 86),Z1195,Z1195⟩,⟨Z2377,(R Z6054 u28 28),Z2377,Z2377⟩,⟨Z3214,Z6712,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z555 79),Z4355,(R (R (R Z7502 u28 28) u88 88) u98 98),(R u79 Z555 79)⟩,⟨(R Z1471 u30 30),(R Z5348 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2574 113),Z6184,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3341,(R (R Z6847 u68 68) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z750 79),Z4688,(R (R Z7737 u98 98) u99 99),(R u79 Z750 79)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5508,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z6356 u28 28) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3619,(R (R Z6973 u28 28) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,Z7146,(R u65 Z67 65)⟩,⟨Z1064,Z4898,Z1064,Z1064⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5960 u68 68),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3057 127),(R Z6588 u99 99),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4222,(R (R Z7310 u88 88) u98 98),(R Z378 u40 40)⟩,⟨Z1274,Z5220,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6090 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R (R Z6736 u28 28) u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4468,(R Z7544 u88 88),(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5391 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),Z6220,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3434,(R Z6889 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4734,(R (R Z7766 u98 98) u116 116),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u104 Z2064 104),(R Z5660 u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2880 u40 40),(R Z6398 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3672,(R Z7013 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z194,Z3974,Z7187,Z194⟩,⟨Z1095,(R Z4946 u86 86),Z1095,Z1095⟩,⟨Z2303,(R (R Z5995 u68 68) u99 99),Z2303,Z2303⟩,⟨(R u108 Z3113 108),Z6623,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4266 u86 86),Z7394,(R u65 Z449 65)⟩,⟨(R Z1362 u28 28),Z5288,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2514 49),(R Z6115 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R Z6763 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z4534 u96 96),(R Z7596 u98 98),(R u94 (R u78 Z703 78) 94)⟩,⟨(R u38 Z1729 38),(R Z5409 u86 86),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2738 113),(R Z6256 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z6918 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4780,Z7817,(R (R Z911 u86 86) u90 90)⟩,⟨Z2108,(R Z5741 u96 96),Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z6446,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3722,Z7047,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z247,Z4024,(R Z7215 u28 28),Z247⟩,⟨(R Z1177 u88 88),(R Z5008 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2343,(R Z6027 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6691 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z500,(R Z4303 u86 86),(R Z7433 u28 28),Z500⟩,⟨Z1392,Z5311,Z1392,Z1392⟩,⟨(R u113 Z2536 113),Z6156,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4632,(R (R (R Z7649 u28 28) u98 98) u116 116),(R u15 Z728 15)⟩,⟨Z1911,(R Z5462 u96 96),Z1911,Z1911⟩,⟨Z2790,(R Z6311 u98 98),Z2790,Z2790⟩,⟨Z3566,Z6945,Z3566,Z3566⟩⟩,⟨⟨Z964,Z4800,Z964,Z964⟩,⟨Z2146,Z5832,Z2146,Z2146⟩,⟨(R u26 Z2978 26),(R (R Z6484 u28 28) u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3764,(R Z7082 u88 88),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7089 u88 88),(R u1 Z18 1)⟩,⟨Z970,Z4808,Z970,Z970⟩,⟨(R Z2159 u44 44),Z5843,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u26 Z2984 26),(R (R Z6534 u98 98) u99 99),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u78 Z275 78),Z4036,Z7226,(R u78 Z275 78)⟩,⟨Z1184,Z5032,Z1184,Z1184⟩,⟨Z2349,Z6034,Z2349,Z2349⟩,⟨Z3198,Z6698,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z517 15),Z4320,Z7484,(R u15 Z517 15)⟩,⟨Z1440,(R Z5319 u86 86),Z1440,Z1440⟩,⟨(R u49 Z2542 49),Z6163,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),(R (R (R Z6819 u28 28) u68 68) u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4648,(R (R Z7664 u28 28) u116 116),(R u15 Z737 15)⟩,⟨Z1923,Z5491,Z1923,Z1923⟩,⟨(R (R Z2804 u86 86) u102 102),Z6336,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3579,(R Z6951 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7114 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z1020 u68 68) u116 116),Z4879,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u108 Z2218 108),Z5870,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3018,(R Z6564 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),Z4108,Z7279,(R u79 Z343 79)⟩,⟨Z1200,(R Z5202 u86 86),Z1200,Z1200⟩,⟨Z2386,(R Z6064 u98 98),Z2386,Z2386⟩,⟨(R u94 Z3219 94),(R (R Z6717 u68 68) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z567,Z4366,(R (R (R Z7509 u28 28) u88 88) u116 116),Z567⟩,⟨(R u94 Z1482 94),(R Z5359 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2596 49),(R Z6195 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R Z6873 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z755 79),Z4704,(R Z7744 u98 98),(R u79 Z755 79)⟩,⟨(R Z1999 u40 40),(R Z5604 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z6368 u88 88) u99 99),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,(R Z6980 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,Z7162,(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R Z4921 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2281 108),(R (R Z5974 u68 68) u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3071,(R Z6596 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z406,Z4237,(R (R Z7333 u28 28) u98 98),Z406⟩,⟨Z1287,(R Z5247 u96 96),Z1287,Z1287⟩,⟨(R (R Z2476 u40 40) u44 44),Z6096,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R Z6747 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4496,(R Z7562 u88 88),(R u15 Z633 15)⟩,⟨(R (R Z1628 u28 28) u30 30),(R Z5396 u86 86),(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R Z2673 u36 36),Z6228,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3467,Z6900,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4747,(R Z7793 u99 99),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5729 u96 96),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u104 Z2888 104),(R Z6411 u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3684,(R Z7031 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3990,Z7200,(R u1 Z212 1)⟩,⟨(R Z1102 u30 30),(R Z4955 u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2318,(R Z6007 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3127 63),Z6659,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4272 u86 86) u96 96),(R (R Z7399 u28 28) u88 88),(R u26 Z462 26)⟩,⟨Z1370,Z5297,Z1370,Z1370⟩,⟨(R u113 Z2525 113),(R Z6124 u28 28),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z6777 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R Z4540 u96 96),Z7611,(R u94 (R u78 Z709 78) 94)⟩,⟨(R Z1786 u36 36),(R Z5415 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2750,(R Z6282 u116 116),Z2750,Z2750⟩,⟨Z3536,(R Z6929 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z917,(R Z4786 u86 86),Z7842,Z917⟩,⟨Z2130,(R Z5747 u96 96),Z2130,Z2130⟩,⟨(R u113 Z2955 113),(R (R Z6458 u28 28) u99 99),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3738,(R Z7054 u88 88),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7094 u88 88),(R u65 Z22 65)⟩,⟨Z976,Z4812,Z976,Z976⟩,⟨(R u108 Z2166 108),Z5849,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2994,(R Z6539 u98 98),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z302 15),Z4044,(R Z7249 u98 98),(R u15 Z302 15)⟩,⟨Z1188,Z5039,Z1188,Z1188⟩,⟨Z2354,Z6042,Z2354,Z2354⟩,⟨(R Z3203 u30 30),(R Z6703 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),Z4340,(R (R Z7489 u28 28) u88 88),(R u15 Z531 15)⟩,⟨(R Z1444 u90 90),(R Z5324 u86 86),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2546 49),Z6170,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,(R (R Z6827 u28 28) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z743 79),Z4664,(R (R Z7682 u28 28) u116 116),(R u79 Z743 79)⟩,⟨(R u38 Z1932 38),Z5498,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2811 63),Z6344,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R Z6958 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7129 u98 98),(R u1 Z40 1)⟩,⟨Z1025,Z4887,Z1025,Z1025⟩,⟨(R Z2241 u99 99),(R Z5918 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3025 63),(R Z6570 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,Z4120,Z7289,Z353⟩,⟨Z1204,(R Z5206 u86 86),Z1204,Z1204⟩,⟨(R Z2395 u102 102),Z6071,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u94 Z3223 94),(R Z6723 u68 68),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4440,(R (R Z7525 u88 88) u98 98),(R (R Z589 u28 28) u44 44)⟩,⟨Z1499,(R (R Z5367 u86 86) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6202,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R (R Z6881 u68 68) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z764 15),Z4716,(R Z7755 u98 98),(R u15 Z764 15)⟩,⟨(R u104 Z2007 104),Z5628,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2859,(R Z6380 u88 88),Z2859,Z2859⟩,⟨Z3645,(R Z6997 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3885,(R Z7170 u116 116),(R (R Z139 u68 68) u99 99)⟩,⟨Z1080,Z4934,Z1080,Z1080⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z5982 u28 28) u68 68),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6607,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4244,(R Z7341 u28 28),(R u1 Z426 1)⟩,⟨(R u26 Z1308 26),(R Z5261 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6102,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3252 127),(R Z6751 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4508,(R Z7566 u88 88),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1659,(R Z5400 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2707 49),Z6236,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R Z6907 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4771,(R Z7805 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2084,(R Z5733 u96 96),Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z6434,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3699,(R Z7035 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4002,(R (R Z7205 u88 88) u98 98),(R u65 Z226 65)⟩,⟨Z1154,Z4965,Z1154,Z1154⟩,⟨Z2327,(R Z6016 u68 68),Z2327,Z2327⟩,⟨(R u127 Z3151 127),Z6666,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4294 u86 86),(R Z7409 u88 88),(R u26 Z475 26)⟩,⟨Z1377,Z5303,Z1377,Z1377⟩,⟨(R u113 Z2529 113),(R Z6135 u99 99),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z6791 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R Z4546 u96 96),(R Z7630 u116 116),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1871,(R Z5443 u96 96),Z1871,Z1871⟩,⟨Z2762,Z6290,Z2762,Z2762⟩,⟨Z3545,Z6933,Z3545,Z3545⟩⟩,⟨⟨Z948,(R Z4792 u86 86),(R Z7852 u116 116),Z948⟩,⟨Z2135,(R Z5751 u96 96),Z2135,Z2135⟩,⟨Z2965,(R Z6464 u28 28),Z2965,Z2965⟩,⟨Z3756,Z7067,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,Z7101,(R u65 Z27 65)⟩,⟨Z983,(R Z4851 u96 96),Z983,Z983⟩,⟨(R u108 Z2174 108),Z5853,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3005,(R Z6548 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z318 15),(R Z4060 u86 86),(R Z7255 u98 98),(R u15 Z318 15)⟩,⟨Z1192,Z5051,Z1192,Z1192⟩,⟨(R u38 Z2362 38),Z6050,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3211,(R Z6708 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z545 79),Z4352,(R (R Z7498 u88 88) u116 116),(R u79 Z545 79)⟩,⟨Z1464,(R Z5344 u86 86),Z1464,Z1464⟩,⟨(R u49 Z2550 49),(R Z6179 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,(R (R Z6844 u68 68) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),Z4678,(R (R Z7686 u28 28) u116 116),(R u79 Z747 79)⟩,⟨(R u38 Z1942 38),Z5504,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2823 63),(R Z6350 u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3616,(R Z6968 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7135 u98 98),(R u1 Z44 1)⟩,⟨Z1046,Z4894,Z1046,Z1046⟩,⟨(R u108 Z2272 108),(R Z5956 u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3050 127),(R Z6580 u99 99),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4210 u96 96),(R Z7293 u88 88),(R Z375 u40 40)⟩,⟨(R u26 Z1245 26),Z5217,(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6086,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6731 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4456,(R (R Z7530 u88 88) u98 98),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5371 u86 86) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6212,Z2652,Z2652⟩,⟨Z3420,Z6885,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z768 15),Z4724,(R (R Z7763 u98 98) u116 116),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5657 u96 96),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2872,(R (R Z6392 u88 88) u116 116),Z2872,Z2872⟩,⟨Z3665,(R Z7007 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3950,(R Z7176 u28 28),(R Z164 u36 36)⟩,⟨Z1088,(R Z4939 u86 86),Z1088,Z1088⟩,⟨Z2295,(R (R Z5991 u68 68) u98 98),Z2295,Z2295⟩,⟨(R u108 Z3107 108),(R Z6619 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4256 u86 86),(R Z7361 u98 98),(R u65 Z441 65)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z5265 u96 96),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u49 Z2509 49),Z6110,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z6760 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4528 u96 96),(R Z7591 u98 98),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5405 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6246 u28 28),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3505,(R Z6914 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u26 Z875 26),Z4777,Z7813,(R u26 Z875 26)⟩,⟨Z2104,(R Z5737 u96 96),Z2104,Z2104⟩,⟨(R u49 Z2930 49),(R Z6440 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3716,(R Z7041 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4007 u96 96),(R (R Z7212 u88 88) u116 116),(R u65 Z237 65)⟩,⟨Z1171,(R Z5005 u96 96),Z1171,Z1171⟩,⟨Z2339,(R Z6023 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z6671,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4300 u86 86),(R Z7426 u28 28),(R u78 Z492 78)⟩,⟨Z1388,Z5308,Z1388,Z1388⟩,⟨(R u113 Z2533 113),Z6148,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R (R Z6802 u68 68) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4552 u96 96),(R (R Z7644 u28 28) u98 98),(R u78 Z719 78)⟩,⟨(R u38 Z1879 38),(R Z5459 u96 96),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2773 38),Z6298,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3553,Z6942,Z3553,Z3553⟩⟩,⟨⟨Z952,(R Z4796 u86 86),Z952,Z952⟩,⟨Z2143,Z5824,Z2143,Z2143⟩,⟨Z2971,(R Z6480 u28 28),Z2971,Z2971⟩,⟨Z3761,Z7074,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7108 u28 28) u98 98),(R u65 Z31 65)⟩,⟨Z998,(R Z4855 u96 96),Z998,Z998⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R Z3014 u90 90),(R (R Z6559 u98 98) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4092,(R Z7264 u99 99),(R u79 Z334 79)⟩,⟨Z1196,(R Z5196 u86 86),Z1196,Z1196⟩,⟨(R u78 Z2378 78),(R Z6055 u28 28),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3215,(R Z6713 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),Z4356,(R (R (R Z7503 u28 28) u88 88) u99 99),(R u79 Z556 79)⟩,⟨(R u94 Z1478 94),(R Z5349 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2576 113),(R Z6186 u28 28),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3351,(R Z6859 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),Z4692,(R (R (R Z7738 u98 98) u99 99) u116 116),(R u79 Z751 79)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5587 u96 96),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2840 127),(R (R Z6362 u88 88) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3620,(R Z6974 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,Z7148,(R u65 Z69 65)⟩,⟨Z1069,Z4899,Z1069,Z1069⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5962 u68 68),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3061 127),(R (R Z6590 u99 99) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z379 u40 40),Z4225,(R (R Z7317 u88 88) u116 116),(R Z379 u40 40)⟩,⟨(R Z1282 u90 90),Z5221,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6091 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z6738 u68 68) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4470 u96 96),(R Z7553 u88 88),(R u108 Z610 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5392 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2669,(R Z6222 u116 116),Z2669,Z2669⟩,⟨Z3437,(R Z6891 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z789 79),(R Z4735 u86 86),(R (R Z7767 u98 98) u116 116),(R u79 Z789 79)⟩,⟨(R u104 Z2065 104),Z5688,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2882 u40 40),(R Z6399 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3675,Z7014,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3976,(R Z7188 u88 88),(R u1 Z195 1)⟩,⟨(R Z1097 u30 30),(R Z4947 u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2312,(R (R Z5996 u68 68) u99 99),Z2312,Z2312⟩,⟨(R u108 Z3116 108),Z6624,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4268 u86 86),(R Z7395 u116 116),(R u65 Z450 65)⟩,⟨(R Z1363 u28 28),Z5290,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2515 49),(R Z6116 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z4536 u96 96),(R Z7603 u99 99),(R u94 (R u78 Z705 78) 94)⟩,⟨(R u38 Z1730 38),(R Z5411 u86 86),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2739 113),(R Z6260 u99 99),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3519,Z6919,Z3519,Z3519⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z4781,(R Z7837 u116 116),(R (R Z912 u86 86) u90 90)⟩,⟨Z2109,(R Z5743 u96 96),Z2109,Z2109⟩,⟨(R u113 Z2946 113),Z6448,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3724,Z7049,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z250,Z4028,(R Z7217 u98 98),Z250⟩,⟨(R Z1179 u88 88),(R Z5009 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2344,(R Z6028 u68 68),Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z6692 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4304 u86 86),(R (R Z7450 u98 98) u116 116),(R u78 Z503 78)⟩,⟨Z1393,Z5312,Z1393,Z1393⟩,⟨(R u113 Z2537 113),(R Z6158 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R (R Z6808 u68 68) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4634,(R (R Z7650 u28 28) u98 98),(R u15 Z730 15)⟩,⟨(R Z1918 u102 102),(R Z5463 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2800 u102 102),(R Z6312 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3569,(R Z6946 u88 88),Z3569,Z3569⟩⟩,⟨⟨Z965,Z4801,Z965,Z965⟩,⟨Z2153,Z5833,Z2153,Z2153⟩,⟨Z2979,(R Z6486 u28 28),Z2979,Z2979⟩,⟨Z3765,(R (R Z7083 u28 28) u88 88),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38491 ok38491)
