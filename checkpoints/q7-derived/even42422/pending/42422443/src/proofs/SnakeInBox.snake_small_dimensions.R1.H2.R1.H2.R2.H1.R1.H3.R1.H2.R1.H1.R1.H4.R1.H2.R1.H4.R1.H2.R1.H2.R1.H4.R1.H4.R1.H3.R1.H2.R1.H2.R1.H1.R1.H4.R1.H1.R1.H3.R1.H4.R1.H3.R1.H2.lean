import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s37409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 7748569341049868779540) (lf 57349)) (node (lf 31338833158153) (lf 837764092583575568) (lf 107759388131396) (lf 31338833158153)) (node (lf 1810641) (lf 9298122900026426048596) (lf 1810641) (lf 1810641)) (node (lf 16175194287) (lf 1004413780195098684) (lf 16175194287) (lf 16175194287))) (node (node (lf 1663115) (lf 107213658325008) (lf 7674737337554715590692) (lf 1663115)) (node (lf 385065) (lf 8264898035527627112476) (lf 385065) (lf 385065)) (node (lf 51132995625029) (lf 1004413776705437704) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 945870277333106768) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237129) (lf 981891932693938220) (lf 8117450191423830261802) (lf 1237129)) (node (lf 9076653869361651826838) (lf 9297978760649094119464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 846766896274964516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 6272640657369000624136) (lf 1056887) (lf 1056887))) (node (node (lf 1237135) (lf 1080977171206242382) (lf 9002902921859335503928) (lf 1237135)) (node (lf 466977) (lf 9298276000423524368428) (lf 466977) (lf 466977)) (node (lf 1892515) (lf 1004413778987139114) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 1098953083654569992) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597575) (lf 3375457) (lf 6936723459416915230756) (lf 1597575)) (node (lf 101166412497032) (lf 1080959575597105168) (lf 1098987168515031110) (lf 101166412497032)) (node (lf 113813078204559) (lf 9150593984532266614870) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541456) (lf 909834883244310596) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5301985295) (lf 119859854393360) (lf 9002956954059747770404) (lf 5301985295)) (node (lf 1466419) (lf 8855220867485170778140) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 860277698713649172) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710125199416) (lf 122609640210514) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107389979) (lf 927848737299611694) (lf 7674674294856513683506) (lf 6107389979)) (node (lf 1531963) (lf 8265123222106065813544) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 990896932388569124) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 7231925392399170682888) (lf 2056415) (lf 2056415))) (node (node (lf 303139) (lf 1135023665269669972) (lf 1098979471933636664) (lf 303139)) (node (lf 15369543813) (lf 9298113871936450363438) (lf 15369543813) (lf 15369543813)) (node (lf 7852564517) (lf 1004406082942500914) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 9002758786880050085908) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3309933) (lf 6936777502612443775012) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1008919572671741968) (lf 1098992666073170000) (lf 8633859947400709554314)) (node (lf 7583965201) (lf 105015709261880) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 1098986069003329604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 9002839861568947552294) (lf 14161191059)) (node (lf 4094058517) (lf 9298113862040845713436) (lf 4094058517) (lf 4094058517)) (node (lf 65426780905495) (lf 882810540257738772) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980598971) (lf 134148204068959) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164998020239958042) (lf 927848737836482614) (lf 9002893911361545863218) (lf 10478164998020239958042)) (node (lf 9224227824150619963546) (lf 8264925065921484406828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9298167940976811344028) (lf 860290894061338662) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056889) (lf 9002839845076273135624) (lf 1056889) (lf 1056889))) (node (node (lf 1026913085091496068) (lf 1080987066810892384) (lf 9002920938456868274236) (lf 1026913085091496068)) (node (lf 7047012421) (lf 9150539923744552026166) (lf 7047012421) (lf 7047012421)) (node (lf 1108016365720617126) (lf 97863783407666) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375425) (lf 7748461254658811691028) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 7231970443788607258660) (lf 11208351879)) (node (lf 12684992677) (lf 1080983764853276688) (lf 12684992677) (lf 12684992677)) (node (lf 102158438020456222074355730) (lf 801715506838388744) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028053) (lf 122608834936902) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408773) (lf 783718705078321192) (lf 6789203553321033809962) (lf 14295408773)) (node (lf 11363716799950966112276) (lf 7822194198753371848744) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16711950549) (lf 81370840555540) (lf 16711950549) (lf 16711950549)) (node (lf 114852675792889672121417788) (lf 666607518621007880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270359) (lf 963877535123947578) (lf 8117414170323392626744) (lf 270359)) (node (lf 8389107757) (lf 7896161321232462676012) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 105014501376038) (lf 15101305041) (lf 15101305041)) (node (lf 3318163) (lf 7674737322161552801800) (lf 3318163) (lf 3318163))) (node (node (lf 8486322021408760414342) (lf 1008892084880637968) (lf 891820485607211076) (lf 8486322021408760414342)) (node (lf 12175328519691862294538) (lf 9298113889528636407886) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1126030764498567338) (lf 945857083193573432) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195211) (lf 7674728321559367811092) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548869) (lf 3490135) (lf 9002947938064399990804) (lf 548869)) (node (lf 7046897705) (lf 981879282806915088) (lf 7748569368537659473990) (lf 7046897705)) (node (lf 44535523139655) (lf 9298140914424935563348) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 105015977771068) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 107214061027344) (lf 9002902910864219226148) (lf 13624500363)) (node (lf 925743) (lf 6420241642551826022428) (lf 925743) (lf 925743)) (node (lf 46734814781461) (lf 1004418174752014344) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 1004423677142073424) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319061) (lf 1080958479508570156) (lf 891806191956049962) (lf 1319061)) (node (lf 8120639543) (lf 7822347321140702724136) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057755) (lf 1004410480049553444) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 747672311913824264) (lf 1007727) (lf 1007727))) (node (node (lf 1826959) (lf 1135020368882270286) (lf 7748569360841078079544) (lf 1826959)) (node (lf 565315) (lf 9150404811357684154414) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 105014769811498) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 6936714443421567451156) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3490145) (lf 747687705345048612) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 963870381587218448) (lf 9002947967751213940810) (lf 90068884478223274941366282)) (node (lf 8781650092566125297806) (lf 8855446081551400173658) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 945863686705791044) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 131954482479120) (lf 90167202086948) (lf 13892706439)) (node (lf 133602945163411) (lf 7822239228152575868956) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 1004393986301149204) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283577) (lf 1098993765584724050) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 9002839868166017318962) (lf 14698127515)) (node (lf 11585104750433446281242) (lf 8855446054063609479208) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16980353243) (lf 122606553202724) (lf 16980353243) (lf 16980353243)) (node (lf 2023615) (lf 801715507442368520) (lf 2023615) (lf 2023615))) (node (node (lf 1368227) (lf 1008923977362178134) (lf 7674728343549600366652) (lf 1368227)) (node (lf 5839118407) (lf 8855419035764380090414) (lf 5839118407) (lf 5839118407)) (node (lf 15369543845) (lf 891817741525762098) (lf 15369543845) (lf 15369543845)) (node (lf 3326251) (lf 6789203541226405904404) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1613957) (lf 3309941) (lf 8117369123332002562084) (lf 1613957)) (node (lf 3020251173) (lf 963886874261880848) (lf 115455969525842) (lf 3020251173)) (node (lf 132506252353743) (lf 860268901815189512) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727329415253) (lf 1004413780866187334) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161240211) (lf 927848736091652124) (lf 846767996390572070) (lf 14161240211)) (node (lf 7852154901) (lf 8265123215508996046876) (lf 7852154901) (lf 7852154901)) (node (lf 14430134471) (lf 1004411578487455764) (lf 14430134471) (lf 14430134471)) (node (lf 16846250171) (lf 134155384815724) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 981884785264377910) (lf 909824988243640370) (lf 103914386186389)) (node (lf 4094124077) (lf 7822239236948668891180) (lf 4094124077) (lf 4094124077)) (node (lf 778327) (lf 882796792805621798) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 7674692286165279014920) (lf 17249050873) (lf 17249050873))) (node (node (lf 88859811120682653817520134) (lf 1135030264486920288) (lf 945859282820808764) (lf 88859811120682653817520134)) (node (lf 7047012361) (lf 9150666024534118629430) (lf 7047012361) (lf 7047012361)) (node (lf 8121032745) (lf 860290895269298232) (lf 8121032745) (lf 8121032745)) (node (lf 3522881) (lf 9002839851673342902292) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 7748479277853414228004) (lf 13356032135)) (node (lf 11142328842320922066958) (lf 1117015860944044048) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 120410819158163) (lf 1004403881100640264) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863588) (lf 936859779543466058) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237139) (lf 927848736896958504) (lf 8117396148228301717546) (lf 1237139)) (node (lf 11437512781245968695334) (lf 8855211866882985787432) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 136354475983060) (lf 122605479493652) (lf 136354475983060) (lf 136354475983060)) (node (lf 139105067049149) (lf 6272631650169745866760) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221199) (lf 1080971125435793466) (lf 7305793459875714990136) (lf 221199)) (node (lf 139100906021037) (lf 9150539918246993887276) (lf 139100906021037) (lf 139100906021037)) (node (lf 942181) (lf 91266713640998) (lf 942181) (lf 942181)) (node (lf 3408145) (lf 891787500258377736) (lf 3408145) (lf 3408145))) (node (node (lf 31338833174565) (lf 774711497837576208) (lf 909834884116725828) (lf 31338833174565)) (node (lf 13893197963) (lf 9150548944137946316878) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144620) (lf 105015709335608) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359055) (lf 882786898073387028) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 9002956945263654748180) (lf 1106053)) (node (lf 92919941079177) (lf 1135001672419213328) (lf 9002947965552190685254) (lf 92919941079177)) (node (lf 100948774286038799349235726) (lf 9150666041026793046100) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695761) (lf 103361341546556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11611119749) (lf 107214866432016) (lf 909817291930681380) (lf 11611119749)) (node (lf 368657) (lf 8264916049926136627228) (lf 368657) (lf 368657)) (node (lf 64327672045589) (lf 74773770788872) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 114362027966544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416458889) (lf 1116999921515298860) (lf 936842187961401386) (lf 12416458889)) (node (lf 991289) (lf 8043735271623384268840) (lf 991289) (lf 991289)) (node (lf 68725718605853) (lf 909817291058266148) (lf 68725718605853) (lf 68725718605853)) (node (lf 14093889000144529899614) (lf 6936741458422261956616) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 270365) (lf 981901280086278228) (lf 9002947957855609290808) (lf 270365)) (node (lf 1614019) (lf 9150422825756193669166) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 93465736896554) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 7748371182666264117268) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 7231889378995314442276) (lf 1409359877)) (node (lf 129204361732267) (lf 954865381221548048) (lf 1098989367538286666) (lf 129204361732267)) (node (lf 6510223439) (lf 9298239996915272777818) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 1004423676336767044) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512728584) (lf 136352529055760) (lf 6789203551122010554406) (lf 10035389081661512728584)) (node (lf 1089971177395601554) (lf 9150422815860589019164) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443416773) (lf 801722103908155412) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 120953527591004) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 1080959579020197934) (lf 846774593460338738) (lf 14698111115)) (node (lf 138001394393267) (lf 9298239969427482083368) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218709) (lf 1098968476817285156) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445859000902036996286) (lf 7231952413996934955016) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3020234789) (lf 1135024764781297750) (lf 882808888305942588) (lf 3020234789)) (node (lf 118211393151111) (lf 9150593962542034059310) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 936853737799548978) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 7674647256766074994708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3449251) (lf 6936804524210208047140) (lf 1105927)) (node (lf 59927477723179) (lf 1117009263874179088) (lf 1098999263142936668) (lf 59927477723179)) (node (lf 50033618231379) (lf 738665112055087112) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306045013) (lf 945864779774967878) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1946329107) (lf 963877533110681628) (lf 882796793409601574) (lf 1946329107)) (node (lf 3825508373) (lf 8855446047466539712540) (lf 3825508373) (lf 3825508373)) (node (lf 14430036119) (lf 1004417076045676564) (lf 14430036119) (lf 14430036119)) (node (lf 68727732019293) (lf 6567707497755597504520) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914654638229) (lf 1116999922186387510) (lf 990889781804892210) (lf 103914654638229)) (node (lf 8389107771) (lf 7822257251347178405932) (lf 8389107771) (lf 8389107771)) (node (lf 1827031) (lf 909818390569893926) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 9002857859474782650376) (lf 17249018081) (lf 17249018081))) (node (node (lf 100616656707719) (lf 1135043458626453624) (lf 9003002003250161090620) (lf 100616656707719)) (node (lf 7047094281) (lf 8855401027962940342330) (lf 7047094281) (lf 7047094281)) (node (lf 7315742763) (lf 1004410481391730744) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 7674692292762348781588) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11342520453) (lf 3539327) (lf 9002857874867945439268) (lf 11342520453)) (node (lf 131403384938639) (lf 1135043453861691408) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092909203) (lf 882810539452432392) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748884) (lf 111063493050442) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12282159251) (lf 1008913530189774888) (lf 7231970447087142141994) (lf 12282159251)) (node (lf 135802102669491) (lf 7895990182247599030312) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 860278799299035172) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664395965) (lf 7231862342004387381256) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 954876381639639118) (lf 8117450199120411656248) (lf 1319067)) (node (lf 138551150198956) (lf 8855401020266358947884) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892581) (lf 860285396771553322) (lf 1892581) (lf 1892581)) (node (lf 3227925) (lf 936823496263729160) (lf 3227925) (lf 3227925))) (node (node (lf 2751782921) (lf 954855485616750608) (lf 936856481612562500) (lf 2751782921)) (node (lf 14027415749) (lf 8855446074954330406990) (lf 14027415749) (lf 14027415749)) (node (lf 1957999) (lf 101162318291000) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 8117459186528457113620) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 81371109064724) (lf 1597573)) (node (lf 101166412513444) (lf 954858784151683088) (lf 990900776652734534) (lf 101166412513444)) (node (lf 131405666967751) (lf 8855419057754612645974) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584161873) (lf 891820491177246788) (lf 7584161873) (lf 7584161873))) (node (node (lf 94568470102148) (lf 116561319460880) (lf 936838889426518052) (lf 94568470102148)) (node (lf 925737) (lf 6862972507520915324956) (lf 925737) (lf 925737)) (node (lf 12544308438262509764628) (lf 122604674187272) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 113643749955258445950943288) (lf 1098992666073096272) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828750302433935496) (lf 878301994572759086) (lf 1098971775352274986) (lf 828750302433935496)) (node (lf 136901614297257) (lf 9298113868637915480104) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718556701) (lf 1004417077119418404) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 765686710423339016) (lf 2105567) (lf 2105567))) (node (node (lf 794657) (lf 1080980469741125716) (lf 990893080071340088) (lf 794657)) (node (lf 1613893) (lf 7896161322331974303790) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 860288695843356722) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 9002749779680795328532) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 765702103586127908) (lf 4630683653)) (node (lf 129205167055019) (lf 1116994970222805008) (lf 990906274210873424) (lf 129205167055019)) (node (lf 53331750412305) (lf 9298276029010826690656) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 107764958199876) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 878296495806578716) (lf 7674674288259443916838) (lf 5570453523)) (node (lf 3825623077) (lf 8043735265026314502172) (lf 3825623077) (lf 3825623077)) (node (lf 134705007206549) (lf 1004403881905946644) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255135803) (lf 12818677864) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 1135002774548742190) (lf 7674728338052042227762) (lf 51131384569877)) (node (lf 138001260109995) (lf 7600842279266732589100) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353237) (lf 801731999512805414) (lf 16980353237) (lf 16980353237)) (node (lf 8658067553) (lf 7748461248061741924360) (lf 8658067553) (lf 8658067553))) (node (node (lf 125905424130181) (lf 1080983770423492698) (lf 891816087292264508) (lf 125905424130181)) (node (lf 1035941177349128326) (lf 9298276001523035996206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 105015306682418) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 7231952420594004721684) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 8117396144929766834212) (lf 9597689991)) (node (lf 59927477723173) (lf 1080981565829988368) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020456222141603906) (lf 1004393985495842824) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 108864469794886) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312403) (lf 1080971123422527516) (lf 9002947947960004640806) (lf 10537312403)) (node (lf 7852236837) (lf 9298275991627431346204) (lf 7852236837) (lf 7852236837)) (node (lf 1761493) (lf 990896931314827284) (lf 1761493) (lf 1761493)) (node (lf 68727329235005) (lf 7305577260705321746440) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730837) (lf 927848738104918074) (lf 7231970454783723536440) (lf 121508719730837)) (node (lf 1024061) (lf 8043708252224643252268) (lf 1024061) (lf 1024061)) (node (lf 12986944728738600452128) (lf 1004417077253636134) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3219847) (lf 8117450172732132589576) (lf 3219847) (lf 3219847))) (node (node (lf 127005875364007) (lf 819740897712504848) (lf 7674737355146901635140) (lf 127005875364007)) (node (lf 50033081278475) (lf 8043735292514105196622) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 1004413779926663224) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 846758101054357524) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033517067) (lf 138551552344099) (lf 8117450188125295378468) (lf 5033517067)) (node (lf 1071961176664227982) (lf 6862945485923151052828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 891787499385962504) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 122609103372362) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 783720904101576748) (lf 846770195682263082) (lf 14429905047)) (node (lf 135801968418983) (lf 9297942731852075089960) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 1004400584444756004) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606779068) (lf 8117306057544056471560) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1269911) (lf 981897979403911246) (lf 7674737348549831868472) (lf 1269911)) (node (lf 1564859) (lf 8855446056262632734764) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 882798991828877354) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 9002956938666584981512) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241161) (lf 1116985074618007568) (lf 945863680867319876) (lf 57727112241161)) (node (lf 1663173) (lf 9298239990318203011150) (lf 1663173) (lf 1663173)) (node (lf 7449731119) (lf 882810542942093372) (lf 7449731119) (lf 7449731119)) (node (lf 3293523) (lf 7674755343157132083220) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 8117504222524730900500) (lf 90117)) (node (lf 57728185999397) (lf 927836086473162768) (lf 1098986069003403332) (lf 57728185999397)) (node (lf 1810629) (lf 8265123246295321624660) (lf 1810629) (lf 1810629)) (node (lf 16040943823) (lf 1004417078730031164) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 94568939094032) (lf 8117459195324550135844) (lf 11476787339)) (node (lf 3154452497) (lf 8855193845887406506012) (lf 3154452497) (lf 3154452497)) (node (lf 64327672045651) (lf 936823495659749384) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130775) (lf 1004418179583852624) (lf 16712130775) (lf 16712130775))) (node (node (lf 1515671) (lf 1008900885470511148) (lf 882798992432857130) (lf 1515671)) (node (lf 9076653868811560468630) (lf 8855274917277769089064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1004406082002976804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 6789149491433807593480) (lf 1056879) (lf 1056879))) (node (node (lf 1564823) (lf 1080977173353726030) (lf 909828286778523704) (lf 1564823)) (node (lf 1056825) (lf 7822239238048180518958) (lf 1056825) (lf 1056825)) (node (lf 1990891) (lf 936842187357421610) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 1098953083654602760) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3408225) (lf 7674593222366639472676) (lf 1204363)) (node (lf 1400875) (lf 1116988373152940048) (lf 1098987168515063878) (lf 1400875)) (node (lf 131405532717199) (lf 9298167937122211463254) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541456) (lf 1004413780731969604) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745222795) (lf 123156241842192) (lf 990882084955062308) (lf 11745222795)) (node (lf 3959873587) (lf 9150368772665060474908) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785941) (lf 738671709124853780) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130805) (lf 115455969452114) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361555) (lf 954858789453594670) (lf 8117396152626348228658) (lf 10537361555)) (node (lf 33539064487979) (lf 8855419032465845207080) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 990882084351082532) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 7305712368694143107080) (lf 2056383) (lf 2056383))) (node (node (lf 319523) (lf 1135023667417153620) (lf 1098979471933669432) (lf 319523)) (node (lf 125908377182341) (lf 8265105211006091182126) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 882810542271004722) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 6789167512429386874900) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 7231925407792333471780) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 1080977167783411728) (lf 1098992666073202768) (lf 8633913990596238000266)) (node (lf 62128917192721) (lf 107764958093380) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 1099000917779185732) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 7231970444888118886438) (lf 12013723795)) (node (lf 7852236851) (lf 8043744272225569259548) (lf 7852236851) (lf 7852236851)) (node (lf 12618104422856248672326) (lf 882786897200971796) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846315739) (lf 134155384815720) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164998020038606868) (lf 954863187500105782) (lf 7674737345251296985138) (lf 10478164998020038606868)) (node (lf 9224227823600260169882) (lf 8855220876281263800364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 846767995786592294) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 7231970428395444469768) (lf 8657969249) (lf 8657969249))) (node (node (lf 1026915284114751620) (lf 1080987068958376032) (lf 936852083566051388) (lf 1026915284114751620)) (node (lf 4765294601) (lf 8265105215404137693238) (lf 4765294601) (lf 4765294601)) (node (lf 8121098345) (lf 122607492759602) (lf 8121098345) (lf 8121098345)) (node (lf 3408193) (lf 8117396136133673811988) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 7305757420083579682852) (lf 13355835527)) (node (lf 103365704237220) (lf 1117012562409111568) (lf 103365704237220) (lf 103365704237220)) (node (lf 120410953392339) (lf 1004400582565707784) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 1098987168514957382) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954848892909928580) (lf 878297596123529256) (lf 7231925411090868355114) (lf 954848892909928580)) (node (lf 1499191) (lf 7895981175048344272936) (lf 1499191) (lf 1499191)) (node (lf 1843413) (lf 122605479460884) (lf 1843413) (lf 1843413)) (node (lf 114852675792886373586534460) (lf 666607518889443336) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270351) (lf 981886984287633466) (lf 846777891995222072) (lf 270351)) (node (lf 8389107741) (lf 8043735273822407524396) (lf 8389107741) (lf 8389107741)) (node (lf 15101206689) (lf 91266445205542) (lf 15101206689) (lf 15101206689)) (node (lf 3326211) (lf 7748524298456525225992) (lf 3326211) (lf 3326211))) (node (node (lf 8486322024707295297670) (lf 1080949679992307728) (lf 9002902928456405270596) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 8043744299713359953998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930661) (lf 1004418177973239864) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244363) (lf 7748515297854340235284) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 90119) (lf 3539287) (lf 8117513229723985657876) (lf 90119)) (node (lf 7046766601) (lf 1008900880973791248) (lf 8117504250012521594950) (lf 7046766601)) (node (lf 61028331806795) (lf 8855446078252865290324) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040714415) (lf 103361073111100) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611119755) (lf 100066497314832) (lf 7674755351953225105444) (lf 11611119755)) (node (lf 7583686673) (lf 6715389547731715719196) (lf 7583686673) (lf 7583686673)) (node (lf 64327135158293) (lf 990866691188293640) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 114362027933776) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416360585) (lf 1080958476085649452) (lf 8117477213021594533930) (lf 12416360585)) (node (lf 8120639543) (lf 8265069178910537269288) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 891817740586237988) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 747672312182259720) (lf 1007711) (lf 1007711))) (node (node (lf 8191210140627507527822) (lf 963886879429279828) (lf 8117504242315940200504) (lf 8191210140627507527822)) (node (lf 581699) (lf 8043618181331607306286) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 93465468461098) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 7231862348601457147924) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3514795) (lf 9002758795676143108132) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 1008906378532012048) (lf 990902975675990090) (lf 90068884532266470469812234)) (node (lf 8781650092566125265038) (lf 9150593986731289870426) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 945863680263340100) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 136347495194640) (lf 1098968476817358884) (lf 13892968591)) (node (lf 133603213598867) (lf 7896026204447548293148) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832804037) (lf 860280997248581652) (lf 14832804037) (lf 14832804037)) (node (lf 16712114361) (lf 1099000918718709842) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627475) (lf 981880387217866798) (lf 7231970451485188653106) (lf 12550627475)) (node (lf 11585104750433446215706) (lf 9150593959243499175976) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14832853149) (lf 105014367191076) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 801715507710803976) (lf 1958111) (lf 1958111))) (node (node (lf 1400995) (lf 1080981569252753494) (lf 7748515319844572790844) (lf 1400995)) (node (lf 56630151012359) (lf 9150566940944269787182) (lf 56630151012359) (lf 56630151012359)) (node (lf 134155788124324) (lf 1004411580500721714) (lf 134155788124324) (lf 134155788124324)) (node (lf 3359023) (lf 6936777493816350752788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 801730900605157412) (lf 11074183301)) (node (lf 4094009387) (lf 981901273039798288) (lf 1098993765584797778) (lf 4094009387)) (node (lf 16175079633) (lf 666607518017028104) (lf 16175079633) (lf 16175079633)) (node (lf 68727597867109) (lf 936857586962661446) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 954852741669879836) (lf 9002857875967457067046) (lf 14161436819)) (node (lf 4094107685) (lf 8855419025868775440412) (lf 4094107685) (lf 4094107685)) (node (lf 16577650899) (lf 909808494965243924) (lf 16577650899) (lf 16577650899)) (node (lf 16846119099) (lf 6051198663690790535176) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861595) (lf 981891933365026870) (lf 9002920932959310135346) (lf 12684861595)) (node (lf 4094124061) (lf 8043600165833586163756) (lf 4094124061) (lf 4094124061)) (node (lf 778319) (lf 1004410480183771174) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 8117414143935113560072) (lf 17249050865) (lf 17249050865))) (node (node (lf 100617059377319) (lf 1117024662070427760) (lf 9002956967253887303740) (lf 100617059377319)) (node (lf 7047094341) (lf 9298239977124063477814) (lf 7047094341) (lf 7047094341)) (node (lf 108807751488355205487820840) (lf 1004406083345154104) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3547567) (lf 7231970434992514236436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 8117414159328276348964) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 1135030259721961488) (lf 96218744414351) (lf 96218744414351)) (node (lf 133604958691475) (lf 860290892048072712) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863572) (lf 945866978798223434) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1237127) (lf 954870334661230632) (lf 828755796904312874) (lf 1237127)) (node (lf 11437512781245968695318) (lf 9150359772062875484200) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1794139) (lf 1098983322371915796) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 6567779555349635563528) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778267) (lf 1116999922454822970) (lf 7453367412465659838520) (lf 778267)) (node (lf 139100906021021) (lf 9298113870836938735660) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 122606687453222) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 9002902895471056437256) (lf 3457297) (lf 3457297))) (node (node (lf 22542605918217) (lf 783718697226534928) (lf 9002920942854914785348) (lf 22542605918217)) (node (lf 14698504331) (lf 9298122896727891165262) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314407980) (lf 101162049855544) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440975) (lf 9002893894868871446548) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 990873288862040084) (lf 1138821)) (node (lf 101716168335497) (lf 819750793317302288) (lf 8117513257211776352326) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 9298239993616737894484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194665) (lf 122608163848252) (lf 7584194665) (lf 7584194665))) (node (node (lf 1286277) (lf 113260637044752) (lf 9002920925262728740900) (lf 1286277)) (node (lf 925741) (lf 8855211860285916020764) (lf 925741) (lf 925741)) (node (lf 64327135043605) (lf 122604674154504) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 114356457824336) (lf 2039929) (lf 2039929))) (node (node (lf 1319049) (lf 1135001675037114412) (lf 936842188229836842) (lf 1319049)) (node (lf 8120639529) (lf 8265096200508301541416) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 1004413778584485924) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 7231889363602151653384) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 1008922875703066708) (lf 8117513249515194957880) (lf 6509830173)) (node (lf 1630403) (lf 7822347324439237607470) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 122606955888682) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 8117306064141126238228) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 7305676355290286866468) (lf 2483101701)) (node (lf 102815948431499) (lf 963872580610506768) (lf 1098989367538319434) (lf 102815948431499)) (node (lf 7583965263) (lf 9298276025712291807322) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 107764958167108) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 138549404860432) (lf 6936804525309719674918) (lf 1204243)) (node (lf 1089973376418857106) (lf 9297996768450533867548) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14295802005) (lf 1004400583371014164) (lf 14295802005) (lf 14295802005)) (node (lf 8389615731) (lf 122610311331932) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 1080971124630487086) (lf 846774593728774194) (lf 14698373275)) (node (lf 103916399583387) (lf 9298275998224501112872) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 1099000915631702052) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 7305739390291907379208) (lf 2105473) (lf 2105473))) (node (node (lf 88255274378863047984037892) (lf 1135024766928781398) (lf 9002893916859104002108) (lf 88255274378863047984037892)) (node (lf 127007486173319) (lf 9298167915131978907694) (lf 127007486173319) (lf 127007486173319)) (node (lf 7986798663) (lf 1004418177570586674) (lf 7986798663) (lf 7986798663)) (node (lf 3408183) (lf 801722104512135188) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 7231952429390097743908) (lf 2617319431)) (node (lf 4094009381) (lf 1135023662652096528) (lf 1098999263142969436) (lf 4094009381)) (node (lf 63228026200147) (lf 1004392885984198664) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121131093) (lf 1004418178912763974) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946329093) (lf 981874339434151964) (lf 882796793678037030) (lf 1946329093)) (node (lf 7852204069) (lf 9150593952646429409308) (lf 7852204069) (lf 7852204069)) (node (lf 9076798001593970114710) (lf 945860935041040404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492573) (lf 6789068426640514777096) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12684894365) (lf 1135007172595253302) (lf 97863783481394) (lf 12684894365)) (node (lf 68723570860061) (lf 8855274919476792344620) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 1004413778718703654) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 7305793433487435923464) (lf 17248952545) (lf 17248952545))) (node (node (lf 127005875314855) (lf 756690501989793808) (lf 103361341620284) (lf 127005875314855)) (node (lf 1477237857751449608) (lf 9298239979323086733370) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7449960523) (lf 891813887665029176) (lf 7449960523) (lf 7449960523)) (node (lf 3260741) (lf 7748479269057321205780) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92368171745412) (lf 116561319460899) (lf 7305793448880598712356) (lf 92368171745412)) (node (lf 855780147877691534) (lf 6346436651858344083484) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361344659) (lf 882780300131205128) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 111057654505546) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 1080956280485314600) (lf 7674692304856976687146) (lf 14429642899)) (node (lf 101717107859607) (lf 8264925063722461151272) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1004393987374891044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 7305649318299359805448) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319055) (lf 954876383787122766) (lf 882806689014251576) (lf 1319055)) (node (lf 138551150198940) (lf 8265123224305089069100) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 1004403883382341674) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 936823496532164616) (lf 3277077) (lf 3277077))) (node (node (lf 7046766631) (lf 963862685005709328) (lf 936856481880997956) (lf 7046766631)) (node (lf 14832771275) (lf 9150593980134220103758) (lf 14832771275) (lf 14832771275)) (node (lf 7584211023) (lf 122607895412792) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 891794097059708948) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138823) (lf 3277149) (lf 1098959680724336660) (lf 1138823)) (node (lf 92919873962120) (lf 963865983540641808) (lf 990900776921169990) (lf 92919873962120)) (node (lf 114912858267791) (lf 9150566962934502342742) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663541456) (lf 891820484734795844) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1171471) (lf 117658683621392) (lf 936838889694953508) (lf 1171471)) (node (lf 7583637521) (lf 7600842270470639566876) (lf 7583637521) (lf 7583637521)) (node (lf 14295916741) (lf 1098983321566609416) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259515448) (lf 1099000918584492112) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 837765199141748782) (lf 6936804531906789441586) (lf 1269787)) (node (lf 16711622839) (lf 8265105207707556298792) (lf 16711622839) (lf 16711622839)) (node (lf 12839492374438441861204) (lf 945860936114782244) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105535) (lf 765686710691774472) (lf 2105535) (lf 2105535))) (node (node (lf 1319069) (lf 1080980471888609364) (lf 990893080339775544) (lf 1319069)) (node (lf 11953940565910645915652) (lf 8265096203806836424750) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 1004403883919212594) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 6789149498030877360148) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 765702103854563364) (lf 4630814725)) (node (lf 129204361715851) (lf 954876376337989648) (lf 990906274479308880) (lf 129204361715851)) (node (lf 62127843434513) (lf 9298276037806919712880) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 107759388057668) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 8117396146029278461990) (lf 10134659219)) (node (lf 3825623061) (lf 8265096193911231774748) (lf 3825623061) (lf 3825623061)) (node (lf 134704470204565) (lf 860290892853379092) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599027) (lf 7248609375) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478020867438799962132) (lf 1135014320159031342) (lf 8117450195821876772914) (lf 10478020867438799962132)) (node (lf 7010609527555859234970) (lf 7822203208151649861676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832803997) (lf 1004400584578973734) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 8117396129536604045320) (lf 1056893) (lf 1056893))) (node (node (lf 125905692565637) (lf 1117012567442522202) (lf 891816087560699964) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 8043735279319965663286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 97863514972210) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 7305739396888977145876) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 828752498369429540) (lf 10134560903)) (node (lf 103915460059301) (lf 1117010363385823248) (lf 103915460059301) (lf 103915460059301)) (node (lf 102157552558725185994768402) (lf 765686709819359240) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641320661) (lf 108858631249990) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14295408787) (lf 1116999920441557020) (lf 990883184466690086) (lf 14295408787)) (node (lf 7852236821) (lf 6420241649148895789096) (lf 7852236821) (lf 7852236821)) (node (lf 16711950551) (lf 990873288258060308) (lf 16711950551) (lf 16711950551)) (node (lf 68726792364093) (lf 7674512142180183867400) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14832607389) (lf 954865386523361338) (lf 7305757431078695960632) (lf 14832607389)) (node (lf 4094009373) (lf 8265069181109560524844) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450695200) (lf 1004418176765280294) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3252619) (lf 882780300735184904) (lf 3252619) (lf 3252619))) (node (node (lf 6715398561535624495238) (lf 927827290380009488) (lf 7748524331441874059332) (lf 6715398561535624495238)) (node (lf 12175328519692063694914) (lf 8265096221399022469198) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 936853738202202168) (lf 16846250187) (lf 16846250187)) (node (lf 3227975) (lf 9002857866071852417044) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1171595) (lf 89620666875920) (lf 882795693897973796) (lf 1171595)) (node (lf 8781505959233624260750) (lf 7600815248872875294748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206032956583854226) (lf 1004411577682149384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 1098989367538212938) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416376981) (lf 878297596391964716) (lf 9002857878166480322602) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 6863008542915004121128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 860288694903832612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054572732) (lf 738665112659066888) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269903) (lf 981897981551394894) (lf 7748524324844804292664) (lf 1269903)) (node (lf 1564855) (lf 9298167914032467279916) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 1004410480452206634) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 990866691792273416) (lf 3391773) (lf 3391773))) (node (node (lf 3825541157) (lf 1134999473395925008) (lf 9002956971651933814852) (lf 3825541157)) (node (lf 1810635) (lf 8043744303011894837332) (lf 1810635) (lf 1810635)) (node (lf 16175194347) (lf 882808887433527356) (lf 16175194347) (lf 16175194347)) (node (lf 3342675) (lf 7748542319452104507412) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 936830093333495828) (lf 155653)) (node (lf 57727112224777) (lf 954857684640038928) (lf 1098986069003436100) (lf 57727112224777)) (node (lf 120960239354052) (lf 8855419056655101018196) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040943791) (lf 1004418178241675324) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 107213926793232) (lf 891802893152731172) (lf 11476885643)) (node (lf 7583686697) (lf 9150341751067296202780) (lf 7583686697) (lf 7583686697)) (node (lf 51132995624981) (lf 1004417075240370184) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 990906280049344592) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805747849) (lf 1008913530458210348) (lf 882798992701292586) (lf 10805747849)) (node (lf 1515577) (lf 9150422822457658785832) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 882810541331480612) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 6936723444023752441864) (lf 1056863) (lf 1056863))) (node (node (lf 1826967) (lf 1117005970372755534) (lf 909828287046959160) (lf 1826967)) (node (lf 1441222253529727008) (lf 8264961095818015064110) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1925315) (lf 990885382885965866) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 6567779561946705330196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3440993) (lf 8117315080136474017828) (lf 1335435)) (node (lf 25841543503883) (lf 1135002771930857488) (lf 8117504252211544850506) (lf 25841543503883)) (node (lf 8781650092566125297862) (lf 9150666042126304673878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17181843664) (lf 936856481008582724) (lf 17181843664) (lf 17181843664))) (node (node (lf 13892706443) (lf 123158389325840) (lf 990882085223497764) (lf 13892706443)) (node (lf 102816619585683) (lf 9297942725255005323292) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319301) (lf 1004392886789505044) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 122609640243282) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361547) (lf 954870335063883822) (lf 828760194950823986) (lf 10537361547)) (node (lf 11584825526706189451290) (lf 9150566937645734903848) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832853205) (lf 105014367158308) (lf 14832853205) (lf 14832853205)) (node (lf 2023663) (lf 7674647250169005228040) (lf 2023663) (lf 2023663))) (node (node (lf 352291) (lf 981902379597906006) (lf 7305793462074738245692) (lf 352291)) (node (lf 1026937276495052932) (lf 8855401021365870575662) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 882803389875388466) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 6936741465019331723284) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1220741) (lf 3285391) (lf 7305712384087305895972) (lf 1220741)) (node (lf 8633913991695749628042) (lf 1117005965339246608) (lf 990907373722501202) (lf 8633913991695749628042)) (node (lf 15101206735) (lf 115461539487826) (lf 15101206735) (lf 15101206735)) (node (lf 68727597867123) (lf 909835989198389318) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 878304192388087836) (lf 7674692302657953431590) (lf 14161207443)) (node (lf 3422855189) (lf 8265105201110486532124) (lf 3422855189) (lf 3422855189)) (node (lf 12618104422856248672278) (lf 1004410478975811604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 134153237332076) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164998020239958036) (lf 954870335600754742) (lf 891810589734125618) (lf 10478164998020239958036)) (node (lf 1548349) (lf 9150368781461153497132) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 1004406082137194534) (lf 794719) (lf 794719)) (node (lf 1056881) (lf 7305757404690416893960) (lf 1056881) (lf 1056881))) (node (node (lf 1368103) (lf 1117015865977405536) (lf 936852083834486844) (lf 1368103)) (node (lf 7047094343) (lf 8855401025763917086774) (lf 7047094343) (lf 7047094343)) (node (lf 66528037642281) (lf 1098983324385181746) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 828743702276407316) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 7453331372673524531236) (lf 11208417415)) (node (lf 1433647) (lf 1135026961187029008) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 860288693024784392) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461525) (lf 1099000917913403462) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 878301994170105896) (lf 6936804527508742930474) (lf 1237015)) (node (lf 31339772796967) (lf 8043555127638289121320) (lf 31339772796967) (lf 31339772796967)) (node (lf 2040021) (lf 105013293449236) (lf 2040021) (lf 2040021)) (node (lf 139105067245789) (lf 9002677715489687502856) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778273) (lf 1008913531397734458) (lf 846777892263657528) (lf 778273)) (node (lf 68723570745373) (lf 8265096202707324796972) (lf 68723570745373) (lf 68723570745373)) (node (lf 9445746397716005126304) (lf 122606687420454) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3350935) (lf 8117459179931387346952) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 1116978477548142608) (lf 8117477227315245695044) (lf 1384489)) (node (lf 14698537163) (lf 8265105228598277226574) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314408036) (lf 990893079467360312) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260747) (lf 8117450179329202356244) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 945837292588253204) (lf 155659)) (node (lf 57728185999369) (lf 1080958476085461008) (lf 936857581124190278) (lf 57728185999369)) (node (lf 61028197556295) (lf 9150593983432754987092) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 122608163815484) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286283) (lf 107214597963792) (lf 8117477209723059650596) (lf 1286283)) (node (lf 368681) (lf 6862963500321660567580) (lf 368681) (lf 368681)) (node (lf 64327672045637) (lf 1004423672310235144) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 114356189388880) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220745) (lf 1080971124496269356) (lf 909820590197129258) (lf 1220745)) (node (lf 66524279136297) (lf 8855364989270316662824) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 891802892548751396) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 9002758780282980319240) (lf 974959) (lf 974959))) (node (node (lf 1318945) (lf 963886881576763476) (lf 936849884542795832) (lf 1318945)) (node (lf 614467) (lf 8264979110216524578862) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 122606955855914) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 7305649324896429572116) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 6789167521225479897124) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 1080963973643681808) (lf 9003002010946742485066) (lf 102816082665643)) (node (lf 8781650092016033906830) (lf 9298167939321234718810) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 1004418178778546244) (lf 7718199347) (lf 7718199347))) (node (node (lf 927837190347636870) (lf 136350381572112) (lf 1098968476817391652) (lf 927837190347636870)) (node (lf 837769598262853778) (lf 8855256896282189807644) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443482325) (lf 1004396185324437524) (lf 16443482325) (lf 16443482325)) (node (lf 17249018041) (lf 120953259155548) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698111123) (lf 1008901984982138926) (lf 7674692309255023198258) (lf 14698111123)) (node (lf 103916399648939) (lf 9298167911833444024360) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 90167202013220) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 9002812823478508863496) (lf 1958079) (lf 1958079))) (node (node (lf 1466531) (lf 1080981571400237142) (lf 8117450201319434911804) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 9298140893534214635566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 909832140035276850) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 7231925398996240449556) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 801730900873592868) (lf 13221666949)) (node (lf 7315234859) (lf 1008922871206674448) (lf 1098993765584830546) (lf 7315234859)) (node (lf 131956429430990) (lf 1004384089891045384) (lf 131956429430990) (lf 131956429430990)) (node (lf 68727597867093) (lf 936857580520210502) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 954870333855924252) (lf 7674728331454972461094) (lf 7748434236364146507923)) (node (lf 4094107669) (lf 9150566931048665137180) (lf 4094107669) (lf 4094107669)) (node (lf 14430134423) (lf 1004413777510744084) (lf 14430134423) (lf 14430134423)) (node (lf 9298289549712696230074) (lf 6124985639985762959368) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14832345243) (lf 1008913531129298998) (lf 936846586007912498) (lf 14832345243)) (node (lf 8389107771) (lf 8855256905078282829868) (lf 8389107771) (lf 8389107771)) (node (lf 1843423) (lf 1004411579695415334) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 846751503716155400) (lf 17249050849) (lf 17249050849))) (node (node (lf 96218610196615) (lf 1135039058432458864) (lf 990895279094595644) (lf 96218610196615)) (node (lf 5436383241) (lf 8855392020763685584954) (lf 5436383241) (lf 5436383241)) (node (lf 1925227) (lf 882810542673657912) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 7305757411287486660628) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3441023) (lf 846766896878944292) (lf 1122313)) (node (lf 131403384971431) (lf 1117024657037197328) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 846751503112175624) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004498644) (lf 1004418179181199434) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1499287) (lf 963877533915988008) (lf 828755797172748330) (lf 1499287)) (node (lf 11437512781245968597014) (lf 9297933724652820332584) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 51133398278219) (lf 1098959680724262932) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 6789140484234552836104) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 188431) (lf 1135009371618508858) (lf 7674728341350577111096) (lf 188431)) (node (lf 139100905906333) (lf 8043744281021662281772) (lf 139100905906333) (lf 139100905906333)) (node (lf 942187) (lf 1098983323579875366) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 8117477194329896861704) (lf 3490065) (lf 3490065))) (node (node (lf 57727112241189) (lf 837761893560287248) (lf 7748569367438147846212) (lf 57727112241189)) (node (lf 129207314800843) (lf 8265123242996786741326) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788191944845590572) (lf 122607895380024) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3457359) (lf 7674737328758622568468) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 990873289130475540) (lf 1204357)) (node (lf 101716168319113) (lf 837765192095219728) (lf 945864780378947654) (lf 101716168319113)) (node (lf 100949364644900102929432590) (lf 9298276022413756923988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657969261) (lf 1098983325056270396) (lf 8657969261) (lf 8657969261))) (node (node (lf 1417349) (lf 113262784528400) (lf 7748569349845961801764) (lf 1417349)) (node (lf 7583670289) (lf 9150359765465805717532) (lf 7583670289) (lf 7583670289)) (node (lf 12544200348022960848916) (lf 105012488142856) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528306077753) (lf 122609506025552) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1515681) (lf 1135014320024813612) (lf 945849387484594218) (lf 1515681)) (node (lf 8120639529) (lf 8855392010868080934952) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 936853736860024868) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 7305676339897124077576) (lf 2105591) (lf 2105591))) (node (node (lf 270353) (lf 1008922877850550356) (lf 945857083797553208) (lf 270353)) (node (lf 1663171) (lf 8265069182209072152622) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1098983323848310826) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 738671709728833556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 7674611236765148987428) (lf 4630585349)) (node (lf 129205167038635) (lf 1008908577555300368) (lf 8117513262709334491216) (lf 129205167038635)) (node (lf 5436465169) (lf 9150666047623862812768) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 107759119622212) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 138551552344080) (lf 7231952430489609371686) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 7822347314543632957468) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443416725) (lf 860288693830090772) (lf 16443416725) (lf 16443416725)) (node (lf 8389615707) (lf 1098999263142862940) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 1116988376039227438) (lf 9002857882564526833714) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 6715398563727063498796) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304989) (lf 860280998456541222) (lf 15101304989) (lf 15101304989)) (node (lf 8658067577) (lf 7453313342881852227592) (lf 8658067577) (lf 8658067577))) (node (node (lf 95119098552453) (lf 1008926176385433690) (lf 7674737350748855124028) (lf 95119098552453)) (node (lf 1035945575865442498) (lf 9150666020136072118318) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6912794663) (lf 990896933328093234) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 801722104780570644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 7305739405685070168100) (lf 4764803079)) (node (lf 7315234853) (lf 981902372551442448) (lf 134148204101736) (lf 7315234853)) (node (lf 63228026216531) (lf 860278797419986952) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389566549) (lf 990900776048754758) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704491029) (lf 981891931620196380) (lf 936839988938145830) (lf 5704491029)) (node (lf 7852204053) (lf 9298167905236374257692) (lf 7852204053) (lf 7852204053)) (node (lf 15101255893) (lf 945837291984273428) (lf 15101255893) (lf 15101255893)) (node (lf 68727329366109) (lf 6936642379230459625480) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12684861589) (lf 1135014320695902262) (lf 1098976173398753330) (lf 12684861589)) (node (lf 499757) (lf 9150422824656682041388) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 936853736994242598) (lf 1843297) (lf 1843297)) (node (lf 1157563659344281824) (lf 7674728314962298044424) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 127004935774343) (lf 774704900767711248) (lf 1098981670956892220) (lf 127004935774343)) (node (lf 1663051) (lf 9298276008120105762874) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1004411580903374904) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 8117414150532183326740) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1138699) (lf 117658683621443) (lf 7674728330355460833316) (lf 1138699)) (node (lf 1071961176664260774) (lf 6420223628153316507676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056162730178) (lf 1004410478170505224) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147507) (lf 122609103339594) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159239) (lf 1116999921246863400) (lf 8117414162626811232298) (lf 12282159239)) (node (lf 135802102669479) (lf 8855220874082240544808) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 860280998322323492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975676) (lf 7453223270889304653832) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564833) (lf 963883580894396494) (lf 882806689282687032) (lf 1564833)) (node (lf 1135011022429847708) (lf 8855419034664868462636) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990885) (lf 1004406082405629994) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 9002947931467330224136) (lf 3293461) (lf 3293461))) (node (node (lf 31338833174537) (lf 1008898681950502928) (lf 9002947964452679057476) (lf 31338833174537)) (node (lf 1712331) (lf 9298167932724164952142) (lf 1712331) (lf 1712331)) (node (lf 7584210991) (lf 1098983324787834936) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 891794097328144404) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3293533) (lf 1098959680724369428) (lf 1204359)) (node (lf 828755251310133384) (lf 981880382318559248) (lf 9003002008747719229510) (lf 828755251310133384)) (node (lf 131405666967695) (lf 9298140915524447191126) (lf 131405666967695) (lf 131405666967695)) (node (lf 17181843694) (lf 1004411581708681284) (lf 17181843694) (lf 17181843694))) (node (node (lf 3154255887) (lf 117660831105040) (lf 9002947946860493013028) (lf 3154255887)) (node (lf 925713) (lf 7822203199355556839452) (lf 925713) (lf 925713)) (node (lf 16443416787) (lf 1098953083654496264) (lf 16443416787) (lf 16443416787)) (node (lf 13872496543863466164280) (lf 990907373118521426) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959660571) (lf 878304193596047406) (lf 7231952437086679138354) (lf 3959660571)) (node (lf 16711622825) (lf 8855401018067335692328) (lf 16711622825) (lf 16711622825)) (node (lf 12839366271999406669852) (lf 945846088077295652) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056439) (lf 6789203534629336137736) (lf 2056439) (lf 2056439))) (node (node (lf 15100813469) (lf 1117009268907638868) (lf 9003002001051137835064) (lf 15100813469)) (node (lf 15369674949) (lf 8855392014166615818286) (lf 15369674949) (lf 15369674949)) (node (lf 7315693605) (lf 860290894866645042) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 6936723450620822208532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122437) (lf 3244397) (lf 9002776810074652622884) (lf 1122437)) (node (lf 6862972516324592599178) (lf 963883575726948368) (lf 9003002014245277368400) (lf 6862972516324592599178)) (node (lf 7584096337) (lf 105013293342740) (lf 7584096337) (lf 7584096337)) (node (lf 16846315699) (lf 122608700719172) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 878297595318222876) (lf 828753597881057318) (lf 10403094675)) (node (lf 7852204083) (lf 8855392004271011168284) (lf 7852204083) (lf 7852204083)) (node (lf 9003002017000365523092) (lf 846758100181942292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599019) (lf 14966161512) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164982626875818004) (lf 837769597188259894) (lf 882803390479368242) (lf 10478164982626875818004)) (node (lf 9224227824150620029098) (lf 7895990184446622285868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053717661) (lf 860288695038050342) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034801) (lf 828737105206640648) (lf 8658034801) (lf 8658034801))) (node (node (lf 774711505958748292) (lf 1135026963804553306) (lf 8117477222917199183932) (lf 774711505958748292)) (node (lf 8486466157489704943750) (lf 8265096208204882935862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 122607492726834) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 7453313349478921994260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 828752498637864996) (lf 11208302727)) (node (lf 11611234469) (lf 1135024762163740688) (lf 11611234469) (lf 11611234469)) (node (lf 102158438002440724053245970) (lf 1004396184519131144) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 122608834904134) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312389) (lf 1134996726765027356) (lf 91266713714726) (lf 10537312389)) (node (lf 7852040213) (lf 6715389554328785485864) (lf 7852040213) (lf 7852040213)) (node (lf 1843415) (lf 1004423673115541524) (lf 1843415) (lf 1843415)) (node (lf 114852675792889672658419804) (lf 7748299118475156291592) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615939732) (lf 954870335869190202) (lf 7674692312553558081592) (lf 8117414157133615939732)) (node (lf 8389107757) (lf 8855364991469339918380) (lf 8389107757) (lf 8389107757)) (node (lf 106390194929471084095471648) (lf 990896932522786854) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 882780301003620360) (lf 3285391) (lf 3285391))) (node (node (lf 8486322024707362447522) (lf 954848888546885648) (lf 8117459212916736180292) (lf 8486322024707362447522)) (node (lf 12175256455500754599946) (lf 8855392031758801862734) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 936849883938816056) (lf 16846250155) (lf 16846250155)) (node (lf 3457353) (lf 7305793440084505690132) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1269899) (lf 107212852920336) (lf 882795694166409252) (lf 1269899)) (node (lf 385069) (lf 7822176177757792567324) (lf 385069) (lf 385069)) (node (lf 8929206034056095482002) (lf 909832137216704520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 1099000918181838922) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237141) (lf 878304193461829676) (lf 7305793452179133595690) (lf 1237141)) (node (lf 9076653869361651925158) (lf 8264961092519480180776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 1004403882979688484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 738665112927502344) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1564827) (lf 1008919577168183374) (lf 8117459206319666413624) (lf 1564827)) (node (lf 1564847) (lf 9150666019036560490540) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 891817740988891178) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 9003001974662858768392) (lf 3440925) (lf 3440925))) (node (node (lf 2751766537) (lf 783720896249823248) (lf 990899677141106756) (lf 2751766537)) (node (lf 14832771269) (lf 8265105231896812109908) (lf 14832771269) (lf 14832771269)) (node (lf 16175194343) (lf 1004410481660166204) (lf 16175194343) (lf 16175194343)) (node (lf 3391829) (lf 909808495569223700) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3473751) (lf 936830093601931284) (lf 286725)) (node (lf 3825541129) (lf 963864884028997648) (lf 8117477228414757322822) (lf 3825541129)) (node (lf 1695823) (lf 9150566961834990714964) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1004423675799896124) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 95668450738192) (lf 891802893421166628) (lf 13624369291)) (node (lf 385041) (lf 9297915703657241051164) (lf 385041) (lf 385041)) (node (lf 64327135158341) (lf 945830694914506760) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 990906273606893648) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416458901) (lf 1080958476085461027) (lf 891806191687614506) (lf 12416458901)) (node (lf 466999) (lf 9297996775047603634216) (lf 466999) (lf 466999)) (node (lf 53332555817045) (lf 882795693293994020) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 7231871349203642138632) (lf 1007735) (lf 1007735))) (node (node (lf 1564815) (lf 1135020366734786638) (lf 9002920936257845018680) (lf 1564815)) (node (lf 1597507) (lf 8855256906177794457646) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 1004423674591936554) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 6789140490831622602772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3473761) (lf 747687705076613156) (lf 1597579)) (node (lf 90068884532267570048622626) (lf 954863182198259728) (lf 936859780147445834) (lf 90068884532267570048622626)) (node (lf 8191291231262545068174) (lf 9298239994716249522262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 1004417079266902084) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 131952334995472) (lf 9003001990056021557284) (lf 11745222791)) (node (lf 133603213631667) (lf 7600878299267658596380) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 860278798225293332) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018101) (lf 1098993770618060882) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550643867) (lf 963865988708352046) (lf 828760195219259442) (lf 12550643867)) (node (lf 11585104750433446281258) (lf 9298140890235679752232) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103053766869) (lf 90166933577764) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 8117369107938839773192) (lf 2023647) (lf 2023647))) (node (node (lf 1351843) (lf 1008923975214694486) (lf 7453367414664683094076) (lf 1351843)) (node (lf 1630279) (lf 8265123225404600696878) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1004410480989077554) (lf 16443547813) (lf 16443547813)) (node (lf 3309867) (lf 7231889370199221420052) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1351813) (lf 3482023) (lf 7674647265562168016932) (lf 1351813)) (node (lf 1417261) (lf 1135020364117164048) (lf 9003002015344788996178) (lf 1417261)) (node (lf 16174948559) (lf 120959097626716) (lf 16174948559) (lf 16174948559)) (node (lf 8121131123) (lf 909835982755938374) (lf 8121131123) (lf 8121131123))) (node (node (lf 12013756563) (lf 927831143905607708) (lf 8117414160427787976742) (lf 12013756563)) (node (lf 7852154917) (lf 9298122869240100470812) (lf 7852154917) (lf 7852154917)) (node (lf 12618104422856248573974) (lf 891794096455729172) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 134148204101727) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361557) (lf 963877534855512118) (lf 9002902918560800620594) (lf 10537361557)) (node (lf 499771) (lf 9297942734051098345516) (lf 499771) (lf 499771)) (node (lf 778331) (lf 882810541465698342) (lf 778331) (lf 778331)) (node (lf 1056865) (lf 7453331357280361742344) (lf 1056865) (lf 1056865))) (node (node (lf 88859811084653856798556166) (lf 1135030262339436640) (lf 9002947960054632546364) (lf 88859811084653856798556166)) (node (lf 5436399625) (lf 8265123229802647207990) (lf 5436399625) (lf 5436399625)) (node (lf 7584161833) (lf 1099000916571226162) (lf 7584161833) (lf 7584161833)) (node (lf 3506497) (lf 828743702544842772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 7674692301558441803812) (lf 13355901063)) (node (lf 3154468903) (lf 1080987063388209168) (lf 3154468903) (lf 3154468903)) (node (lf 133605361361107) (lf 828737104602660872) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513108) (lf 936859785985917002) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838921751) (lf 878304193193394216) (lf 7453313361573549899818) (lf 5838921751)) (node (lf 11437233557518980268054) (lf 8264916056523206393896) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 2040033) (lf 81371108990996) (lf 2040033) (lf 2040033)) (node (lf 139105067245757) (lf 6125057697579801018376) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221207) (lf 1080966176089964602) (lf 9002857885863061717048) (lf 221207)) (node (lf 103916399599773) (lf 8855392013067104190508) (lf 103916399599773) (lf 103916399599773)) (node (lf 876645) (lf 105014501408806) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 891787499989942280) (lf 3375377) (lf 3375377))) (node (node (lf 2751782949) (lf 1134992876326060048) (lf 909834883848290372) (lf 2751782949)) (node (lf 15772278987) (lf 8855401038958056620110) (lf 15772278987) (lf 15772278987)) (node (lf 110016824881924623630630956) (lf 1004423675531460664) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293515) (lf 882786897804951572) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 945837292856688660) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 1116987273641295888) (lf 936857581392625734) (lf 101716168335525)) (node (lf 61028197556239) (lf 9298167936022699835476) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 105015977803836) (lf 1974385) (lf 1974385))) (node (node (lf 1417355) (lf 102265520603152) (lf 909817291662245924) (lf 1417355)) (node (lf 3020234769) (lf 8043555121041219354652) (lf 3020234769) (lf 3020234769)) (node (lf 51132995510293) (lf 105012488110088) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 122609505992784) (lf 16577650871) (lf 16577650871))) (node (node (lf 1515669) (lf 1116987276527599660) (lf 9002920928561263624234) (lf 1515669)) (node (lf 466985) (lf 9150512894450206359592) (lf 466985) (lf 466985)) (node (lf 51133398294557) (lf 1004411579561197604) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 6789167505832317108232) (lf 974943) (lf 974943))) (node (node (lf 2214830097) (lf 981901277938794580) (lf 936849884811231288) (lf 2214830097)) (node (lf 680003) (lf 8855274920576303972398) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 105014769844266) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 7674584206371291693076) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3162467) (lf 6936741473815424745508) (lf 1089541)) (node (lf 96218878664843) (lf 1116992771199516688) (lf 111057923014730) (lf 96218878664843)) (node (lf 1712209) (lf 9150666044325327929434) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 990899676537126980) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957257) (lf 136347495456784) (lf 765703203097755686) (lf 5435957257)) (node (lf 1089973376620322978) (lf 8855274910680699322396) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832803989) (lf 860285395295158292) (lf 14832803989) (lf 14832803989)) (node (lf 1153058410315284664) (lf 122610311299164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627467) (lf 1008913530592428078) (lf 8117414167024857743410) (lf 12550627467)) (node (lf 103916399648923) (lf 9150666016837537234984) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305045) (lf 1098983323445657636) (lf 15101305045) (lf 15101305045)) (node (lf 1827007) (lf 6936804508817045258248) (lf 1827007) (lf 1827007))) (node (node (lf 1351717) (lf 1117010368419266646) (lf 882808888037507132) (lf 1351717)) (node (lf 127008023109831) (lf 8855446057362144362542) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 1004413779524010034) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 7305712375291212873748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 9002812838871671652388) (lf 13221798021)) (node (lf 59926403964965) (lf 1080980466318344208) (lf 120953527664732) (lf 59926403964965)) (node (lf 1728595) (lf 860277697908342792) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1004417079401119814) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 963859940924637212) (lf 8117450189224807006246) (lf 1220629)) (node (lf 7852236857) (lf 9298140883638609985564) (lf 7852236857) (lf 7852236857)) (node (lf 16577650887) (lf 936830092729516052) (lf 16577650887) (lf 16577650887)) (node (lf 2072701) (lf 6272559592575707807752) (lf 2072701) (lf 2072701))) (node (node (lf 10805813397) (lf 1080971125167358006) (lf 9002947954557074407474) (lf 10805813397)) (node (lf 4094124061) (lf 9150404810258172526636) (lf 4094124061) (lf 4094124061)) (node (lf 1827035) (lf 909832139229970470) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 846751503984590856) (lf 17249018097) (lf 17249018097))) (node (node (lf 127005338443943) (lf 1135039060579942512) (lf 990895279363031100) (lf 127005338443943)) (node (lf 7046995977) (lf 8265105217603160948794) (lf 7046995977) (lf 7046995977)) (node (lf 7315742795) (lf 882806688410271800) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 7453331363877431509012) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11342520455) (lf 3506559) (lf 846766897147379748) (lf 11342520455)) (node (lf 131403384971407) (lf 1135039055815114768) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 1004406080123928584) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980628) (lf 990902975072010314) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1761431) (lf 981891932425502760) (lf 9002839863767970807850) (lf 1761431)) (node (lf 101717107957927) (lf 7822203205952626606120) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 1099000914557960212) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224522429) (lf 6936714436824497684488) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10551960966120767406094) (lf 1135014320964337722) (lf 7748515317645549535288) (lf 10551960966120767406094)) (node (lf 103916332482716) (lf 8265105209906579554348) (lf 103916332482716) (lf 103916332482716)) (node (lf 106994141370981130044981282) (lf 1099000915765919782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 8117504215927661133832) (lf 3178773) (lf 3178773))) (node (node (lf 3825541159) (lf 927833887449874448) (lf 8117504248913009967172) (lf 3825541159)) (node (lf 8634058124478159274122) (lf 9298140911126400680014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358828) (lf 105015709368376) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3490127) (lf 7748524305053594992660) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 9003001981259928535060) (lf 1335429)) (node (lf 828755251310133384) (lf 927837185984806928) (lf 9002956972751445442630) (lf 828755251310133384)) (node (lf 114912858300615) (lf 8265123247394833252438) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194641) (lf 1099000917242314812) (lf 7584194641) (lf 7584194641))) (node (node (lf 1417373) (lf 116559171977232) (lf 8117504231320823922724) (lf 1417373)) (node (lf 335889) (lf 9297933718055750565916) (lf 335889) (lf 335889)) (node (lf 12544308438262509879316) (lf 74774039224328) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515496) (lf 1098992671106433104) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1515657) (lf 819750800632234030) (lf 93465736970282) (lf 1515657)) (node (lf 12416639145) (lf 9150539916047970631720) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057693) (lf 936838888822538276) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 7674611221371986198536) (lf 2105583) (lf 2105583))) (node (node (lf 6509830161) (lf 1080980466318344227) (lf 9002956965054864048184) (lf 6509830161)) (node (lf 1728707) (lf 9150512897748741242926) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1099000916034355242) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 738671709997269012) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 8117333094534983532580) (lf 2483200005)) (node (lf 102816082649227) (lf 1080966172666970128) (lf 9002956978249003581520) (lf 102816082649227)) (node (lf 62128917192783) (lf 9298240000213807661152) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 122608700686404) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 878294296783290396) (lf 7305739406784581795878) (lf 5570207763)) (node (lf 4094107699) (lf 7896161312436369653788) (lf 4094107699) (lf 4094107699)) (node (lf 121510330671253) (lf 828743701672427540) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 1099000919389798492) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 7305793456577180106802) (lf 1286173)) (node (lf 102816351084699) (lf 6862972516317008347180) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 860285396503117862) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 7674674271766769500168) (lf 8658067569) (lf 8658067569))) (node (node (lf 125905692598437) (lf 1080983768276009050) (lf 8117459208518689669180) (lf 125905692598437)) (node (lf 963883583311200390) (lf 9298239972726016966702) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 1004423675128807474) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 6936804515414115024916) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 7674674287159932289060) (lf 4765048839)) (node (lf 7315365933) (lf 1008923970718318608) (lf 7315365933) (lf 7315365933)) (node (lf 50033618214931) (lf 747672311309844488) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389332) (lf 1004423676470984774) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981046450943836164) (lf 1008913529384468508) (lf 936839989206581286) (lf 10182981046450943836164)) (node (lf 4093943829) (lf 9298239962830412316700) (lf 4093943829) (lf 4093943829)) (node (lf 16711868629) (lf 1004418175557320724) (lf 16711868629) (lf 16711868629)) (node (lf 68727329366077) (lf 7231790284410349322248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14832345237) (lf 927843788759089210) (lf 1098976173398786098) (lf 14832345237)) (node (lf 499741) (lf 9297996777246626889772) (lf 499741) (lf 499741)) (node (lf 12987084341976450695248) (lf 936839988334166054) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162371) (lf 7748515291257270468616) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 783712100156669968) (lf 1098981670956924988) (lf 100617059360903)) (node (lf 58829979639883) (lf 7896161339924160348238) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 909828286174543928) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 846758100785922068) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2885902347) (lf 119857706909763) (lf 7748515306650433257508) (lf 2885902347)) (node (lf 1071961176664260750) (lf 6715371533333206204444) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8043744303020015894674) (lf 891817738707189768) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 111057922941002) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429642887) (lf 1135014319756378152) (lf 846770195413827626) (lf 14429642887)) (node (lf 100617327796375) (lf 9150368779262130241576) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 860285396368900132) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345000124) (lf 7674584199774221926408) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826977) (lf 963883583041880142) (lf 9002893914660080746552) (lf 1826977)) (node (lf 138551150084252) (lf 9298140892434703007788) (lf 138551150084252) (lf 138551150084252)) (node (lf 1876163) (lf 882810541734133802) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 8117513223126915891208) (lf 3326229) (lf 3326229))) (node (node (lf 57728185999399) (lf 1080956277062172688) (lf 8117513256112264724548) (lf 57728185999399)) (node (lf 14832722117) (lf 9150666037728258162766) (lf 14832722117) (lf 14832722117)) (node (lf 7449927759) (lf 1099000916973879352) (lf 7449927759) (lf 7449927759)) (node (lf 3277139) (lf 9002902902068126203924) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 6789149506826970382372) (lf 1335431)) (node (lf 101166412513416) (lf 1008901980485435408) (lf 108858899759174) (lf 101166412513416)) (node (lf 131405532717255) (lf 8855446079352376918102) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175186128) (lf 909834889686761540) (lf 16175186128) (lf 16175186128))) (node (node (lf 5301739535) (lf 119857706909712) (lf 8117513238520078680100) (lf 5301739535)) (node (lf 11216124825265393434640) (lf 8264925057125391384604) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 14295916693) (lf 1099000913752653832) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259417144) (lf 115455701016658) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107144219) (lf 927837191689322542) (lf 7305739413381651562546) (lf 6107144219)) (node (lf 136351858475176) (lf 9150548923247225389096) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101305051) (lf 1004418176631062564) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 6936777487219280986120) (lf 2056431) (lf 2056431))) (node (node (lf 1843361) (lf 1135023662652096547) (lf 101162318364728) (lf 1843361)) (node (lf 14295801989) (lf 9150539919346505515054) (lf 14295801989) (lf 14295801989)) (node (lf 7852564549) (lf 846774592856358962) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 747678908983590932) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3260781) (lf 6789203550022498926628) (lf 10000343173)) (node (lf 8633913991695816810658) (lf 981897974504865808) (lf 114356457898064) (lf 8633913991695816810658)) (node (lf 6510223377) (lf 105015306608690) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 1098986074036666436) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 828753598149492774) (lf 12013707411)) (node (lf 4094058533) (lf 9150539909450900865052) (lf 4094058533) (lf 4094058533)) (node (lf 1761367) (lf 1004406080929234964) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 134153237332072) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 927841589735833654) (lf 882803390747803698) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 8043564137036567134252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353181) (lf 1004403883113906214) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 828737105475076104) (lf 8658034785) (lf 8658034785))) (node (node (lf 8412490009117514285188) (lf 1135026965952036954) (lf 909830485801779260) (lf 8412490009117514285188)) (node (lf 5436399685) (lf 8855392018564662329398) (lf 5436399685) (lf 5436399685)) (node (lf 15503777959) (lf 105015306715186) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 7674674278363839266836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 9002839860469435924516) (lf 13355786375)) (node (lf 12684992683) (lf 1008926169741606928) (lf 12684992683) (lf 12684992683)) (node (lf 102158438020455122562727954) (lf 860285394489851912) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 108864469827654) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295474325) (lf 1135014318951071772) (lf 1098969576328986662) (lf 14295474325)) (node (lf 11363716799950966112292) (lf 6862963506918730334248) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 2040023) (lf 105013293416468) (lf 2040023) (lf 2040023)) (node (lf 114852675792889672658288700) (lf 8117233999950018412552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 963872585778118714) (lf 7748479288848530505784) (lf 270363)) (node (lf 8389107741) (lf 9298086849239174463532) (lf 8389107741) (lf 8389107741)) (node (lf 12987084341976450596896) (lf 1004423674323501094) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293443) (lf 9002893888271801679880) (lf 3293443) (lf 3293443))) (node (node (lf 8486285992611741450374) (lf 981870486713761808) (lf 891820485338775620) (lf 8486285992611741450374)) (node (lf 12175328513094792527882) (lf 9150539936938691559502) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 1004417078461595704) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 7453367392674450538516) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1400971) (lf 92369915805712) (lf 9002893903664964468772) (lf 1400971)) (node (lf 7583686701) (lf 8043537106642709839900) (lf 7583686701) (lf 7583686701)) (node (lf 1744981) (lf 909801897895477256) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 945870283775557712) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416376969) (lf 954870334929666092) (lf 7674728333653995716650) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 9150404808059149271080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 860290893927120932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 9002749773083725561864) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 1008919579315667022) (lf 891813888269008952) (lf 1826971)) (node (lf 499769) (lf 9298239971626505338924) (lf 499769) (lf 499769)) (node (lf 1892547) (lf 909820589593149482) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 74774039298056) (lf 3473693) (lf 3473693))) (node (node (lf 7046766629) (lf 819749693805658128) (lf 9003002007648207601732) (lf 7046766629)) (node (lf 1712325) (lf 8855401042256591503444) (lf 1712325) (lf 1712325)) (node (lf 16175194319) (lf 1004411581171810364) (lf 16175194319) (lf 16175194319)) (node (lf 3424597) (lf 9002920916466635718676) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p37409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf2180c37b06010c0e1bd830288eb0e5c23a434386f20d0a19ec37906790cee1bc833a83c306a40f041dd835207720f1c1a903c5090e0d58242a4df020c93742ad835a0ab2158c1ad056111f61cb847c88ef0e5c23b41db8352076a1ddc3930775134e2a884d285f70dec17d42ff86f60bfa15ac1ad05690abe0d682ae856706b41594245835609121dec39307790ee61c983b8876b0e4c1da43b787260eda23dc39708f5140e2a7850289ff153c27f44fd8a9e13f2280c54f0a0115962a68564a6ff0e4c9bf537986364de299fc397267d4c960d59324a723169c979530d834e4c32968c1ad25a14aa61bd92a884ef076c0f085b904ed4e3e2be8668a71b1edc404c82b10111ed642887b4a71701840c553898c0218729c3c1db03ba00442b881c0a70b01849be81dea70716f435753818e6209c40c5537f80d216fc1de537d814e028c016537b8afe00840ef537986f61a1407682fea6ef15143a3855a88f30e5c23c537583220d2c08e813ea6e7122c8fb53718926122c8fc536f8e7e15249b48451101a203c434885f1042200c2ad816109894d6e39f851526b64db60c9882d027e1e0e3e58782a6d74dac4f4829313ed4dae148829d15d14da609086b908a213ca9b3c6c106794cce99990771f16121483c455f8a8a157a1d2c04307494d962a8854d09d14d8e2fe85fb0b194d861bd80ed05f54d7e091802ca6bb2094427c851109d4d6e2a281930a2a156a980c5a92601491e80b91ff0912491a9acc7150e3a1bca23cc63f08f14d5e3a586f4a6ab33bc75584891c854d4e7ed91cb091246ca23cc0cb08f14d463a592d5267a163219fc379067d4d3e0b8817902311ea63df87a8a69b05dc0c28118a6974ce49a4c19b02f205729a3c0c108f54d1699e9340a6871c5c37c534180ba078299fc54f0aa211d299ec5bd0b721cc299dc22d06794ce60cd8118a66f0e5c0608478a66b1b0419f5333a6623e442408f92a663123c244909ea65f17440d2825125754b563a592d4a65b0e5c23c532b81da0c02994d1e323d610248fa434186f20d02993c3790d820d02992c5df0112090a991c7350c9e1b7a13cc37d04f1070e0d385a703854c8613a931f8c1218142c6531d834e083c17f81e2a6373c2c0f98f7ea6331cdc36f531786f218c431a8342a62b0de4318863506794c4e0d2807904554c460d38261260d4c3e2cd839a8fab207c3ea530d8b52013c0e0530b8b4e19a23bac81f0ee94c2602381bca60f011c0e153058de24c0e256866a8eef1efc3bb5301809e06fa7bbcf771efa121c7ac52ffa5fe12442428f78a5ff3ddc2458f7ca4e716fc93952fd81aa04fa97dc73b07094a262cc9288a5f34b7c3a48730a5ef0e4c2a9855107794bd603c8228a5e7069c02581c0a5e316842ce9204a5df41f42cc907ea5db032c23e52eb8726018c05583bca5d300b493c82a905fd4b9e02381bea5cb00b4091818a8f5721a43d5413d8a8a157409e92e390464b8642f877aa5bf1af435d858ca5bb175c30641bf834e06fa0efc1a903bd49ce0d492728853154c0558428a5b71f1c414c82b10514b66022929300594b5e35c812106514b562fd8730a5a7153c1bc86cb0e614b4631f80cb05614b3e317858d0d0219b295dc56f257617b2966c0850b0215fc2bd8245025600b2965c6010c414b263608730a58f1d2c37952c5a55e1e3a961c6bf0de520f610281b28eb71d6c41e85e8a58307fc12481b2a57f15dc2b883b8a57b15bc95dc83910ae20ba95cc6110ee7173c2f4475d8fa61d743b980d6a56f02640a3814f03154ad6199818aa5671e5c41c52b18fa24abe425883ca55b054c04c52ab83fe06ca954c68f01f20bfa953c5790aea0cb415947df8fbe215c3e652a58c2617a2951c59f0072124c1cd52a18c7a1b2c159529f908a1dca94ec447253717fc31052998c0209e294bc6bf09fd17be03f80988bd715e42bb8147029e1e7a2b3c5ef0ace17aa312c0fb0315187e30f87170c494a562e785eca52702f405d818aa523069c10781bc8853182c214528586fa09da37ec5530c1610b237dc6fb0e261bf2935c1ad24d50026004800325091e8e2a984288f3f49dc0c547658eca1e7a3d0c7a30f41001e42b87de8003001c00085b1038d4a3e1ff909aa51b215c3d0528b800e000c2e88228a5131b5c2f6483781de062a3fbc75d0fed1d663ac88368fb31d643ec52878b524a02942c5cf07bd21663f1884b0fe91d863b087a68fcf1f7c3d1c857107109ce1be82728ec31d843f347998f3221643d1479790ae1e5a941c39107491e9642587a4a503069c0e1527f8182127c071527d904e1dae423876aa4f703cc07b802ca4f303d4078802ca4ef03ac074802ca4eb1afc09484fea4e701a40f04671817e0ac2335c6710aea19aa938c311060e0c3c57f526f835209ac11e526d8c32185c8cf526b817e18d415846578b261a5432b5269a4d249ac89082c3232149ae16782b7229d49a6896915d057a471a0d9c1a1036549960d4857d054e078a930d26924ca498483882b9226949a693482cf056e0b2c8275261857a0b4c8204933a4c224cc14388a8a4cb4994934d26905860b6481f5269a0be0afc894526785120a7450a5265a0a2446c1639166a4c7185c30c91d2a4c30a2414e8888a4bf1c6c38c925d80c201940c5525b85120a745115259808a038a92bc1990709) (ReplayFast.packedGroup 6 0x145c5475491a7a20782a47c0f909a5523633c869aa9170324062818aa9130de4093818aa90f049c1a0548589c64a0aa41c7130c4130d6a418bf7986a29b421c8bf6a907520c221843b17e5520e53484371489520630580ab085551460739450a8ff5174930541386d6504aa3ec53f0df14cd60939334945f0c1c517547b8c6a19b2a3cc11f0a1e4bf23dbc0e70cfa05bc3db82eaa8ef029c0eb8278a8eb036c070802ca8e71fdc22f5471807a0262a32d465025a0ab2a29c60b28a551be139946d83020c0aa32d2d128ca0abaa35c575262151a62ee8242a8cf1ad437054658c7a13faa31c0f105f5104e20994618fda209aa2fc2fb0d120acaa2ec0bf0559516e9c99459a68a1b7a388c7b90e212e5e04f809d172d515e9be8278a8ab0e5c1ca84fca8a702ac13c531d81d603a4049931ca8a319f4175544f88524c949c243eb87d604c4280544d87ca51229f5d3eb0fd5512e073867d2641512638987170a02511e0bd87a2a88b1c5438b9438a88721940a053c3823a1adc9e18140a88301142f7543f808a02623bdc5170ef51d8e117928481cb1eec3b1832901ca0a8417f543d82f61402a1bc1cb04ea09cc3929436a8770fcc2815439839609e4a1bc181060150d62df806907754e160559384a86710bc30f5431846a0d02a17d34527254ebe35f93aea85b12ec941542b8ae6160c33654298ae60902a0cc2332831509e4028824a84b203c4115423828250863c087c6a83f1c7c9e5541d900220842af541b83ae5066152802ca82f017401653f5823a4fd2a0ac123024a00b29fac35327e9504e0939326a8231c5438e86f8a81f1d2c30e540d8e9a1b0437c540b8bf2104a31cc6390e61502602581c2a80f012c94054058f8e20a42af54038bba0912364c6c90681500635f85210df14ffe11693cb02f64c9a9fec18f27f64f4e1a993d2a7f7145c39c855ca7f308b43898717068205ec9e553f78e3e0d029fac6b706554fce28192d1067d4fc62d29282906f154441b53ef8ea64cea3eec7dd104d4fb606e80d900594fae40284c6a7d304a49d753e784e609e43028242a7cb060408c53e388964b2a9dec74b27794f8622593baa7bf49e418053dd814210529edc6cb0a054f669e484d2a7af0ea49eac67d01ce131a9e9c11d0a2e4e8e0c993a2a7a303b417f53cf8896187a9e6c6c502560aac1a153cb845a4a129e4d2d106854f1e4068778a78b04cc28053c38dc221963c1886489eb048427a53c1854a0bea9dfc05d03bd4ef622585332777067c2b253b98a66159299dc19d26754ede0948500a76b17cc20953b3823e14449d8c6b509e94ebe1f28500a75b4b142f653ab87ca10a29d4c1330d9614029d3c04103814e9633286f2a7474b8c0a053a1a5b615729cfc6bf0a014e762f9939b875210529ccc05b00e54e5e08f86b508a213ca9cac60125094e163059284a7030984984536f83e63bea3bfc76b0efd4da63fb87d2a6a31ad42795345908a208a99dc5350ac94cae3ea87868f531ea43c4405b80b2016c0c5532182de20d298ec08d00594c3e02081bca5eb1ce428b9392a5d3180413a52d5819618fc15952c18022007407152b783524d42956c37d270121c602292b690df4c740ef486d86f64ba22f5c0450bd509de0d4827690d719e49b7486986f64caa42fc37d264121760d49344827b064c09e485783524e122adc73f0ab521462a3936890971af496a484786fa4cea415c389261d207e2ea92f4902700f495647cb8b2e4b02113c1a5044d08ae0d2822a8453069411443e3871a0f8a2aec5450ab907260d181c8838f068c0e343df871a0f7a1cdc389073511761c7845c875b0e2c1d64459871e1162230c38f08c1116e1c7845a89eb151c27a44138a96104a3c2c7cb0f091f263e587c88f731f2c3dc416f905605ba3c0c82b0f011fbe41587ee8f7f20ac409476d90561db2007c7bf001d1e563df87948ebf207c3af481d903e20723fcc81f0ff11fb642387ec8fbb211c3ee47ff90a21ffa3d7c8510f5d20164288804908b217c42e480f90be203a3fec85f0ff91ef642f87bc906321a4418476390d21d8a406c8691019200643488008fd321a43f447bb90d21eea3d8c8690f61206e422881a9033212c40c47e390961f8a3d6c84b0f5920be42b882e8eaf215c3ab47f190ae1fc2388c8710e21219e4358710906b21bc388483390da1c42418c8670e2115be418856e905f20bc2b74789906a15ba3c3c8330add05be3c3816e8f0b1e240b747638f0a05ba007c763001d1d7e3af800e8eaf1d5c007477b832615142ae882310be1dec08e813f10ba1adc36f882110d21eec164832889e7151c27944c38a92130a262c5490989131e2a484c68823152c20844158a9610521eec38d07b90f861c683e087b70e341ed445f871e117a9c9c5450ab5155e2a285568ab315142ac537783324dda9b3c37926cd0e961c883a4a52f153c94b53438e3e4d0a9a0c1a926814cd61bc9334a68f0e5c9a35307834e4c1a984c1a726114c4e2ea9312a5db18fc97652a387124a8a95fc05f257d4a860d692a0a5330df494c52758a5a49d2948c04b252109d61be827484f70df413d41c1834e07020dec1a7037910b62a9842c847b06ac11e42418356090211fc1ab047d13ee2a784fa87df0e541f74671835a19c2213c553084d10962a984248857154c21542fd86f6)) (q (ReplayFast.packedGroup 6 0x31946478597044e35f46e68e1918e253340f281b30f1e4abc70f4e19991e089c6b68e189b9b35f40178c65191e165c6e692ab18ca323c2cb82271ada1e3c95783cb0782392c1fa951b2549373664782271ada0f0472f4d7d98ca323c1138d6d048e35846e68249078235f26e6c2272a2e31926c7cc6504aa363a017cc65006600ec01781af05720b1c6e694ed18e250b464d4dcd98ca089ca818dcd29ee537c6fa4e1f98ca323c2cb8e39254a17442e78e1e9a2b0f147484d0b89ce1132647c227191e540c6f48c6505725432647cc8f1a16089c6b68e59191e0ffc1e38e8a9a17548c7194c7d83fa06ca632c2272a1e54946328d2b18fa54447194c7d844e542c396871b07fe186c7488eb9192a1864057951298cb5494a878c652a1e089c6b68d251a1634141ff83c51a293196396871b0c3a089ca858e710c263194a8985d10b9e387c1ff83f91cce02bc63e4e719c6654a41fc8e7098cb011c113820f2a161cb438d861d03ca35b42c886132a260a442f4883b0eb254442d483ff18ca392c0578c76aa531cb41138d6d030e0f54216871b0c3a38cc72c8c8f07fe3a2c30b8409015e290aa93c4b12505544e107837b145a5404a8983071b3131962c885af2506319430985ca98cb0f242588c64aa4b089ca928d251ada342ca6683c9189d4e1e0d493869c330f2470c5525844e06a41be837b270d543e1138d6d2a1e542c69283c11a15543e1138d6d2a46543c6475523844e35b41e783c31cb1363e11382471ac209246c754f7aa0253dc65a82c51b3153de16894f6a9db00dca768c48aa4318cc996551f85a60b7465a551d8daa4a52a8dc5cf1c8954662c18244aa2f091c1248d611aed53de15c9501195d387e6bb94f71c3d54562ea87a92625544e1bc837b146e0a8c51655119ada3864a8583c918e1543e1e083cf18ed5436a808db89ac30de41bd837d047e358411e550b84225332a84c28715b5319664d869518c9541e2c18668aa0b18cc06084a92659540e10994ccaa030de41bd837d29ff0abc156857d003a078aa7ec37906f638fc62a8da2a9f701fc12254f98af6078aa7bc37906fa53d62ef8089048953ce2e8882ea9e317541ef54ef841e4bcaa76c03300623282a75c54b014205baa74c62d105d5366391817d093612ac27f4d6d86f60df46b3c5bf00d2078a6b0c57b0036078a6aac4c91a9f017c1dd4d4780f217541f04d418faa0e6a69bc40302b934d61bc837b19e3032c31f82b48f1b0de41be878c994f013c2d49282844f351c123822700065364678837906f609741308d671a6a35042e88d55194e517469b832304564a346b088391ab9351e113802f29b233c41bc837b250215d42d385a9055e351c69b80391a9e329c0aa836e844f089c6538d6d1aaa35026b6d4d919e235b439183790e360984988836f0b4e53760ad86f2a99f060c0ba81189adb5364678837904c20dc26aec591254935561bc837b05b60b046b68d3718ab18d41574227844e35b41bd837928ba34dc62a8d5506f25364678826106dd3556113837b06f2517469b87230e3635546a781590de60dc26aac37b06f2517469b8227299e536467881b72622353e6b68c5585863502113d4d919e2012c2d39281044e025c62a42279ace536467885a708fe12ec6a3882b0f9a1f4494692af2622089a62ad4cf18aa0c7469ec10d043d3156a6c8cf10096038c01185a725020dec1bc945d1a6e0df4335866d0b06091469a8d3d021a315269ed4d919e2359c39183790e5a1c6c1308d410df20c8c2008d550c42185c0578a36844f3504a6c8cf10096169c940824706f60de4a2e8d3704ba34d419185d12626089c6a794dd1a7a357436d82890acd34f61bd837928ba34dc25c8d3ca9bb1c8c38d83fb0df134f6a67866b063a0adc69e54d9a9ba34dc1628ca705725362a73c04d285953960ab92588f1b01fc11e456b8f1a1d643c792af0b2e095430985e90ad6172aa71c04925054cde2649336a9c3169425883a4a9bf00fca16c5a5285953761bc837b055e517431a8ca705ba35b2a6dc37906f60abc1568575002a0702a6bc04d250553562d283a4a99f533c69b94d519e2535c6b682c9057a329ca6cc10f1a795356a678d3706f60ae41638d3d29aa35b2a6bd4cf1a6e0dec9c88ca7057634f4a6ac6ab063d534e02094d18b4e0702a67c37906f60abc156945d0aea18d400a8ca7038235b416e8cf0a99b0dec1be94cb80ba076aa64c35925f5531e35b883088e315f41dc8470a98b06ac0d48274a987530c21f84311479530e52b843517c911c623884d2a9831d3c30e46398c7a18e2a5fc67b05460c2417446e18d6e1b82a5ecfbf232252ee16e90568ec700b49be8762a973063c0a054b78cba199498f54b5a50a09e411881cf0b1952ce33c8696a8170284a0554b18e2a201e392861c8fdb142435a873903264fec1b194588827065c04f84130abd1c0e04f880710021fb441084150e065282a57c1330d9613faa2dc73928b552b60cf93b98e9a4ee2a55c369264d52a6299874d294f0da437c54a58d1a0c0aa51c7472941497e38b925f04f152860cb843f0abd527e1b2835316a5527628b8140a9373dfc0fe90a8a933145c58c5497a68a1b8a9e1c35327855256a4a820b03fa416aa4acf3d03fe3bb296cc07f03564b62a49c5110a1e303a547ca8f16ee142c54b4a8f8a12) (q (ReplayFast.packedGroup 6 0x28a460084b51d85300639087191467190c3794a29945215442a78a3297c7037c75787210e3215342a8854f182e2b142888c23096a1bca561c32b0e561c642a685510a9e30047338eaf1586305c5f18e1f1d4213b42408e751c6e0fc472f4be399c64d34248848f1d86535471b4ac39d5e1c8438c85510a9e154c5e885070a2a2b1c5f18ac314aa10e474783ff1c6e1be4388815519c5399e200872b0e32397e747861b1cbe39c2600ce670a9e15445fd854d17fa1c8438c8eaf17a22b1c6008e7509da3a8499f86330de530061fa85510a9a2ff42a98c0117ad399e2a8854d17fa154c5eb87b317fe10dc2008e8e980310c47474bd18aa2153c284851317f52b1e2a8854f1802141c60e4a33983a142c5634a298aa2153c284851715850cae3d9832a8f7b15342a9855129851ece39587190c391c4624984891d863914750432b8aa2399c3888a590aa2153c60c872b03120a1c14b8ba5163a4a1413c93cb03960c7411181c517a22f1461294bf02421ae41a387b30f7a0caa388c5510e220a7414c89f28e233a2c3a1831d062e0a74144872b031215442a1854f0aa628f452a8a1b1452296c2f98279279619ec0e28a33297e1ae43884e8b8a9a154414e8a569ccf15342a88e6716de0a4c60f4e678e421c642a8854f1d162dc460c8e671d1e100475e8eaf04aa141c2848d2917fe309c9d293069ccf10bc7334e8b85261544742c29d140d39fe0b0855e9ce315342a8855317ca10cc60f4e679d1e397e21e85510aa610c45f34e5984ce071a725c0c108f9387e2a8854f1c3d3916319933e9c3f030423b4e19872e4bb270ac05f076d1b8e39c86e29c1f2b046fac509157137be3658133068137362e78cd38b36334a6dfc44b27dd36d60d481a7043136c69ae869a9b5b1d2c9644da9862e0c026cad48b093a4cb26c7c057038d35f66be82c705923b2a6beced105ba3baa3bac77501ad35c6392861a9a5f1afc27d4d2b8afa0782692c1151a43040c0c54d1b8252140a68ac2ef03c133ee17782b099cb1a3ca4747ad846604bc19d429f838e0a7c3d6879a99b34da41cd4cbb83ce06ca657c03b0b460e6a3e5c741070a313c34d475b8f96089c3ad8da3058a3302655cd7704ce00ba3adccbb0f96089c3ad4c718d564c123adc75b18e232bc24784931b6a33ec6e24c718eb631c4655848f19bd32ae1628cd919f63392638c2c518e20ae465a4c71822e31c23adccff0eb632ac67f82c51ae133fe12f878c99cb0b1c1628cea8eb71d6c67282c51b7d1d6e2d1803b049e33fc3ad8d1499eb02e467a4d158b4600ec01781b303da337a67fc24f058a168c01d802f07361f5c3ca81b303da36e267dc37902b61bc41b94cf58c5a117a65dc7cb044e33d46ce82c5197533d63e5822719e933de11382bf1b4533d615f82d7195d32862e885ec99371aac3364c8f8d5619aa627c7c910a91f2e1138d050f9633ec08b8c4f079e3492632c35f16ad1f2e1bc87cb191e326c6328d1b091232840aa837298cb326c647837918ca0dcc0ad8d20991f323c64dc37f19fd323e67b8c8f1a36319469086f1057a34ba632c48f194201146324c8f890e120469786f11a4131960aa927e970713b422f47cb99ee1f2c650802f05ca0de41bd837d056e0af467f8d2f02aa0dcc1b7825f19ea099c5c183110cc22e223e5c2bb19ed089e11387cb18ca34141bc837b06fa0ab4a2e82af004632842c18635048a34bc67a8c8f1a2a0dcc1b8815b1936348436a8d2a9a2b34bc6828ca10e460de438d86cf193653741b74c9b848e34ac2e88c959afa21042f64c8f9a5e328416d8cfe98cb0de41bd8d41055e536c2ba8c651a2a4c4470a837f1bea085464d83cf1d7d3196647837b06f20abc2ba8c6505aa4c441678cba98cb0de41bd82ad055e15d42c1837d004609146328d41191e00bc391872d0e36325465593110dea32ec66f861d0dae099c3098bb6992b0de41bd82af0aea536c64a931105b637e264ad31105b6372410a8c6b98d60f3c7044c659c7231946f7837906f60abc2ba931106fe383a632d4db042a32541e78eb88f971f2c2cf85991c711f2e1bc837b1a2a166c62a8ec4844f0a8411385a30b4253f2113c7cb191e089c63282dd1a823afa69ac5d10bd1334e1cd92b10bd131961bc837b055e34d46698d4119d6121c2c18c65195600ec01781e7049235b26bec7d5254535b63ad81b29a830de41bd8c549a2b0a84a7e4c8f86f20deca2e4c6586f20df4a7d47cb86f20deca2e82270f963194638c3cf189131961bc837b18ca31546754c65822e547a3e5c227007634d41bc837b06fa0b7415682af0046160c31a82451b2a3a9c24487cb0eb735043c9422785420de41bd945d29fa0b74660402f844e54040178c8f044e35b46d4875b0782368a3adcd15005e35f46388c65191e165c6c783f1036636fc6d6878f0c26173c3ad4d1598e200bc632803b07fe368a638c02f044e35b463895011b5131de96285e898e3323c1e28227005e54046d8402f98ca323c2cb81a1005e31c46c7804907fe0fe42018c77071616bc6be81b30f161e3c9578d15078a399c74285cf252a20bc36a862d1d2e39fc2d284a5250534566478c7718e20ffc68a4c7798e20fe41ff8d8f005e31946478597044e35b472f8e4b1c8a18442e785e910861e540d981e5040a533463b4d7d991e07fc6324c71805e) (ReplayFast.packedGroup 6 0x4cfc28380df182509fe39587190c3a012c03a8727038609fc357832b0c263b246f9869505262e02195cde70e5606242a78b7f186209f41958bb72a263ae49424de79d663adc6f386130d2a30ea13fc04b2522501c0de85730aea16a410a8e4b04fe38c41e78c8ca67f4cfc56b427f83121cac13c854f0aa609fc9b49513aa362eb673c84ed1d4909fe5bb8c3104fe2eb2a88ccdd19d2544c67786d50e421c64379951119d201d439587190c3a546e3098b7f2a2f0a445375473a8e62b5aa89ce5f2a23337467480750e561c840c4871904c2097465f86f9250a187436d950f8c262edc1438a6eaa1b128c390817f1c5a18a43168e431b4e3a5c1a08d28aa1712cc2d4804b2505537e3298c12a98707949864e618aa2154c2d885af1cc1523e2288bda9d433a841e08cc8a8e730c499fc50b186d4a962e892a4a5ef16c402981f9038d20f62cb883ca593165c0d94e9782b215342a784b91d2d3b0e0878cfc9d7b0f3c1e083cb1c9e536c64244a38946387a757c5b10b5e33ce679937f1a1d3a862a88553079e0edc02f8c4c995315442a985b10b5e32a49bf8cc8980f301c606850b157d3a3e2a885530b6216bc745cd4b26fe3872730cd6b26fe398273ac5510aa635bc9bf8e649c9715442a78e4a9cbb323471bd4db1cad383638c8727291d37b608b8dd09b7b16941d294de9b1b13b467a4d298c6a338e05f82b28fbf0bbc93544a18b4e117e020928088af1a5c427883288ab4d7434f40759bda39d475e85cf28e638dc03a8eaf08aa3a8427684811926115c761862908be003400283e108ef1f7c415445788aa3a8403a8eaf1bda39d427694731c6e120475e8c9319ea36f422b8ce324d6128423b8d289927173c3fa87f70fc61f4c1f080031055128622b8ce3272251cc71b81850aa21c9c2a98da926fe084472e83c3192511de22b8ce328e638dc03a8eaf08aa3a842408ded1cea13b475e859b0b9e00ec41587cd0fa2001c3f892af07c233d403c8dbd1b1a18d405f82b3065a383436d82590bd9115ea398e3700ea3abc22a8ea1090237b473a84ed1d7a173c01c80b710561f343eb80070fe21ddc1f08cf501ae01e46de813702723634706825f1451115603a8eaf1d7a51cc71b85510a9e0e5c9768dbd0656338c01c848f016a20ac3eb877701ae04e416482c51c1a3b0c69483d984c2397a195c49f1c3d01d61ec84551bda39d419580791b1a01d41ec84ad1d860b2416d82dd1b7a38346948261065a4c442b98242865711dc3eb94731c6e3a2c6718039065637b473a8ebd0b9e1f3400383e109423a8422b83df071a3a3c1d48e5c9d1f15442a9937f076e359402881a3001d12861ec85510a9e0e5c97684a11b7a0b247614e8b895e0f62388c05f25ed11de1ec847f1d7a51cc71b882b007211562578ce287b351cc71b872b0e3215442a784011d1e186c38894c307b211547508477267e00742be92f71d15115675e94731c6e0cac22a92c91926542c3e6882b00720434671550b9d7a51cc71b859b1bda39d42e7838d0aa2154c00383df081239749bf805f1aca4bdc0d185ad105d4b26a3983cd1c6d0f663888ded1cea15342a983d92a162f6a388d4731c6e1c449648ce2a8e7100ca39550b887a2f72a61c5530a9e2f642a68c030e561c64747861b298551cea3994fd1d4253b47618ebd1bda39d439087190a9e3abc379848309da1b546045473a9da3b0ca7e8ea10c5237b473a847f095612cca858eaf19c61f9427680b728e5542ea7e8ea129da3b0c6f68e751d7a1c8438c854d0a9e12ac75786f309da1b54a818c2d08620ffc74755038b9e13b41ed54fd893615442a78477267e0054a7bc575250553b62d284b1074a539ca6fd34d29bb1aac9b254db8aa2154c70a54c3886e3012a47c10f0d5e4d92a16c1850aa21c9c2a9937f076a0c049f7c57d0561129e2538e1ea557126c1d24ded8aa2153c2a98ded1d424aac67180c108fa160c9b4c08107dd4c162c1847ca55715442a783951bda3a849768dbd016a154c0408ebd07f60fe41f78eaf1c6e15cc247859b00720e6c3eb877701ae04e416292ab1c1937b675c8d8d0a9e154c0408ebd07f60fe41f785d11d5e38dc2b985830b3612049828ce3016e00e41cd87d70fa21ddc95780d7027238349888d2905a2093c16e8ded0bda3b0c35586cf0cd14c161fa83f91c6e3a3c964c10d079a324a955d3111a513bae2a6854f158230242858c0e9d8b0a245d64ebf86860dca75cc54f0aa63a9e04485df07dd3a5e37885409d2318d41594e8b877e3972738c01b0131399e935833e9cbf169c9834d6d865a0dc2600c5510a9e38625f1c5510a9e154c1da83b70af62b0e00d83ee94530cb41b747bd807635b2195ce6715860cac6f687210e3215342a8854f1d5e2f8c6718a29182e1ef456285110272308c70693a526220b4469447bd8aa2153c2a68a29182e26a45618be319c63abc23f81370f7a3a3c1ff83f51d7a38dc73a80390b360e6c27687d71d421ddc97680d7016a36f2514cac317c6338c7578a29026e2b0c23f854d0aa61ef4747844d07fe0fd43078ebd1c6e39d401c859b0736173c3e687d70fa2001c3bb92af01ae1794006850907c128a6561832b17c64d346718eaf145237b40c28727059a0b5416882bb1c1a3b0c6948dbd0cca19749d38041038608441b48301055d2f8e75780df17c6)))) (q (q (ReplayFast.packedGroup 6 0xbbc1688dd09a7715bc0868d3a9adf0f142544d5fa9ae15ba6adc1bf019e356c66e872f09523adc69d4d4b99ba1cbc6a594c31d6e082c63a4d599c1e2aea6a5ccdd1ab2352c0678d5b03fe34226a5c56f021e352a6adc4b11b793566101820d1a1253846294d53900221326a6c5a71a9931662d38c589a9b083c0e045cd905e17346c34d4b8e5e082c0ff8c691d6e33f2397c4a90e5e0ffc25483c51ab11cbe1e08d4a84ef1cbc0c482dd05ae0b441628d4d1ade385c6fb8dc700ba084c1778d150afa09da6a6c2d129c237b26a2c22d295534fe1e08d3b879231d266ec3c10951326e2ba81c098b3083c3efc047038118ae2d38c9a895334fc69d849b1ab612ac1c88e0d1cea18ac23f84a918b2337467981bf0062033c98687df041e4d323efc04f0b5235146a68d5f0fbe2f8c3b78d530fe22e0a706cd3b096234fa3efcd4501ae04e494082610fbd34fe66e8cf3194e34ee72984a9079e3162679c5510aa633ca66ecd3f19ba39d47068d3a9a7f337473a84a918b20f3c72984b31a770b742b74cdd99ba15bc25a810f1c9e34fa66eccdd058a34ea66ec4a918b20b4469f86350d5615442a982d719ba4dfc7478571079e19b42588e5299bb12a466e8c589caf0dac37b4e538aa2154c7454e4f808a0b2c15c87df1a760554725c0bf01c539261db80112505381e24e8e449a8b02dc05a8e071ab618fc69d4cdd8a9a15441e784e90962352a3efc5510aa63512254d4db0952393c2d7c54d0aa61ecc22644a9a9b612a46ff8d4d19ba3adc68785af05ae15ba2d7c2bf059634ec3ef8d3e8953536c30c8719085e1cac3118d4d19ba16bc2bd854f1d6e343c0ff8e4b0ade12a474b8d871ab6395c72484ed1646074c109926b1a7e0ae469d4e4ba9b633746a68eb71a1e01742d7857d0e5e062416282d11a7634fc177821304ef0abc19682769c0f15442a780b3016e11f46ad4de782aa50fa66ed4db19b918ae2a8854f0c5218ac6ad92ed1a75337666e8d0f1cea0b746a685af0afa15bc16382d31a7634fc177867099bb35342d7857104224e9a2d7c7111a9a16bc69d8e4b1a7e337468781bf1d6e0b5473a4cdd8b5e34ec7258d3f0e22353470382d3059615bc73a8dff195b02fc0aa84b524b116be3888d4d00ba061439382a1022e34fc17f81e104220ae468745ad8b5a16c42d78de718b21c4466e856f195a34ec729810b1a7d32b62d685b10b5e379c62c871119ba15bc7258d3f1d6632b425a8e7499bb16c42d78de718b216b46a68e0719ba08449d38eb70aea39d416a82db059234fc7478d3a9c0f0b141688d3b1c0e34fa75bc21129a5394e15c82bb1ca53abe00e82b09d1f1cac0c48d4d1bfe0bbc15882af003a0cb494281e29a7715442a98d3a9bcf379c1e78e8e9bcf01b42d785b10b5a364c7578d3f1d6639d42588de7195b16bc0df856f19ba0ae41658dab195a37fa759c2d305aa394a757ce610b5a364c2d785b11d6639d425886ab0b4a19b431a8dab058a3aba759c5af0b620b74757ccdd1a9a3a86107930c9cc3043c2b74e53837e3372725d4db1a9a381e109805d1a2935166ff937f1a8934ee6d5937f1a75356e2a885531ab64dfc7294de7819e4d326dbc05d042201ca62cc5510aa631ec9bf8c589b2715442a983b49a7f15442a98dd526fe34fa6b5c213268133a60f6820518b133762a885531d5d334603f8240995b02fc654c15524b12fbe5f782b9059636825f7cdcb057e366a5e9cbd90a262fba254c4a91c3d15be2b78ce897170bbc157456f80ea15bc66683f507f22f4a2b7cd6b19de2e2c6568075037e32942cb81a119520e342b792af1d42331420183ff19ba334436a86110bc935ae03a8ea11ad616946624d878a9e154c9b44cad8b9e17446668eb9195935ae7508cc517ef0124a9341bf894601d40df840308022f4e75e8cc4971715442a786290c56335c70c8cb2894701d40df810f08023af4251486f895e4d92251c72b0e32100430d840300ea21bc2a687270aa638f47478dd11c4e184425186af1c861a545fb44a38806128c716838f02ae15342a7940909723a5c12e85411bfa35eca8686cf265d21be2c88595080638f2253c5cf105d09fe0d2859129e506fe3908719037e1bcc1ec86f8837f544403a872b0e42062438c854d02fe153c13f81bf17a6392c12e861d250a0d046f3886f0b4e34a4a7784a71d6635ac7098d931b86099c1918b8b0a122e32253c17f0e420d040c4872b250a129c6db8e071b0e357c309832304ce2e3a253c1890e564a142a6854f0db635142538d749c97012c0e18e4a894f099c3098ba90a122eba0dfc7270e32129c73086af0b4e04340df44a78096070c2538e4a9cc309846f38e6110dd392e6f3886f9d92392c75b41bf90de012c10f8de7272206fc7648eb704c2392e36d8e1690df392c39594090b4e1cbc0c481850e4e12d4337857d0c6a0974942886f003a025c92c4e61896a19aa725cde71d923adc36d8bd31c2d379e6f386d50db22f4c7094de79d661b5c7038bd384c2129e0aa837686570ac41a1427faa2201d439587210e3205fc30e827f094e0cac759826104ba184c7038341068e2f4a253c72b0312153c618825d250a3b12195c2470aa2153c19586130c32398474a826104ba0fd47098d931cf22eb40d2838d072e4bb42538e4b1b8638f431383230b2a5452195c54d186e) (q (ReplayFast.packedGroup 6 0x1c5c2d386f52969242e20c951a8ceb19d40f285730e3e1c5c20083ff07ea1be448586131c0e2dfc19086d70db63df483c908d0b9e357441c928d0f2e4c4c1e790371df201fc1098241204a09943059407257e015c8414f7d8b4e08548ff83cf1ef9242e1ff8675121641f4959951184360f04aab9086a567084caa44d018792421a485c5750b4e08541ff8d01079e3e0c16d82c31dc6242c7954d01a40a0b6c1618fe9227e242e18b8670920f4afc1e090629077430c1e78f048da755548d8467583ca0c142c7871f0e2e17c420083ff07ea1be4aac86131216241c5bf92b31a0241ac83090650daa1b4436985cf1aba20e441d8759079e3bbc10990210b6219d441752b383ca15cc2d3820f042a4364a8885b100a64accaa9807f048209940e3879b255e0f3c6ae85cf234d4ace2d882670ba2071c9598d5caab346c483782152aab0f3c7a745ebaaaa17aaaabc419257d435e2b9857121ad55562b993092a8a095c125903b00fe09041369546aa8b41bc126902f00fe090413695452041554e87a86d521f555462e18aeaaa9f4c3c785554d809606f25aac357152517162b985711dfa01749df8d1504da4314826903b06462d4c2e28b54aa9741f4aa4c3cf1df955062b985711dfa017468a90c50532381a2f5c71f0e2e100437c85eb2a824c24aa3861315d22dfc0f986db2049551e814954583e64daaaa1caed06be29caaa0d30920de408430981f315d1544686386d5219517ae38f871708021be42ba85730ae217aca8890c52a2b0bbc7578d14aa23381c2e3936a8bd717ac30994cd95d20a5c50650d99ea21b547a545eba61241ba09ec5eb21b204f412b90f2827b04f4879861321b252d61ac8b7e8ceb172c33a8831109a1a6aa4fd1f5079e3dd2879d09b0b5208548f983cf1ee5436683385a9042a46a41e78f48a1af09b40ef801b0481431638f833d067e09b478bc0850481381e5bf834d16a517ae09e85eb1c0e3c5c12b930920cd381e09e8e0715d2184c78bd3092135381e0f990d72046431430985a716fe1b5c86c413d8e3e1c5c37a86f9273a197c2d385050a7e14cc294909b20ce184c12b8a9316ea2d9c5be8b79023e1cfc06a813c8bd715cc2b885eb03be18349df806100d2109c1fc8f528bd715c438f826d0bd60cf41a094871a2a01f400880988bd74dac10585eb008e00f477b45eb84da381c9b5820b0bd643cc78b8613037a426a78bca93293e2dfa2f5cf2504da381c13885770e5a1cac04690f30bd63c5a792c5750ae20bbc68a801d05693c5ea5a8f251e2d52d6396872b00ba00b408880e9291652a609180cc9e4b3dcc792861306462d4a879c1bd20cd381e70382570496444a703d1c5049a43ca6cace071b2952761c695148ec753143b15483a63e52d23dbc5490f6d506e38f9482a65f06b4a0d486d8b1221b2706c5071c1915ae0ff856a8e0710d438144138872104a7b0c19329391dee1a8877a90bb533442e4ec5a65e3d826f6c1931d8936b62858dec970712145c14bd186f236b2563cbd1158d524e2cd9294a573164495c53a58a16524a92fc0a724bd4e7629c93a4a72f10cc9ce53378a1e4e5a2adc5450ab503d607a9510907b00cc41e4da981da36a224fc49f266d4fee36094a8a7d3064c9fd53af8a524eba93ac52b27d1207e0d2881ea4af1d1c92b4eb3888a3aca251c0cf094535962a792748e5f1cbc6b2553f878a0f2c839553d86e254ee1bb8127068554e62d49310aa6f52540fd82091df554d62e88228aa6705640715531a526038aa97c67b05d554b61b3822d1bdd54ae03f807b250954a62ae94610829549e09484fe947f28fc21f843517d928fe52f8431147d549616882d51dfd2f9e392871f0c824d8a51ecbe714b210cc51e4be7886a11045f3447180ce0eda079c01d01e611c25f8d51f2a4a10d42208bf0aa4b547c520843314cd548e2eb83eeaa3f10fc21e84311485546e2db83b8aa27018c0c5551183a20c02a86c06d0d5e169ca79c2072929104604f8439082147662af84312726144c51d4f67891a124c8094f539ea6476499783c91ecd47667a98f611eaa0f147ad4f539ea64cbc8ec8f669ea73d847a951d9a65e0f448ec4f679ece47c2997c3cd265d42061e083cb210153bea7783c1077e4902a77d22107964842a03c5b1038d4da69b482c505ba453a9b4d009058e3ec29b2d365058e0b147fb53659f5e0b748a3533fa67e455416e8fb2a67f0b1c162901aa65f0f3c1e1920c9ecf0f441e391de9ec33d9c7b883c11ec13d9e1e583bf1ecd4bb631c82b2a523039c33e8307054613149c694509d8b142c9c94eb990321fd2610c5450a923082170c2a305c13ade801909705ba48f2301c6030b193ace28f83e51d1f51342b2817102e6140438f87a29d17027c21d85f30829394e03f82429c9f1c5c38f86f29c1f49dc08c4ded823e37b2706c851284a15626f6c193028136f6149829d141535be39f948c9ab739f475c8d969a970b741648cf8970702dc5c14d3b82aa01fc12f943e8eaf15442a7863308f909de66e94ed04ee38f21c5c6350cd109de66e8d5b29da34242cb81a11c0e38b46a5872f09520e2c2d68d6f1c4e34ec05b803704aa06cc3c58dbd1af60fd471180790eae015413b8c749b7b00dc7038e2d04aa06cc3c581a11d72388c2e7882f0c4e18b46d38dbd05ae37f26dec32d055e) (ReplayFast.packedGroup 6 0x435c41d8b80aaab45d41e78f3e9703169c39287170d5e2df438f871706222e048d1555187920f3c8f0483b8002435c41d52dba6ee4b6c92b54058e8e501492b4b818c9e194c5bf954516cd20eeaaa8b7d141a15c42d3883b042a0c142d483450e3e1c5c0ca8741070a1f1c41495511702193c329855f16fe2d9c5bc8f0b8a621bca41dd54d15d206f40f9820b002201047c18f0b10763b8aaaaca0d052e0c7457444e189c21132aa8c0af07963d7286bd0d72aa14c6e38f871703964c6c20086f2aaa3169c39287170d5e186438f91190c16554caa895550de615842265555aaa65504188864f2345554e14e8a0eaaa3463c34a9242aa930c44507432b804601f4195531b84da1c7c39587170e4a0dc41bb812702a64c6c9564b6996d6193c5b4554780460262aa2c5390de5435e9b59309042a169c86b9545053a193c50755458b4e16a45c0536b863a4c2298dc6750685446614490f3853a27f286bc6190e3e1c5caa086f3080243ca841c20b26352e0690283cf1f0520ee1648d151e550006000908310762e0412b906d04ae1c5c39285a70d5e458c149911897030004841883b1702435c836445588aa157a86bc37f20b53df60e58da897031c5c38f87250b4e1bd43578b8116fe2df47be837f0dae46827bec5a7206d2e06aa087170b4e1c943578b810c2e4daa5c0d1631efa0c445c04f7d8b4e185c86b483b9efa169c83682572a8a169c41d906caa8b3df42d38617213210047be95450b4e41b412b871f0e2e1be4aa055458b4e41b436d90a30b4e185c20090989efb1c7c38b86f51efa551412b95492a8e2dfaaa4cf7d2a91553e33d869eaa9316ac30b83ff2131551e36b90aaaa8b3df4836532ba6564a8aaa1c43916b9545e200906aaa230a7414c89e89efb1c7c38b86f50b524c2410a8f7d04ae47548d78f4d0526545c12b86d5239a1004a49c3cd23853df638f87170dea524c7be95110dae5502a88d5112a814d769ae855eaa830a7450855118c2e4904a4986db08024942a49d1d52612524c5bf864f296b0c745be54938b5246bc98482151e9a00d48ea86172386435c20091cd07ea12348df882b2562524aa0bd0df03e23e029b5c6db0dae49442009240a1af47548e186d508024732841c00121ae420a959c37f233d435e2d390a8a10700048e990a90e3e1c5c37a83551efa0a741ac8a10827b0d645a340018ae6000409e908304ae093486b85a720a240bc03f8209048209b410c936aa1af04f40009083049a095c30985730e3e1c5c39286f50d5e435c8389051205e01fc34a820904822cbc1368218a1af1c9438b86af0c26435c88cc29121b30c4453650d78b52095c309916722b20a4453786d507964584200915ca107184c84185a721ae20ec82850d78b4e08245748219218b0c1c5a681cb217f28341438b42a107184c38b871f0e4a1bd43578b7f16fa40dc1bf86d71efa417a81bc64f0622459a09ec001027a169c81b413d827a000481b8355210542461679118a1071c9438b86af0aee15d438f91d722ca1a54104908303720af416a91331fb202fc67182b101ea00b40978341046e0a4c13e8bb4a1070a4c597413d800204f481bd06f06fe4172703c3c120f904f639287170b4e1abc38f86f5027a381c7be83590b862e02814c26d0c192d5e1ac834716ad381e8eb91650d2a2df41448307168a2d3c0e58868827b1c9438b85a70d5e1c7c37a90291c0e04f481b955115d140de0f98209217d04f62d387250e2e1abc814871f0dea15dc86b8341025e04ac09e820904163cfc02094169c0f381c14c8aed069a2b7a814d1d722ca1a541048aeaa04315d42b985710e3e431417782b1003a04ac0f1826d06812d561a38b528da719543298b808ceb030c15845c586b22bb209ecaed069a2b7c0939542800315d42b9871f0e2e000430c813d0cea1b4c2e28257049a40bc03f82410c160f2c83085a5073a100c1fc86f520e241ac83286d518262fe4248848308123e24834849f20c5171630c871f0e2e17142d2839d0dea2d9c5bf83d10caa2d522e2c61910761712369c5a9042a408412b86d2a04308542d486191efa1b4e1e583d11e8519d630c85730ae21c7c38b867520de1b4c125903b00fe0904305826d04360f2c83e85a508060fe437a90ad214a424436c8bf90812421c483c05f07711b4e30c8675107641ba33ac5a9042a1b4c1aa8f7c827b000409e9309120e19d25aac1171dfd241e12b8619107752d438f871716aa1be233ac5732a8a18642b88ae903e6082c8108eef21ae4efc81782650ba2357441c928d103e41941fc85c58796418209ec619027a41bc2e2824b2076435caa345c5a0de1c7c38b8ae903e6082c81495410b8a197c37a413d8c3204f41aa871f0e2e169c37a8ae91c0e07cc105954f0aea15cc38f90d7218a0d0417785eb818e0ac209ec5a9079646c2000c573027a17ac33a903704ae0934000902f07fe01fc83082410c1609b4483821a800307942d485a7041e085420086130ae6163c1fa883b00023d0c8d991ad234e43c436a85cf00fe1794120883904ca1e5c97b40018c2615cc2c783cf1ea23d1c7a590d91e2212342e7807f0bca090441c884104ca1e5c3ea8001105540de09e86750bd615cc81b906f07fe092c83e903b00fe09041369510a06f16a410a83550da519d633a85ea96ab14fc5aa4f7d8e3e))) (q (ReplayFast.packedGroup 6 0x9c40e694cd2a363d4c081810f0b4a062c2f59368aa2311042198a02a99b06bc08a8220a6b70a744ff52b5818e4ad2795cee3058a3caa8a9d153058a40626bec1af1afa3b941628f2c82bf4d6c77041438286057c0a253c9806e06ca9bfc5050df13c2e3218f0aa6b70b14794531b81aa4d6a818c51727d24b8c0a246999dd25444a6641b9a6fe4bac139405b8772029c139400180021a640dc931b2aaa016c818503398220c2c5df5031aac6086413695712792555c81983c107fe40c29e4d563043209b4ab8805d0c1615cc2b8957f07720f14819405b8b4e08442d485750e3e558c305883b00b61134200810d09c652d426e83f50a020a4c23a957280b720ec30585730e3e1c9402d818104de028c18094712b0e056c1f78e4f2a4e4f241b8405b8e5a1cac41d803d2ad2016c30585770ae61c7c139807f0bde561c016815b07de522c27f5593841207bc813559193ee27bcac6c43713e94c6e0dc86990002555411085a7043e15d4ac6931b2ac5563611085a92b1a087aac7d26d231e184c8c6558d9ea601a4a8d860b2ac70a4cab1558b80ca0782ac4d5891e7a07cc7815589841607c485e55559dd21a62aa5d54b21514226aaa919ea08b0e742d54f8da1123e341649044a06340c483e5033a0660934843557780fa55daac3d47102b61012211c423080906e608b81b8ab0b08549875031849a40c2ac1c133068555ee32185aaaae3560c854536f80d2077a81cd36f1dcd06e60dc90390d315586ab8884ca0730a4cabd85711dd2086c20c956304da3402774c2932ac134067748d01049a40e41e49032ab07093481c556d814655b2774cefd049a3ba2ac0cd7d1dfd55fe81a826d19a140d684d824d206955eeab395632af65582abec385189e1a7aabdc60b04360734136951b1a02093481c903507a23ba26d8c64f1b62157aa6fc64f29bd20ee0bd883b04e554367b58f8107823d7aa4ac06709a20eea95ac32f056506e6a86949500021a642d385a90aee1cb438f872b2ac2558c10781b9256a3d4ca5a837106ee049c0ce8535021e040c271818b07ea09bc9be85010686032cab9d5730522293c5378655248d55ce1488a4f14c2143453752b58ae2067c95a550d80021a64a4a950c8efb1ebc3be5563852209f4510550d868a558a95ad2b52a19558e182829114ce066413e8a21280a182ca8f556185220a344fb5559a482184c921550d8c161cb439583bd25d6006cab950c58c2647ca690d0c51a4152d638f87172ac14ad6305872d0e561344a8d801b014e4ad2a4ac2930d313d9e7f38f672035431630c861720313486803861320091a6600086992ab234841a29495299a43145be874100da08645068287032a2d0c30581cb16ba2d3421a830b070a1f1c3b694b4a18b15c438b87250d5e08642d2805d218a416c82983c120aa137c1dd549584422ba4a868b7d062a5252a86c7170e4a5434a9b54bf8e6a193c34d4d21822e3482738c0111ce1348600086992ab2558c18e8b7d217e0e8e18b8b4d04360714182872d0e3e1cac13881cd04da0e8c0c681911526052c69043a38cf61d041a28577070a1f143e387b50f020ba4a5f82a116a60d0c093812f026604ac1bb8a9316ea00b4a3c8b67074619942d55563aab25332aadd09d057a411aaacc6992ac655625a7c311060e2d3a703d0a91c0e421aaacd5592232182caad831109ce554aabcc32d1ca555de0a58098aaeb4ac4415557380ce4ad69f392b504e555c63688830aacf55c430b9566aae342a430c909aaadf158437955638d32558a20cc41900d20ee2ab1c1172232544410d81cd0c16546c68086131df642141e1907b0b4a0e7485595630ca62e02680d0a91a023bf2aadcbf1089a556cab3c6132131556e5f8844d2135556682e861320b51f763ee855ea6d700c477850d7909a21543d887c905da05841c2483b866602149f346999076435c2d3871f0e2e1c9434c86af16fa0c44aac91a08d3320ec00090d70b4e4dac5be9309042a0c5c5a6867b0d32556c506469996fa0c141a28a0d0e8206541c287c5109e1a64785845516f1556e057955b1f013c2e38f87171e1520ee41d90d72acd55ae3e48384aacf169c39287170d5e1c7caa983112342194c3278b81273a550241dc0011076435c9849567060a185430b83452232182c14e8a03062e27fc33d829d2ad61a7c0b1819910a6282c3f784dd272e281aab6c07f04e555ae1c287c5109e0a74a0286a10d3e282c329867917021354503556982e6054c2f78272aacf558c98455658752131aab1c31d2aa5435e41d85a70b5200041a287170e4a184c86b86af16fa558c18895650c261d041888a0d050e06545a183850c161f1c5ae876d2ace194c5b384e317e252d2ab3d1771e8201bca8d83c12301559630983cf22ee194c5b384e316f206641e89404aac7169c39287170d5e2df42e48ae89e17194c3278b671e162dfaab0c5330de5435e000883b2612184c18e8b7d062e2d3433d90d6aabf2de4aaec1992809435e3a08613060a0d145068195070a1f1442790d6a96b027c05850d7aab61a6a41dc0011076435c8cf85a724aa0af416a9153203202fc38f871702aa0ddc92c84af0de5435e86b93090b4e4954a5a955b8e3e1c5caacc6530c9e2d9c9ce8b7ea1af4c242d392550e3e1c5c18e95530ca6193c5c095452a812e0614e8a049077) (q (ReplayFast.packedGroup 6 0x1c947be8b4d061619ec329869a82d305a42738e84a5cb49dc9724e8582d2570430587252aa63df49ad867b0e7a170c74283112a9e214c404829d22261374503511381ce55926dec84f2226190ca46416982d236f2500c1cd00d5243e183958682d3000430486052bf2182c300844d04ca5684ae08725053a0664acb8825104220143dd87e92b5605a426f890e82d33a140e583192bf60bf4a1b83b5140e0a8431a82a704460ea49cb9211140245e40b482cf064956ae13295a10332565c412884f0e86570439295530b8656ac7be935aabf7072c18c923eabf30a745a255d5868e2802487ca0313fe4f5c5034905921e24442c64903920624142c655c18c021a62adfc7ef272d56ae185954eaa6f147c27d51138cfa039c38f8725100a1ed48895509a7d62dc2a79d085078641ea889c4c528a2113c15086408d4318cc336469d8d421c0434e50358de219aa5a2c8851106163209ed4f32a6d00065a28291027a000430093cf2ba92d1609e80010c024f3c59c4b41941e0a1c5a24b399682282a147d113206904f600094330002180459c813d051e57028ecc9071c0d04f659c827d052206643a3813d000217fc30087170be21c94adf8a1714460c7435786430cbe198c26f8355144a28648ec8a1b0a2620941d4945b100a54a438395aa96730004300950903321d1c09e80010bfe180438b85f10e4a56fc59c8287141e280c18e80a10d5e197c33184df14222814afc8a0696731c5c2f88725168a2ce44fe831d013e1abc32f866309be2d1c59d8b3d2bf3144c1d49528aa130794a8495c0aba70d141ac8b5706ae2a5c6689486827b04f413e95d2abef02b40c555d3800204f4a1983112bee1c7c38b82872aba0d141ab95d2abef0c441438a1106b2557209ec13d000250ccafac3112b3104f600086010bfe2ce44fe8439027a17fc3008b3913fa10e4188871f0e2e55741a283570df214fc544413d8622066409e9404892f195406a8496abe7194c3278b18abe310c450155ef904a208c42788450d361c1c99153a3a7461562af6c083048157ae14092db15cd57a6281817909a5444e12a9112abcf02849f5c0e727d5219636f8865027d444e889824921354fae1d4867d27d557961ac92daabc707fc0f38f08abc346348bc83c122d9577e1ac9568abbb1064483821aa9df53bc90183c523c5576eaed909903ce4352aedc1ff03e6408aaecc20b03e207f481355d78b52169c90255d584fa287aae9d47d13a95746094852b0a01573e29693b6ab9b0a1c59c55cb850e2d1a5a0c287168157265c282a31719571e1828220ab8b1cfc2af42e78f620b9a193c023003a02b2173c7bb05ce099c19355c3aa1256fcae0c28d050227f2adfd50913d209f44f55509852e0a44a8440f981f20c0aadec1fd1f2950be1b190308dc750bc37155bba67e3e341e48d7cab73039c26254978a2e4fa41b19496ab6f55b49f3536da6da1572ac0c4432b0156d60e58218ab63550c5065581886e280a9b2d2e327254cfe99f93652b6242aa9b4d369213a3e3c16490469afb35f4ac055b380be109aad8c2c905ba412aad7c3bf20f556b639c851327254fae9f58414ab5705b4ab255a9a1024262ad3c51706be4b6aad2d5632231568e83183c120c1568621e8b410c162d6e2198b5aab3f53bc8fa5081a10241d2acdd07b03fa3d6a77bd59b041607fc77b559d8a0213ec096932cab3742640fe8f70ab330d54aae53a18e8e4e8492b55978e86157a9b2d33f1f293e369b28f8cab2b145c8e8558786ae5572abfc16d082955ceab19119217d41ce1e783c920e555c677b9075079e4262000c579000155a6218955caaaf00ec1cd5555866e062aa93c0c70315533636d86d723394a2e1ab92da9c1f15e42bb8e0e875b16d41d6527d826604ac23d523f81f20c02907c43d141544b61e68f7ea22b045c10c50218c9a1a82785cf73247e0f249074e85853a280a51ecf7f24020f0c90f479f86d61be23b3c5d10bd20e8e41c8843251a1e5494581b280031a6400081af0aee1c7c39587170e4a0e8cab1860b0ece045c0378e850f3e11340cf81011e151e7e2bb80010d320e8c89687672ac6094c12a824900de3a1401e860b0aea1c5c3cf829117e2067c2b2851f0a5e137499d847514c2293c51e85ef08a244523b3d563049209540d79021049209540d78767043609b488b83d11e3544b614983a28f3f00f4396872b238a444c03f826f10261e7a810c3ff043609b45aad1171e360f3c8824767a22609b410d43a38be20e8c0368b55141a0a1c0ca8b430c162d7404f843501621d9c3b587e9104e10541d48b7109ba528c5bc4b5587461a6400081af0aee1c7c39587170e4a4464305811700de2d54226819f02023a14785d2ad04313a1601e807d26be51c26c7d27d01612e062da8d8e96ab563c168810d1a410e8e34c8001035e2e04506828716860884506860b16ba10d404f85f1060a0e8c2268317063a2d345be87410cf63c2c26e869b16e2214c1d487ef08290e8e3058b5d086a0c745be8317169a15d41d1821b20422d4c1578b55054644b25c0c699000206bca6682212232182c1fa8401089a1c7c1828317063a4d6caa9873d0b8619ec27184dd0d3e2e0442988091d0a039c26384c50752113c22884fb16b1533634c8001035e088434c8001035e086c88c860b2a2215d4396872b0396) (ReplayFast.packedGroup 6 0x58ee1e08fb8ac73015c14f55278e5a1cac0619526ac6f085410883008fbb0214b1443d38fba0f4ab1ac741070958ce33686f2ac6312c43795419a38a184c8e14f73a832589cb144f719ee218643098f729ee33dc430b8f7eac5f18d4158557d8e8255f2b16c71f04be0cfcb14562b80ca2f9a5e2c6790cf62f12b14c5d90489589e01182b2ac4b16dc1da460d8ae21832b11c2c1225158868b38fb70592446ab0fc0f510d958761a3835706b22acaa10c1b70b550516a108144a063064c818561b817e4962306c5730c19586633d8bc2a1af435ca5f56178cca393a81bc359206d58560c8835726fe508409d542383220d5ca11937e95330d5c1a38a98ac130d5c1a38aaeac0b58141448aa586ae0d64552560586ae0d6456b530b8e5a1c7c395871726152f9e396871f0e561c5c5f35603a3fe49441e0921caaff170c7bd956ba4320f0c8fe530b8442086c18b8be69cff18d498547eb875210543f587e9100a208473f9564a96b145c94551098e5a1cac774c07d00f6062a0b1c16302d244243008ee8a85f27d421889eea677031c19782aca227018c1dc510982c6570a78dc679075255fc2634dbd85465142680cd010492095488b910907923c6a419c0850315058e419816905260a4453687252ac63df4516860b222600045a28a89263e19ec185874114861c5c2f884dd06aa29640b18dbd085e1f149bf933b13c5444e0b488332ac61c947be860b05220a4c5368a2d14861df4185960a82c74fac88981632ad6202a5f3d33d03c5285e0c9942e906705a400087250bfe18042fe85fb2c0a573426e83b510660c5c07695b105fe0a4413e9609142e286c2c683a9054e18d41aa83112302456ca5a83709067137430085fb0bfa17fc2f8829104fa580c3a08a132c12285c4438a1b0cf616342a580e7222636f4405880110661ee442682eb291a0a843218be7296a289435a95a1143a119c50c54b58c8652d2b09c42f2959581630085ff02d2573413e96050522285c1aa83112ad1582e2189598ac130a4444456058522287ab01c2910616284aaf8d2390782482aaf5c17b0685574e29284faab9b09f41488a22ab3f1494a5753658a2e4d947b053e78036029c9f3477d8522299a170c11d0ca60354170877d027555be02385eeaa13542412b824b21d95426872824d22c953be126902ea8df1c7c38b86f4a17f313c92b4b4585260a444534a8985260a444544537835606a40d6946e82d305a429b84e7167214dc54487250e2e0c7427286af02d22d1431a865926f25824b0595e5060e584a742c35728f12d165a290be9683139c5bc44198b6e106259ec43107523a142af453782d22d0429b84e3217e17fc29b84d90e4a2a240b4871f0e2e2ce4a778b3d062e36a407a93d1168a0c4493286352aba0d1437a8b569d0b51849ee4b3d82d23a1459e54ef887e57c278bc01f07713a165a28e852c252cf65038287167914de0b48537168129ce38f87172add14de0b48a73217e582c2ff865309ba14dc18894ee8a6f42fc5448a7302d217fcb05865309ba5424188872527a203d46d4819f02d2000438b844b0aca2d1493286352c0a14dc78b95eaaa130c1418b94ef8e82584c33d869b10a62024a7795cd050e444c59e54ef9406444c503537f83220d5c1c24b5fa9de567a539ca7302d22d02539c16916720c4454490bf2a12194c53995e52c062d7c39f81690e3e1c5cae983452c2619ec34d885310524dfc9bb5613966a0a1c4ff55d3a86655725afc5ff0bf605a438f8b5f2ba655a2b01d0bf0bfa17ec000872501da0c5c17f9603168a18d4afd56038cd6580c1539604951305a4ae14a73a17e54240b48001151229ca545c6430de92a2618886530e7e1c7c38b95e515122b6c5458a970cf61a6c429885510521f249bb92570a0a0d1437c4a89abca194c2fe85fb0e4a03b418b8da905fe56c407a8a8915b622e42c68f170c6a4994af5c36f22cd2a261bb866b152e0d5c8b34a7382d20c445398adb05022a2256dc515251529ce5398adb0a2a0d5caf5550982d2582a85fd50902d242faaf2c5132bc94a2e188928aac2306441af92fb189e5682b07c21908be087ab06c57d0b0618325a2c5fd0bf605a40008b452c1a0a1c47c560d8bfa17ec0b48001168a4d8c47dc28711f5582e59d828714095826ae58a10ac0f546c26955fb8a7e393a78bca8d068a17ec38f8f172bf60d5c45c55fb8e5a1c7c395872526c64adc0d581ad2bf52a361ab8347151958161b88b5722cd3c5e153833d1e2e0cfaaa2c71f0e2e5512afdd5fb0605580e48989150b19219628c8864ab571cd4ad5560183c6087aaffc1990abd56ae0c995aaabfb04741a792fcabf705e41a155f98cba1bcaaf7c46707ca13eaae0c5c32a9d56c60d481ad05f956ae1b185170c9e57bc9c955a58a924cdc35a8867901e219a34fc5c30d3d542630781692b49180e30386029d0b0664a8441698c1618040b480011212243498f95c10e4a3a147be8b4d09b22dc42728b7d2b56138c5bc55ab941a0654ad895098e8e0c2c2af8dbd10493a163008169141a542474255a18e6a193434d550982d25704305860116ba027c2f887251efa13745a68b7126b710d49f54e85ab8205a474286010c162de4ad88b5d141a027c2f887251efa137ca848b4c9d0b182c3008b792b6228345b38b7d032e1cfc2af8825109e))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac047840113b6046c3d78369061217fc52d8195050e2a7cae48b8d0f6e0b84b2947af8e3e1d041b993c5050e2a7c5d98ba70a22508a16fc717028a187c38f86b300ee058c0a28b910c1a28cc184867b0bfe1d0454d81af04ba1c7c2f88195050e5914b1a8b9517661f143e0854b0c9e531c3d782df171a0a8419e4a9b8e82298c5198a9b0c3e17fc2fe88ab04c601fcb14809513b604ac93b95dd02f600b4037806b038a0c2433d82872c8a435c5d94b9182c6051403b860d0c3e10bc2ff85f113c2287c5208a2b145e1d0433d937f0f8e1f043f793dd15460984455808f13b6591c08d961509b203545264aa38be21c5c2ff8a410a9620c430f83f50e3e2a8c3598a6a95471c7c2f894c70d6a28d452f8def0266140c03f962c9537228c143892c94c72294143892e94b7027c04e8b9494670a1c5c2460daca229a20a2c163012e01dc38b963f033e183421784dd2c9e138c2b2925b295a4c0c0a28441146505160a2966b121f186430b92548c1b01dcb1f890f0e2e138c38f94ad0a661114379960d0c1a19b2487c163012e243a522c64f0e6a065418894c91473313ca46490f80ee58fc92d890f09c60a7426e964f14670c4433c82872cb5279602380712615243e03b963f24b617c4b2b87410c9e138c33581450b86243a0a2c7412cae278cb028a4f062206449bf80d50a320512487d2411d821374200964f24aa494433c956129651eae921856124a514c629886f88ed30a743b4477b850e2eda3b4c287173909a65278289143101de0b180970ed209a4a19890f032e01dc39f855f104e20b43b587c913ca02c403682210f560c443bd49e58bfe027c04e8a9b06224dfa487c2690ed2058c04b890e93b70c5c2ff85fd0e5a1cac9c5821b00de03fcafb490f860a1c7c38b890f0c3e100437c83452ab9243e182877b832e0a1c552940484d31da4a1982688ebf3edc88d82c520a109a60b180970ed201dc0b182690c3e1d7c188877a8f571da40b1875f0c3d09a603b83110f5608643b485ff038a058c03b873f033217c413447ab8ed250cc0b18097060a1da403b81630ef6187c08b875f0f551dee0cc877a8f571cfc0cc85ff0be2086c0e282688ef7599ca0242698abe20b43e488210f564dfca0289d713b602841a282690446098a3b4c163012e1da421f807706221da40b189e51466065c03b873f0abe209c3b5882d0f92243c3bd87a7147201b4058809d26fe2a8251cc72527a2058c38f8717044209840db88af0df218d4256866c94670a743b4c163012e1da418880768ed327946da8717126601dc2aa871f146610f44f187692516141428a8a4f273a57e43018bf09467066403b873f0abe20b43e4964d033201dc39f855f105a1f24b3c49e580ee058c182831713ca1e9c487c097087e065c39f855f104a213caa785c3050e243c550477b832e1dea4f2c07702c6279404b8717062e28b433d83050e7e1c7c21e964d13c61da43e2928b109e1414519869a93cb058c04b807703320c5c51683050e7e157c41689e50f9259324f2c825109e5702457c71f0e2e098437a48ab8442086402e8be68f4f0a74b30477bac0a50123b4d659144101de0b1809700ed034e39280f527a202b4068d527005901de0b1925b2c5617fc2fe871f0e4a01dc30f842f07ea034c6da80d1032e2e5c551875f04420eac036806f007a4f4405896751ee61da4047840104c64b8401683451b5a031c280828717551d7e38f871704c21ace20086f88757088410c806f03c503466da81630c3e1c940688199145e03d46d493d107ea10bc2ff85fd0e5a1c7c39587170e4a0ee40478095080259d401692b7018e0a94065939d0a0228e46728a5114c6383452d40d3a4b601dc30f830501a2496c30f842f08021c5c38f86f9068a065ca0240d1885e561c4f2407782c6496cb1585ff0e3e59941828db500ee065c5cb943315462ee450b87390a2e033c3bd8d8f00da4d3c110826104ba0d041438b9080ef0c142aa82470e4a288c4f28a712c7a28bc0cc874706ae36a49e881c5286617fc52280a1115e22ac2f88a1727d254a43bd80d101a60b5441088231472525c3d587e925c22114153826928163d8436f93630ba201dc11586b30b1e1e9ca4e83ab0ebd599692d9665032e50cc5518bb927d220b4b3dc7c9299159962aa8a712c7a06643a394c90f8e20a4a19855cac575994458538b8e5a1cacb15938b03c52a8e1438aa29b1f363c2ae4bb9850e2ee23bfc77f016159e69bf96778512275ab3ad5b1011e02544365673819611eab38c5210de559be7a083c322ed59b6a56866a97130c1c5c44a2f862228bab2fd11309a50eb602b83ac945b597c516566b8c9e194c5295669832e1cfc21f8454accf0d641ab89e6accb0a1c49b56638512229ab30c287170d597e1448a12acbb0ec4035565b95422edcb088b9cacb3595c14495a713c5595e512828914dd59060c89640acab0d7cabe564facae595450d563fac9e58fab2bc2872cad593e14e964eacaf0a745d2563fac7e299ab2ac28914b1594e5d184d9173559461438bb0ac9f0a1c5d7525bac9e496c1438bb4ac9f496c536564da6fe278ab25c431148d59262e792baac8f29041d48a56ac8b590c1438aa4ac870d5c4f0564186ae55f2b1fc289143d58b6968962cabf31c7c38b95f8ac7b29a4538851713c957a638f87252bd1) (ReplayFast.packedGroup 6 0x1d6c0ab81550df11da69af8af5050e27da134c76904d157ce1da96252b9316ec3985119abe64462adbc30901a55526b379180a6bf0a7414489eaa49750d413c860b2c49049606e80d906fa4df40c5812527d948c62b985830d7a58ca8fcd4c5005a4df402e82789ecf525c9b88f66a2332c5c32a8b32a1b327e4597c29d165d079e0f381fb217940de0d4827a968b005c00f8072940301bc5004b43a4624944276924a951311441d49212947303b408c4a03888a10a248ad5c92009244e8fe848523f10676273962d012e02340498dbf033a1534501954902aa036407e8b4302c62a2451c891512262dfcb32911895132d1454490d92c8d28e6aa4810f01fa03640aa8a0309c613742738097011a024c6df854d206e28e286cd37d2ac528e60b1925b06b259141be94c5147221c4458937c968714d437d4a03ac5a139c04b808d012636fc0ce854d1686280c0bc817b02c6591c5068883110a4d7c88c4a039b7e025c273819d0a6a58b426e965b2c9a2d0c0ae83452c8a56dc86c8a02accb4df49af4b43812e58b4b2d829d168559862be866cacb7043c08694090441596640487ef1e35594e1ca8391080958aeb158424968758b427184dd09ce025c04680930a6a36fc0ce854d2c8a0a44143890d12122d0c93b935f02f605741a28a38aca318cc23a564d89c6025c6df8a4394860a741488b66aa9355246df809709ce59163a287412bab29b41488b7caa9355240ce8535068a0574093817b02f258b42738097011a024c6df854d02c6591caea829d050e2434484935f1685552627184dd09ce025c6df8a3921b2280cadb8a43949e0a4c5024a0389ba139c04b808d012636fc429885510121f241c28161140628345368a591152229cab1964324ee59145214a0389ba139c04b808d01260a4c4418885140e283c88c92772c86591450150d9a1b20a4caa455b7ab6e0a4c5038a0f06221a7e33c869eab6f29b452c83110ca6523251cc29d052206545b88b6716fa0c443298a3907094d7e1be948903164d7cadb5647968a2a24ab1927706fa09e40c5935f839a4d7ab22c19d0a9a11140559489289d525ea4b92029e2f160478b56438cf25592b1ec57d222558e6039805900be10aab16cdbf012e1a62b15c3bb00c61e8ab0cc05f00e50ca61b686fa85d71f143e087b50f760ca4175560d8a721beaaf1c71f0e261872af0c0ed0605577613b8074abb31d3c31155cf8b9e09546ae55c99fc20f047f655c1985230dc2888ad0a8fb2cb42888a80a21351f48844ba7abc22e9c8b983bf22fd21ae283886aa0531764814535d8b464d729eec5f927b903ce34380f2ab0f1afcae7523f8d1e48fa9b7c5bf26dd4cd61b59334a31b00e46e650b9a31a42e40f69056a04b07dc1019024aac342ec8cc81ed20b1553e4d689b908a2266aa94c05f2a3553c61df83cb237152ce2db841f120d527602e9196903320643e85497a496122480d530ba92e4c2c7cc5497890e124c7c854938b720772a3ec28105322eba3d4c5d50f52207a814c5b92051439e2e785d121cd502e26480cca80b2bf41858b2aa7e712341cd53c5879e0f0c91053a380f253c284fd09f1f26122c853539d8356069c1315039abb2578c81c538ba126207c81e50278b3e42aa784cfb91f92121c7e04f038b2e4952773d0271e063bec77381f71dd93c0e781820303d23c22781cf031e79409e9c5820d03ea0804813538ba716407c0fc905aa71708140f590bca6bb166c2ca90a8a68b165c2ce85a32401465e2dc81de9e0707b47814f799ef2124c24491969ef345dc245916e9eaf3d5c76b8edd090e3b927abcf57092612247bc4f579ebe122c7ab530b8912428283bd0771f16122c83f52b783264e8a884cb2905122bca86bc4e9201703bc2694f739fce0f347704e0d9c1a3d867a68f4307963d22706cdb107a20f3c8d44db1a92646ba068c1ad01a118fe31f96729b1f00dc76b4c4f9e1e093c7764ba7abc20f2c1e29168955f2e9c5498349155d2f5680584871fc92ee633c961885d319ec1744bab87ca109a5d3c35b06962d4a5cbc22d024e0d9c1a04b958d6a047c28884f28b6b16d4b1c4ab1972a0d341af8ab0972b2b641a58bd49723193c329828717412a8e0da8a9f80e208822f5c3410bd60cf254dc50d0c9e580a3c2c0e70f0a202c9eb4a5b8caa516a0c6c18d299128ce39f8db085cf1f043dd832905cd28b639f935d1add279620e80ac93b7138c07147dd8e5a1cac2ec82450fba020c0c548bdaa5e0ca60b383288ef70a743bd48ab8a4e1bca3dbc50525151ebe326851328b51e9e9a293228c1b0a1c45e42df989e1a720c6cc4f297d05161b6871f0e2e51f2069c7a7145901de03b809702c501de0a293cf028a17fc0c683171b6a1c9407a89e500ee298c069816305be0984170c11304410b7e0b1814500ee298c0c68725062e03d44f28db527a259d47b99363036e098a069c0ed062e4424069418d82c60b7c0c682611155063616f819f028a01dc3068171031a187c1fa85ff05c228cc33d83090f6e1d043d748ab822a22aa3d7c71f0be20a1cb228385172a2ecc3e0854b0f5e20c23dbc61f0e3e1c5c35947af8d6e1ad45c693f3174d0b860b182df033e051403b860d031a590c5158a2f2c6a1d0433d8aa30f810b7e0a2861f0896051430f83f500ee058c3068b9114660c2416f834504c2)) (q (ReplayFast.packedGroup 6 0x17943f28545085e382c36383931d1e1e8c361817b138e1afc2814e8f8bca10bc2368be917e62f6c2a28e8f088214a45354e8f8bca11b42ff8be917e610bc5ed85450a5230da705c42f17b615242a2852918452fce23386550f212fae21284270e3e50f25edc4fb09fa1c7ca23499382664f6a236cbe908ce1e442a2854b0a922f9426f865317e5119e5f485e50a9615242a28beb1c16119c5f28bdb17ea118c2938d2e88cf2fa42a4854508ce382c5f58be90bca1f942a284d9085e264c4ca8c0f0d861afc301846d1ca314a427d4e0b97d2151c2a48545182e13646014beb97d21e442a3854517d6382c60184d70c9e30aa705cbe917d61e442a585451c162f6c26b864f17e5382e21787e50bca2fa45f585451c161e8c212817b0726132436184fd0a4a264a705c5e517d61c7c70584632ba5382e2ff8be90a8a302c2208a4c9b1711b43014beb97d215242a2846797fa15242a28be9085e17942a58be50a8e305c3f2846714ae110460f85252892186a233c5490a8a269c2a58be50a8e305c4d4871f0c06119cae94be989ce13743c88be90a3e151c2a48c1b0a5e14cc5fd864d18392fa626e8d8b0bca10bc74784dd0f22152c2a48e0b0a9615245f4864d25862faa361c4250f4613241d7817b0d86140a363d5e908491b0e36186c70b1917962a585490bca4a541f283fb1ca22fa42a28be50f224b0c5f5864d1c1539462a485450a96139c5f24e0b89c62f5a2f2d29507ca0fec2f287e50f223ab472884dd1c1539462f284631ca23a7a705c54b0a8a382c5ed52c38e9a4b0a94ac3fb1b1613741fd8d8b0bca1f943c885470a8a13647058c02a513396c1df8e349ca317943c88e631d75382e756848d092238d4a6b8ce09b17151c2a48545085e305c6c58c190ea64eea6c5c5470a9221262208a54907f1c9420f84d28caf0f3464846218e9618822f2c6570bca1e446c583cb2d2e0f2c62186110b26150c1ed8e6b000e0f4436b883918e637ec95c803d02b6091c04c811302023ba232bc4030bcb39443c885e50cae12cc66d82d507a2379408b8c8a8caf39442f287e5074a0f4464545e587a21f943c885e508fe12441d28e0a8bcb1e442c98d8b0c221b547358e630fca33b440d881d107e21242f2856d0cae4a241fc8c7ea5130e9424d81171bc1394694487911b160f2c30885931c5e398c36a8e2b1cd638841e88c731aaa15f4b4a8e50a5134a243c88d8b07961f941e283d11c36395463c8e632d460e92944c3cb0fca0f141e88e1b18f212ac1d24d8b9b160f2c71d4eb5808e0262728c5470a9215142648e1507ca2fec2718c169c17535c6254d8b80921e443f283d12506325c2598ce70bab0b5408b8df087c7152c2a380790baa0f8a68ec2651acd1f963c88eb50fca3aec1e88c970b5234b416e810d19cd1f962d48d1d1a4e15d42b9858f073a0e841fc8e730b9e0f6c3f280070fee206c41c92891c16394474f84031d5a1b5467692950922091c1278ce11b164d1c9d48e529ca3151c2a486291cc63ae42308ead091602cca998ce09a3b163c1e283d10c220fe468e8e631ca2100c7374e5187b639ac3f287f70caa3ae26c2d68b18a1347630885a90ae6163c2b88d1d1b0a5a7c73586d508063942b4fcc7f1aaa391a735c5cf07b61f9c2f24e5199163954b4f8d4e9b0b18442178e6b1ca2173c1ed96a1000e10a441c92b90bca091c12786d5080633446c2568d87b65a3467656a38936394268ecc511a1a355468e56a1876a241c2648c86ad3f132474e569d8a9615242a28be518425a6e2ff95d8ad331084889528984b24a22b4bc3fb1c415a5624184911c56127c6614eb59d6a1e42b49c3db1d755a460868ce0ad1704346514ced8a8e15146764eb98a8e152431484589d6b3ad41e683cb1922043408b8ce105aa37aa75ac5711c6a0f141e88e1b18e6353c2648e2b0a8a043408b84df09b213746618dcf09161a546064ea9821a330a731c5470a9218a42418e631d721162731c5470a8a1b54241851a9a6301fc0164ced8daa146a64ec10d198d0f6e2a585470b9e0f6a3c8c7911c820f2c7604791993a5a2c67680431d8e5a442b8858f0b523b0469883c5006e398c02f8d4f09923aa475a87f704aa1e42b48cec70a96151c94183f908fe126c73d8ea90b9e0f6c42c968e9d6b5a3c24284031d691e463c881b303ca01cab47c5470a9202dc22d568d800e205ab45c10d19395a263a9929a993b32741e88ec0865314fc19443e18b9e0f8265dc5a319754a1e0279286ad0f1d0c2ae53bfa74e15c49df47a9834a1ea29d0c199274136de0208db6ad0b196432f8602a9e70dec3428730a4bb01a4b4351038d061aba87ed25d03c541ceb4282dd058e3eb2789d0fd22060f247894ef39de641cca7955bb822e043cadd56878b7e0ee2779cefb1de20f04779511988fe4462a34c33528d15a167c582c9208559feb3f8274ad0718e41575681ad02268c32989d0ad031954327899c8c6f18ec31b87308d0f1a1c398863b09a559fe0518242acfb112c31156798c6218bc3984365831e0d940a056758b4e19baaf7c6c32bdd59ce36083428dbb1ad428686dcacdf1d3c96546c5867e033436586c508e9516639c85130caa1adca2c8556accb1a0433f858cac9b0c6c4345647863a0862b22c6851ef94d7e3a1935eac5b1d24379535f832e110c2af4af58e46) (q (ReplayFast.packedGroup 6 0x118cacf4af58ea659f2192c11d06492b16096846909f912669c984990ffb1ff4411479f8d821d343cf49c7994a352c69948338ae215f4337430986a20c2211ec23d010620ca4d3cf791e1122f6392949d060121268d791a9078a469241fc4330be64faa407c1af20e645041628fea9007168c2cb91728feb165481347b18c2e1dca3c8c1ab206d1c3e34282fe8e174d8c30e470586f60df41518b348e03089c6d18701195638e41bc872d0e360dec1be8e330c3a184c5c782a3170d1c06380825d1a0a33fc67b8df88e031e3471c837906f60df46bb8cab049a2cdc59a870128ba1c2a380c7011bf20dec1be8b3506f22cdc66087050e170a8c6d147058e460de438d837b06fa33c46a08e291c7e0dc41b7848b0de614f459d470186fa0de459b87230e360d141a68323168e368c6a086f48dff17e4af346e380ea1b8c1e283d11cb91b8e74483ff1c621b8c3638c8c8dc701d41e08e368d8f0f3c03a46638e721b8a32dc12d01990c2618482a30cf61adc32d884d297d196e3d887bb1179195e28b819328b518c628688508a87143ca3c93c710a1119e38086ff08a21314279817d901e200a0b5c6630cb6163205cc42f017205ac23384e72cd905ae27180b8826304c436340b98a9215142a580b917ca136405c86310e0a05ac2338657120e15f40be80c517e105f605c86310e0a15142a58657120e15f4a94854917ca133c264816b0a8e2fb423385430e16199c35f85290e6205f494b470b817215142a5854909be2f92382c16b29c612c423346318a8a02e42a5816b0a922f94233863109b2137c33646318a8a152c2a48be50c6618bc80543eda8861b7a0b5c4670b4a15c405c87f5120e195a0b2cad108822782062c74f0e96199a05cc0c50172119c21786a7289a1bac98140c5818a0c440b580b90a8e15141f68165185a1d2c30b8c2882cb031438288550f920594a6443ed818a1c140b580b90a8e05942a2863107da30a2318c74b0c6230b2382c4670c861c3c382869a8c6359ec42a43ed818a170c75d416b8172151c2a4875309ba212460c40c5817205ac26e80c482d7151c2a48545182e1d4460d40c58172119c2a385450d4e30aa05cc545018a02e42338631095a1e44217929b1816119c28286430e1605ac0b285450a5614a455d8c0f06c60fb23c8c631018a02e423385470a8a12b46014631818a1e44318842f07ca2f6c2648bea8c6318c405c80c50a8a15245fe8547182e119c21783e517b612942024631818a15242a280b917fa151c2928c16818b031429784dd0172151c2a48eb317f5031621793ba817310bc05c93bb018a14cc05c45e586165842062c46708fe0314349866a87db510c98c40b9818a1a4c23f84670cd6151c2a285490172305c233842f0a52151c2a28549182e1afc23f83e52b3a18cc5ed40c5817211fc23386430e16151c2a1816b02ca1c142a485450bca305c4d489a71842031456280d50c620d144328c230d7e5a1432c865f0de2271cace950507da30f441f49c78d7e5a1432c865f0de24a5cace817d07da20fe96787308c6317942a480b90a8a031456280d5184211fc2338357197a18c4b0d93788c63151c2a28549182e2f0c9358d9f05462f3c296c1330d960cfa062c5e5017215242a2854308ce11fc2a38c171352269c610819b0a5a308c09480c5138e18c43378359107d18c62a485450c6a18c49bc833f17862f3c1a882a31b3d271e23f80b90bca15142a4854308ce151c60b89a9134e30840cd852d018a0d1441f866f0c6215142a485e50172151c93a8c16907f119c2a48545085e16944e3969d183e185c75184891c7503160cd85470a8a152460b81291842119c2a1842f0c6611e4996866f26f203142b9969d183e20fc365833f068652241b380ab2bd914b609486bf2d0a197cac38d650a5a0fb4a8292cf02ba1cc498883f915e9271e23385490a8a10bc2d2969d183e185c71d8ce71c2254140ac8ea309023ac241fc5490a8a2f3c5e182af054636ec3088dc08fcb538c20245e59d6602e42a385490bc902e605c84dd0f23151c2a28a5f08824a7461446578f22195c71a40b9817205ec9d784df08fe19ac233446d907234d205cc0b9085e1b0c05c846d0992119c21784df083e2f6c29493028f230f2c1e88c7288db10bc5d540b9885e02e43d184dd0bfe151c2a28790817302e4217883f08fe119c23687e509921fd23f2c4dd0fc920fe30383af08551fd694483cb078a386a3f2c5450a8e10bc077883f0c361e46614844114bd02e605c84670f2218cc31a85470a86151426e80ef107e59e41bd802f187e30f45e382e5021e31023c8c4670c66150c077883f2cf23114244848518860fdc62340b9885e10a43d185ff0a8e15143c88c2909b61f9423386330c6a189c05c47e58f22151c61785c900ee2c8a3c8c4670c6618d431386190173151c2a48e731b763a7c05c84610fea1f8cb49446d872a1694941801708d91b1e096802c8d870f943d145e589ce306a236c3e70b19119e2a3854517d211b42a48c1708ce1e4432984df1855140e21284270e4a0604269446d88da2fa42f287e50a9215145f98503072e1b0c3638c23138e362a363c46d0bca10bc363852917d51b1e2f2846d17d22fcc28186c30bfe15242a284c9183e110452b46c38a92151421787a3084a05ec26493af1845140e5f9846d17d2) (ReplayFast.packedGroup 6 0x240c148968a920716242bb85850afe240c747890491af009c2c28391072a0e5c28284bd01be235c4c9824327855a2e45292db062222c2b3dcb3d289a2252413c42f0862209c4c44b3d8bf22cf2b36c3152b4d579e9f595e72ca7170c22b53eb87260e5c33c867b27d559362a48547134925061c98397128233944bb53e987260e5c9f4561b8e7e0e4c1cb869b1ade516e33d945aac23170c4a748c187260e5c33c867b1181252e4d28ce5129557de200861eabe30c1ca6455e9936a264c4b255e78be617d44bf88e3125d5756497944d0512270aae9c961132626926c6c6b50e761b7a66cc03b0b4633646c642fd8d0a0bf23d4c2670f511dfe2ca86130f41050e0a1818f0efd1ef62d187bc83930ac417181c8ab8b4a8427d4c778066167463b81b2ab3f1ce49b2559391da0ea44745555862e0ac2aa9c5a30365550e2768d46aa671c7437a5507850e503c49d549d8c02187438a874b1efa2552477cc1b0c02238c1c98397131252744aa91f7136603bc477861ca93b1624015831728c3072ca1b9361045a0acaa2dc95519ca26caa26c447104f0e4c1ca8826a84b145c0c98739266e50949c9544987260e542ff844908493e367c6880f07824cfa9dac8d7276a237aa23c5211a5d510e2a285490a9625fc26e8976a7eb1c9413a48ef8e2a134a473c8e7132623ba9f5c94d19ca26a2965c42f25954fa64468ce511394f8e39f8556a3bf0e441c983972432477c2409214a7c357c48f753dba7b627143a189caa7b71cf439f89c2a7a7113420253b5a76a2722460c8c119ca23429e1c395072e515427d817b0e3e4a129dac50b137d41268539049057a4162697c395072e34ba9afd3d327d1235e46b85110a2e26d246bc8d70a1223527b3cf670a32145c4ca4f67919a144c46b48658ea64f8a3bcc44b2ca5192606a865510c9178e8e491cd090246ba2d9c589005615dc1c88019072e038c3368f6682830d4c08e86b70e6e17cc21d809f0a9614640a093c307da1de42f187bb0fd220c432493f5276a3a2c2d987a88a47148c9f546e186a61b82728c395072e1afc72852258a564faa471c60b11c547de1d4870327ad238e1c98395015610b23b5c76b052e0a04444476b91020a1c47144f1a7c24d7c278876b23ba0e441c9839728863dde8fb8f77244a4f6c24383c3242548961c88393244947de1c883932c0604341c88397287a47dc2458fe4a88716242bb866ea87b0e4c1cb941d0782484c2448ff0a83b49142449012a44b48741e191fea3bb1d2c480c6f90e3e18723b5c5890aee16142bf876b012e229414889028ed74fac283809711420a4448044f1a7c24d7c1ca839711ae13c4289850711be34bc46a44f1a7c2235c43e843f032e0e4c1ca83970ab220843b59225246a482c27888c9104f17fc212476ba6be47749f088d710fa065c21f8559104e1dac015801907260e5ca0e92130912038c7f8541d888e232404f88d7087e065c1e180b0a3bb4f8446b887d032e10fc2ac882107220e4c1ca839723ee47748f284f1088e2322278c8d70a8a0e4c1ca8397075210344688ce509be230446d90d70e7e19ec38e883109f613c446a54198e3a435aa03c48509023b5a9f0c75327c14fae0949454a7b70e441c991fd1eb24f1e1e491dc91f70e441c991ad236e0f0c7a5488591f6221413e888891f70a4447d535fa6be23329d7c393072a17c42f9842d12e54d7e44c8097052223fa9aec99b052a23fa98cc393072a027404f93188dfb02ac37e5347885e10129a2c94519ca263298cc9730dfa249297bce9125aa031c94b52538ae215f43854ded823a064c39f8ded104a2084411884f0f764b8496b813f05760b24a465151a02a45441649252a59f49cca2952c3852227d294ac31115d54a260cd9488a4eb111c92e434d869a1eba931d191213a0b2c8e3511ba4ba4316223861ea0ff50d4a298e14a0e71d3c9c4504b9fb241bc16e91d6a06f514ca8d8278a04f1d3c714861ca0172bdc14389f89ef3017c784c03d00e53a8e1438af29d1f0c4496d4e898622557272ec3011c7f16ec3478d4e9c7329e4543830914ed38de0c9850b26d938ce8048489246d310e08b81e783ce564c62143df880e0f7a718c4df1a9d38a62ff9528901f41cc4074e0bab4e274a6fcc87f050e23826e0cee92bed283e14b8a6e851b27e41468a0e85ef0bdcaaa4dbb941a550c5bc4da38ae6541a6cfcb0d08722ca26c5c9e3050e2a823d0cd350f42207a6bbc63308f535c69a2935d20fa164483d4d658cb2197c2c64d419a8218648624d41a3e2185c9004d31aa5651c2682d0d905320a5c5364cf7abaa0a4caa94cf1949e0a5c58a4cc1a4c65062005c24d001508a60d5805f072600f4698400b84ce1744a03800b045132f610a94d299570ef42bd83ee991b0a0414b8a18988f3e54160904a97fb160c5fe4c4585320a0414b8a209887079c80f81f320b5079e0ff81e69883180403b4c3f80fe098a61ec25d19a130be38a8d709843027c9cb946126bd15760c9850b0ab9307e0cb95c498371d2c9c44c1982d2187207cc68f01f1203e407907e97fb08c442f4bfb882e49725f9c1cb04f12fa68e8849323592f6e342964c87c31f9c1f045ed84a217b43d09312828304741a98140979f15cc2c1866e978f0a6414e89fa9787099c97b4bab8546446a5a3d5dd2cf12cd6a0e93d688c7)))) (q (q (ReplayFast.packedGroup 6 0x13d427984531312238c2fa445388a6174c28385f9104a213c43c838707220e4c2fb840d06920c2cb0d8651090e4aec8f046b188aa0d4c46f92250d61219e22a8353244a237a358c45506a6237c35887eb833a2722358c455137e255418680a11346141c2fc882d0f920c2c92b45f58bea24ea2fcc73f0fd6155a281c395072e1ac435c8d1b137d0d4e1a98455061a140c4e481930e7e02844d188f52726208c97095fc8beb17e42fa8989289a273a281c30d08aa0d4c43387410a05219e1ca83970d621ae4a9b89be8a070c3422a83530142268c47a882707260e541cb89051312238ca2684451d6624ec4e785032c9a26fc2fa886713652416186845506a602844d188f5104e24144e787790a3e26fc4888865127524462a585f9106a1efc488490588aa0d4c48288b49223214426e89b2920b152c186845506a6209c2f988350fde027c26e9397136523d64138393072a0e5c282850f0a2a26fc4e4945509f63acc3bc81790e3a1ac44c488b5139e134c2a585f308761cf44d9965910690d4e09b830d01420e4c1ca83970d6e1cd41a985051ece144428c8779132222c444c899b28aa13ec759817902f61c744b99319275e134c2a588352b7e26321a9c353061a1cd435b8455014223d445896810dbe218442783110d3523d605085890aee1154333830d06a6193409b832107220e5c47a88f786e64d4a47ac0a1026e24ba22ace5108a9149e24588f688ab0284293890508961154468c899053a266a433c86710a1115629388f511a214cc28780a10b1215dc336845491a324444828527061a0284299844b126e067446688d911a2170c1d491de926f13742934911920a149c4888445119306744644911920a23d4293830d01420e441c9891112e6143c299844b1306170cabf91fd021a50f2488c905088a149a486c45112ed2416477852691630c340508393072e22c247ac52711de0c3447a89b9014226442938533088a25ec2e191df075213744d248f58a4e112c477c391072a14cc20248078e4a134a293c5270e9602841c98397100e435a293c30d01420e4c1cb93db0a4e266c4e189b910d6141c4d68ce5129e23bc2ab8825109e19ec18592db0d360d241a58643121a0ca446c48ef87260e541cb842f0a061a7a293c527053a2282293c6b90a4e151c9ed830d0142265432995e691b71144adc4527a7b60a7429348b18cf219ec9a245278d72151c18680a107260e541cb889910d6141c44e93e90cf6149c418882127c610bc21b85031129149e2f985f5112a238c444449587260e5c33c867b12950c362938495138a0e541cb830d132639444b589d10e7222c429588db03260d4c08e93649163125418680a1072e0e541c9941909f50c36458830d122122c624a89c5014226744dd850726ee208c97088b113a2025c46d835f1b5922c62c485770b0a15fc36788b1052224144588495138a02841c9839721ae0a5c39288f511de541a497c02b0032038a47bc391072e47b42499236892b149c3bc85330a3e26ec26e89af0a4e36fc46d80a1133a274428c85890aee199c2259449130a0e441c9839708a24cdc40887ff092a23dc1d492170926476a47bc393072a0e5c7fd900108123fba24ac527089651244c280a1133a0e4c1cb80cf092a04341d49209079a3d8a293c8b1053a272a22ac39107260e5c7bb42e39eb23d941e08f7a814316142bb858905c615fc22a89050142138c4e286cf11620a7414b8287139623d4477893688ab0b8c186c29111610b8e18684d908aa2274050829711da0b8c3678287053a24a4a4e89ac861b1154271852709b202844a3867b113a0c34476829d268e26b2186c5c9061a59a2293c45509b226a222ac0a10a4e1d2c22a84e32712298a293c52709c611544e188a5089a238c145892e8a4f138c22a89c30a4e00841c8801907260e542e18f53241a01cc1d4897f11c622de03b84248a4f22dc0504455814222dc47b80a10a4e228422a887d0a164a2a47bc0a10a7223da22ac13708a923de0cb873f294220b43e483110e7e28b432186fb068a0e1245bc42f11ed1a7e218843d1305115639f95ff104a213c0cc867901420c444a8869f08aa190c2e48ded11b222dc9a3c74b1d1f310430e4ded87220e5c06f853d8a7a12f2697c34f0a1637b24a8c199062228b2293c5271a5d23de1c8839511af14e4202482787260e5c33c945a814302844e883110e8213644d9867907220e4c27189c903321facaae95ff145a11541ab882505b60b0c2e488df0f6a514447b80df12aa0c5cb1d8fba8fd7209c21e89ce8143235c26c84e312a21ce405087eb135e066459e93468fd7136433c8e8f0fd6518641687c927870d6418892569d1f10fc44e40a189b2138c4a885890aee19a4050864f1d1e214c41487eb217f10bc1c8839316bd1fae39c95fe8143235c26c84e312a21ce44d790bf278617e405087eaa787235c9a3c98511620a2ca2689caa17f10fc458495192a226a2747c311297d25464e28a451149240e1ca83971062531c35a95e891af235c26c84e312062544327873506b23a3c4718929125e42fca464e8f9d1e4fac4d4897f297e214c42a88090f92590c0b094c89d1f0d641c8839525b65574282934692a324dc4e288e32bbe2612481c58900560c141888937061e0c1c47a946112a1235e1ac88850b1215dc33484e311ae) (q (ReplayFast.packedGroup 6 0x5914531955d068a07141a695dd0e9e0884089826301421a141bd8021004e1614122833905ee2794398440f8b1200ac2bb801901c634a4a09866e8707028418d8393072e33941c183d786a602841c88393072e1394aa7917b22de0f048ca438381424de42c4802b072a0e5c1c143d386a60e4c1ca955d25b610bc34f850517d50e0e4c982b287030d4c1c88393072e45ec8b783c31e710d4e1a9838111020f4c14c88a887030d4c1eb88e328860e0c1c0830501420dfc1ca8397052e23a426f84e709ca10d404f959311da23c4475870323ee157c47288210d0a1fa420a870d0e12131c261816708a2039447343d381421d3c1a983d711c60e0c1c08881112a137c2738209040e227445283a925960f4a1a9c353070f139c050435387ae238c1c183810142103c5f88353053a260c26f9645070d0d4e4718bf10142225445288a909be5914acb889d06a62232207c3d7081b41cc05043d7814224cc1eb888909be139c4948a63087e528c41087e9289a248404f83a9082a17c4a6043d792660e0c1c080a1050e137c273889d2cf622921c3c94f13862cd44d64353a84e4f5a1a6c74f0d5d0c3638f86f685170f3c88341438f324c4a050c28b01420e4c1cb8387061a13a46728143069a025c22988fc861b091c09b828b02860d3418680a107220e5429f8405085e0d4c278836b2bea25921a9c28b0286009c2c2844d11c60d4c2624387870e21f4148828b02860d3446286c1014216242bb8393072e22e486b83690e2a10321c3c28b014213a4013801901320e1c2828393072e03bc269871d0e2a050c05085890aee0f5c206c66d0de90f5e1458143069a0c341b4928b12c90e1e1c9839701de134c38e8715028602842c485772c650a2e26e814311de0a2c1c38143288e0c340508397088a14cc2258973119225ec4c1850f0b8649121c3c28b0286511c050844512e624344bd428b8286511c1a680a1051614cc225954f033a0e1c4ae889927f64d721c3c30d0b8602842d9428b82860d34013801905160ea44b093fb0a661e7c04c428b872e0e4c2b092130286511c18680a10896067490a85c3133626e428788d882870d341868393072a0e5c0a1828b070e10344b789c9132626fc20789b308a20f5c22589cf0b860ea490a440f881a0e1c26e89c8881b050c1a6840d081e146427a8495081a103c0a18519033a235224ac30d0b1215dc05086670ba6050c326840d0a1a12543d5440d892a050c186864d0e6a0e1c145854b0b1215dc0508667069a0e4c1ca839712ca4fac4c989b50dba488c42d8903081a48ca24ac38702860d341ca8397081e1434af4840f0a0a050c28686d10a320c3432687350516152c1a6877909ea12544dc85f32ca513d61ca83971326148c4624457872a0e5c45089931121103e1ac85890aee028433385d302860c34326840f08ae137428186b509e9140e145834d07520e541cb95d289eb103c2c485770142199c2e98143061a193427a828b08ae103439a854b0dbe216c41881430ba616242bb80a10cce0c34015839100320e5c0ce80e31182491c06a85612011115e1c9921d0ac24842207c143061a193439a8387069a0e541cb896527d6264c4da86b50dbe218442783112b410e1e18685d302860e1c28985f8870f140c0a185d3069a0c341ca839712de264c4df850727c6209442783112c350a2e0a1830d070e19341458988870f0e1c20788e32baa103c1c381430ba60c3439f828b0a264f8c412884f289a115a145c8e31276513445a828b139d13161a68969123a0a2c4484457861a02841c9839721ae13a43398ce50d2e56841859610881f0e1c0a185d3069a0c341ca8397131225644bf89930a264f8c4bd882510422014427880d081e250433c8451098a059c9a8440f8cf60c2cad04387870e0f5e0a185d30b1215dc050866707220e4c7a98b5f021a149c48a4387828616242bb80a10cce0d341868395072e112c2228983131225642e1864d132625ec2b08b42828702840a1897311c6513449288990516266a0a1c5d301420e5431886510b1215dc33381432d0248a20a1c6b10ba60c3405089a30e6a0e5c1ca834d12ba264c4c886b50c6219442a388b110e616242bb8667070e0e4c1eb84570c961914413920909da482c29a88cd0fd617dc207882f0bea1f3444c839b06be00d40a147eb81420e5c1ca834d12ba264c4c886b50a8e0c3439a88b1106a20243f78f1b0fd5209e05083a90fd713744c644578726484420683c108ad1ac605083950c6219442c485770cce0e441c9850326511946050844b11a118c605089a3072e0e541a6895d1326264418685d3132a14242fcd46127c517d632586452655174e05096810b1215dc0508667217d140e050968089eb0e549148561245913ce360836926ad115633d830b0d35114e2c4802b05624cd21a9c24128250d361a9819d06990d4e229830d01420d4c466864d0b1215dc22a8667064200ac1c88019072e038c1a888f6869b13d4229830d01420d34279830912890d3618684530d6e06641a644f588a60c342798309129905f646d817d0c6113ce1c9839719ca0284274445386a6115418680a107260e5c4d188df08a633944d9819d139221ac91289be88a711541a988df0fd61ac422a895506a6237c281830d104e02844d185450e7e219c4df81210a0e17e4410880d1062) (ReplayFast.packedGroup 6 0x6e69c281b888cf007c1439663003d0bf63a6940085370a1c00f427d862e0bea09fc13f02df09f400f4141868e0c1c5d5413fa73a007c1438882824306b40d4831905f900967cb82bb2099007e09f8025003e0484233844c824304fc2608121028213d421c8467114d0486260813f024206b40d481ab298a4ba413987250e3e229c0bd8537068605bc149888282df222c0b783072ab905be04b816e8243130414d813f0a060a7419081a70356119c4798535068a098c0904535aaba149e1828db48a0704fc14e81ad035206aca6292e904e61c7caf5896689eb00940d481ab25d22602260c01f027e119c4e0829d1145119e0d481ab25d10a6e09f81a903564ba414d4437ace60dba14dc13f004a0a6c21b8141114e10e44c04437834e06a4aed429b803e270414d88a28283007c09f8025086e05044514437803e04fc0128443087625f20bed04720ae0aec7c7416f911e0d2c43d4141886e224a090c9090692259a012c0ab0c161e4200fc19d027e53140d581a904e605ec38f94530b1600a4012858709c6007c1f7851f09fe1374996401f827e53140d4945303564ba4139809b0e4a14dc271818102f61c7c2c58029003e0484280847b09ea050444988a7111620fc44d4141827e531438b81ab035209cc0b981210aca007ca29871f02f6242c280809b0e4a14dc27181ad068617c40a0854902de063c0be893f12e2255c4bc867d01ce047428786b908ce4c820bec58b005211ec9ad89491286143c544416f918e4d6c45f4141827e53140d49453035609cc27181210e3e05ec00f81810b1600a4280847b09ea04fc0d481ab25d20a744d54121827e53140d4945303564ba413981730e4a14dc27181ad02f61c7c1a181810b1600a400f81a7004a005c28285612772147c23d84f50a06149c04c824704c60d14090898b1362257c43a88cf028226aa090c13f298a06a40d592e904e61c9429b84e3035a05ec38f83430be204844b184c111850486123854b027e53140d481ab25d209cc04d87250a6e138c2f8812111ba27344a989bd031e04740b7867d01ce1ae430a93208243152c09f94c50e4a14dc0d581a904e6026c2f892e90d6e05f44c789991196250c0908737031e512a0bec13f298a1c9429b81a903564ba40be887711a626dc0a0c18f028105f6428817d0242205445f87832971149e459888b111e227c44b817d1135140e4c3893f12e225d44ab817d12f1130649e895b12ce25b433e87372b4905be0c7816f1342150c4de416f823a063c2a586b70e6e1b84431885b0fde05bc41884c11d1505f633e817c89eb1c94b034217a9de41ba09fc13f11f20a44443413f834e06ac1318887027e0a5c470413f89ea221c09f89390e964a7448f809f012e22ec281891b023a0d140c881a7035210d429387c70f021db409d80b101aa01b44918217063a138c49a8e891259149e29384f5068a495c9e7892c827f025c367893911760dcc09f83871255140e0d681ab06d24d9a09fc1910a061f0c42287c70f021f143da852706be06a408f85110d6a148c991813f126a0b245ed84df122e5144493452783520c44183893517b6245a27ac4f51261148e2888d8c8a070d640d681a925f60c141839361122d13d614e888689e3138c33644c785a641221c3c133070d13161d487e9100210543869564892b0a941a14457899250d2229c33f06761774668440f8d461a9c398440d9c7e21a21ebc48f0912464a1e9c60111790e5e34085c0872b05cc0bd815d01220dc21c9c04300e50e4628785190a2a30b21c3c1ad03561b2c1a14383988a1da21a9c35906ae2b02050ccf1053a0a644f84027804e3d0c1e491ae804f0f0c1e08f4c80330064207835307220e4c08b8ba68033028427380190c1e1134471893280430f248b44019870e0e0c0508019004e00842bf831d081a58021c1c0270142253c45484df09ce26b44e191f7070624ca1c3c0a1072a0e5c08b84df09ce0e1c1eb89c313260f4c1a38968870f0284273811706a60e441c98ba7081a298c21780a109ca137c01383530e8e0664aae855f104a20141c3888d113a22641a3867d11b6115a1c3c287004e246449491f7070e17fc4904387a982028200cc027070e00842bf81e10aee006422981c103cd114e08b8027070e00842bf81e108a5103e1c883931ea50e1e01388e51102028426f838711da23c48fb840f11d1114e2bb8019038240e2207c8e30ed50e0e47189828703097ca3443399e660f0479e42f787860f3c8bf402b989e3cfa013c383004e008400c807305ee02845ed802726f6180427284e70e9e1a1418d937901da07141bd83530b1200ac1c8839326724d3439882b32542103c5e883310a824ed4aa48fc305b623ea17bc0a109ca00ac00c80e301420c6c086838117b6009c9bd860111c61394273868526f207141c9839719ca0d4c2c4802b0aee0e4400c82b303820bdc207954908a6121c19c445386a626544b9960b11fd103e2c485772bba2f44337433986a60e441c991691e62414c0fe959285ef04dc015836729ca13c2013c0a109ca4de418d86850b1200ac0138585003259141a682f7021a038c20782212cea09040a294c085ef0d4c1c9839101420c6c5d3842f0d0a03b4b22888509ce298caae82f72c6e4ce41ab860d10f90bde1a983930722028418d8ba7085e1a149bc8bdb09ce))) (q (ReplayFast.packedGroup 6 0xbac1b088a3090a06142a685510e4e153c1488a6b14ae0dac16881b1146a27d49488a2b062e0bfc70c8de29147226c44e8361068a15342a785530a0e0b4451f955c913b0bac445889d11360bac1b0854d113e22861a282d1058a495c3e087bb25ae0a44529836b14612276175854d113a227e1488a4c913b0bac2a7850910f5226e44d856e9117153c43dc29114951b4644d86d1092212142478eab29fa390a368ccef0906123466b94fd19890bae44d82eb10f6143436885050e561c8438c854d012e282c5bd888b053a2de43798e4519ae123c71683ff0c41226e0aa836090f71b442a6854f012e2dca368c2eb06c2144c28386d10aa2153c60e836d16d91b46175850706c20d14368836d0a9e154c5ac95690a9e154c5ac874703321c9c183830f16962b947be8b3d167d1b4617585070a26153c04b8b7685d7153c175809716c51ae60cc867903190bae43d82eb012e2daa175c54d06c221ec44d8345031215441b5836d16a22d8435c81990e8e0bac5a48a05053a0a1c5b38b3b052e1b44570489b96ca0db4607487b8a9a142404b8b6486c3153c04b887f06c221ec447889796d614245b1488f8a26141c5bb487b82fe14140bb815d10fe223c1b08ac706aa387c2a785531c0a380c1ff83f51bfa3804709848109da324c5ec8c0919ea1b546d08e17017e49ac335831b285a0ea46ff4361911e025c2a6854f112e222c1b08e0307fe0fd46fe887b1c01222e2a685510a9e2dbc5b9845116c90d8643f889706c2222a44bc88f10fe14140bb817f02ba387c04b854d1c0a3a0c44d83ff07ea38b45d686db16f6303c12c848d1a3e5024755488f90fe14140bb817f02ba387c04b854d0872223c702889b112e2d941b08c0e913715342a78b7306c230b244bc54d0aa61434449cbf5086a29aa447c87f087215342a8854f0aa6223c5f6948f17c9223e43f84390a9a223c21a8a4c911f10e4445854d0a9e154c2868a3e911715342a8854f184630b42288c0e8873154c44585070a122f8421c8a529117153c2a9888308722f4a441ca4b0a26299243fc5050e421c6437c487b89da120460142eb8cfa0c1c15182eb070919a67008daf02aa0b1466646499a2613b468f45df9d8632922c5d38d1b7914be2a8854f1c3e3004b2889c68a4f006c03944c7858e33f2233c46719de32941638cb288cf352c6e382c51a650a261448a9880ab014c02a84a88863164c2cb8d3287db38b46008da6870f19f4adc4029850e0a5c5794017802e007c13285de802f005c2938387003e06b40d381a90052099c80f90c1058e42c21c3c017035a069c1c3810f022e35f21c3c1a7035201b410d429b835a06a418b9360850719e4abe412185ba3ea2014c1ad034e06ac870902d058e43ba00bc467002e04fc1a285ff05360a0c0148121115a10bc74440298506007c014828110fd0a0e1c3802905050e1e00b85ff027e162c2bc86690dda187214dc01702de007c14388a282df1124b4440298052069c0d4821a8243162c2bc86210cd1005e14d8017012e05ba00bc87b0322220c459873b1126005c09f834507da04841c3889f0d6a047c32488970a5e10c21f6c87b0322220c4598121070e227c35a8511023e1cec09f8345035a069ca1183ed060a190c2634883802e224c44184318862228a441d613002d0b9e65087e71a8d04861b9813e802f007c1438121002e04fc1a2801f10f6224c45181930e8e3a2459e88ad09be226a0b7c16f1105048600b801f050e05bc09f801f035a06a4451888305020d9c1b6887f111e22cc35b82e7111603e4090889b115a193c4a842e7827e0d1400f830705460b9c92b401788ce4ef400b45df850237e200bc19d002d0a0e00f8265050637e200bc5790b16005c27386688053069c0d496471689005e0d681a7002e112c9b440178052005c4ed406780ce544a044c0890bbe090244cc19b02b92256054802c8f5f065c3d74891885249721c9c05f0725223621d958c91131c9438b86ae910f083c79281c0910b096c94345b78b6e57220c6c3110319006600c8d6491030064929487d8032515a43cc01917f905ae00c816a8e1700643854131803204c243bc01923f121d600c941490e70064b32412580320492436c01927bd21ae00c968481a3006406846038032180a433c019296d1d8e00c876290c70064a41486180324fb242fc01928e9216e00c92d890af006498f485180324c7241fc019265d20d600c8856905f00649b148278032217a406c01925f11fd600c92de8fd7006493c47ab803249da3cfc01924f500b600c802c8b1b00642c6479980320df4a9592e528e11e4636a85668f071dcc2b391eb0daa47923bcc1932b3d148e1af85228ed7120466c476986d24ffa39bc02f168d1c0e35f88aa8def00ec65d46e1814e28022a1c58b0a850e8e12783a289eb162c27a44958256125236fc03b2aa51b763a395fe8da318045f945a38b461fd2358c211277d1a7e29295ee870301fc1c046518172333a325c0b91c49191605c8c828c6302e4746461581723a1a306c0b91aad17e605c8ddc8bef02e46c145f58172345a2e9c0b91d2516ce05c8e688b1302e4740458781723a622c2c0b91c9915fe00c8265003e4df22bbc19326d9158618896408a871a24b0f4537aa7e420229ac73520410e8e2ce83a28a0718cc6ca44f58d1221b2260c1911d09) (q (ReplayFast.packedGroup 6 0x6c43bb87ce8a5f02d429782d10a5e02d4445856f05a6043464f452f91160144634852f021a15ba297c1b100a214bc28280cf0eae12f46008d9a8a5f1924028872b0e320ffc6ef861b0a5d1926324856f0eef0b4405a4649896606c205ac051030a05dc32484a302321ddca7080510eee192405a8dd107b20dfc6fe47778c9206fc05a80510eee374416a8e428eef227ca6d87771139227e02894db1baa01d41ff83c51bbd2276732807507fe0f1474d477785aa06fa324c0b50c92342205ac88b00ea02d401c81bf0eed02d603a888b016a1dde62994db0782343a05ac07519ba06fc251807503620e640288505038a02d425e8c01269a536c3ab83c11b551d5e02882bb059237da05ac0510e4e061418081bf00ea16540d8847f07361f5c3bb888b016a04e43ab889b07820aec63494db1ba9226e1ec8da08eaf169c0288727030a0c040d381b10e5615440bf85530c6a0ac41578015003a070c1db85c10b1a08d4a5584e5071502d606b80b3016a02dc3ab962f1b65222e445856f00ea01440d884b311360f3c6e8489b8362222c2b784b3037e01d444d82d3079e342244dc88b0ade06c4259889b087201d244dc4b50361222e0bb818500da0144067811890ff21fc01c8035189921fe662803118e921ee1278ca090ab215443d8cb9059632fa43dc2d105ae372a42accfd194a0b34681478785a633e2363c2bd057234ca1b0c0972ae50a5612a81fd18ed09de98283ee80a3045c02881c500ea12a413b83c900a2071425483ff078a321213bc051038a01d469f84a8839333cc62983c31a11014608b805106c2314c14a81b109621b1c684405180ea0a540d884b110aa0a5413b81ed06c206c42a685510e4e153c2a9849d0d56045c16280511c5a1e1c63a863507920f4470e82d7076e2f8c00e8e23056213b46d48b211d122c92028c59704ee07b42d681b108fe15442a983c12aae0f3c3e68c7b18c61e5c1db863500a200740e44855852a06c43e7c4b50add1ece2848a7e8f0f34241628da68eb315442a78daf1c3239b2334c5510a9e370c70c8ea48c931cac38c854d0aa60ffc68c861b17e10a563d98361052910c608b821a852b10c43248075052a15342a9844c852b15342a98bf10529192603a85050e421c642a6854f0f660ffc379852f1a323a5412a86130daa2dfc61b8c31012e142c56b452f8a9a154c5f8443180ea10c4699852f1c861ecc2a6855307fe2fc474d452f83fe06c423f95570fae1e5436f82551d9110e61e78e4286c30d8410a84390946062439582790a5e192439381850362141425e8c01060601d439087190cd210bc379861d0eb20f3c30987870daa390a3c3c5510aa6309c5fc8bb70dfe2f2a3acc3cf1c791b4673e8d970c26093413387a08cd3128c0d88505097a14142a8854f0aa610146c380810b0611f400e8cab1ea5192625181b10a0a12f460081bf193e0b24631452f80ea1ecc29745cb8a9a154c5f88c848a5f141439087190a9a154c1ff86f317e23a6c74a86d52a1d13be4f389df0a12278221cc3d906c205dc282817f0946057403a821503621c8425886ab08720cfc43f961d18de0f3c6fe44398a0a1c8438c86f91cfd0d860d885050e42061438c872706c2169c0e09309002a0e1c35583031cfe529c748436183621c9c0c284a306c20c0c1c3c4e5063d0d860d885050aa2153c70c930d09790bae2ca803907350a5675e8e2683630a54aee81c50e4e061417586ab0872169ca3d83030c920d842e583050c8606c439581890a9a15442a7855304f21d0422a885310aa20243e4937f15762adc55a8ab9153a0664073838709de53aa21cc29505d6045caee81c500ea14bc10d843885d70a54aee81c50e4e06141808649060e0baa324c361036215342a78aa91776142c5de42eb85d6374403a8649079e31a2324c07505d63744a6d8647878237522e5c361036215342a78c0688730d840d8854d0a9e10e2297c1c519d207e4629443994fa2c4c2858b1086c30a5421c85a506c212146af443986c212042428295030a1c9c662810f1ba257740df81c51a120c0493582b91b4d0d8614a8e4505d638b42478cd7021a1b1c64442eba9da0a5614a85050e421c64379429583620bac14a8eea85d715342a7839105d6141c2868ad485d7153c2a68391159e144c5644295836215342a782951bea2aea14ac54d0a9e145c2888c02836306c414a82eb1cfa1b44282872b0e421c643798e7900ea187436a861318250bae14a81b111360bac1b0850501260bac1238d870ae64a0414a87190e421bcc1fa86d11a3210e4297436185ba356c1278ec8852b06c444d8e45052a12142478e6d07f238b214ac36111360bac14a852f111622841b083d90362344c1fa83f91a3234241e580748a5f0bac2a6889e852b0d841ec81b105d6091c1a286cf179e361c6898e79049e3604abc866883630bac0d888a3052a2274445429583620d8429781b111460f5417582950c92222a14ac1b111460bac2a7829509da21ea14ac50506c24c4403a85ad270207942c787190e421bcca9c81b111460e3444d82eb1d563a9471686d50b9e4a8c4cf8a530f9e1f543c387590c8e0a542e5452f8aa2153c23a946b0a5d228e44d8361090a1b4472283d91a3d22760d883d506c239141ec864883630bac2a6854f113a06c4289850d0522297a0d8c89b113a) (ReplayFast.packedGroup 6 0x173612e8e5e8b9712c465344b9897253922dbc5b70b9640442468fe28b9712042418fea8b6f2f5480b45af810a062a033c26d2c51003e00780668b5b003c2db440f801e103a2b7c00f2d05154e00787988aa3003c6e0454f801e4a222a6c00f1a4908f6007823c8a5f003c34344c7801e4bb2092c00f024912ee0078ee8896f003c31b44ad801e59e2254c00f2be5129e00790fc8947003c9cc4467801e53ca221c00f2a6110e60078bd087fb003c31c43ed801e52221dec00f10b50e86007948a872f003c956438f801e21c213fc00f10950896007933c8393003c42e41bf801e20320d8c00f0c49069600792928343003c398418b801e062a0c4c00f00ce0ee20c2c35f274105fe962877282ef110c5854159823e38da05ac315156101d612e928680ab09746688573260d014612e9308801f003c02886e302b6015202bc4ab194d015602b800f02b2128c2b781a7044a0144371872b0e421534393854f00aa11fc2a086cf02ee06141fb85a9250e3a842e08075074a091c12d872f0b5a17840d1858d0c4e02d424585930cd21d641c69648816b01d405a8c9f079239920bbc159094602d411285510a9e05dc6e38e1926a905de0ac84a30ade0894245849307d901560bb817f00ea12a40ac9287031238f405a8159250e390c11283ed0c520e3c03a85930b5a0144371805507f635ec711824d0f51062602b815900ea128cac2928710fe014437183cf1932184c02a83fb18ba32041268dcc82ff003c130815882ef01d42d7817f0e561c6430d83c90b95056602b810f00a21b8c0ac817700ea0f1468c83c107fa34220bbc15900ae01d408b83c902ed05fe08b805682b306240bf94db00ea05dc0c283cf02b1061602886e30aa2154c0c2418980a21b8c2a885531a1e536c03a8c53079e34240c2cd93095615c4724417f816a332416e8e6482ef02d464f82dd1899056605a8e4305ba331205ac00f00ae014463886e2801f003c02886e3095a003ca6e8056801f003c05a8d331c2e0b5c0ac8cee816b02d40078d0305ba06c20acc10f00ad02d600782d905b60722007c00f00ae128c11280510dc61c840bb817f016a371c6d0833f197a318c03a83cf1b4e34dc1fe861f1b86184cb0440b580ea1c840bf80550682003c02b80510dc602d410a8cbd00824e9c443858f1d921cbc1fd86d0816b1c840bf80550682003c02886e3080601d405a8439193d02d602b87270c6a169c7488b8b055e00546d481c0801f06fc16d80551aea06940074055808e015c395818904ba4a049848573041e09e461e400f8a9e154425180b51c3206fc16d8e05016e18a41c780750b2616b40ac8789030a31bc0188055079e003c6fe807907f238020c2c057037e0b6c03a8215261a4e9c6fe857107821c446ff41598ba2384a05ac2251b420b6c659405780ae06146fb80b51b960b6416d8396816b015c05a8159262233f20acc057030a37dc03a85930b5a153c2a882251b3638646f18629071e014437181a102b2374424383fb1be6555c1de8dd882b3014420186e2816b061402b8df7044a366c02886e304fe33f42d582dd074232e405f8159016909fe6f9857300ea16b42a785511c32378c314838f037e16a46e892a30f9a09fc6b9825b065a4a9c0118242877b129c3e6418580ae08946cd80510dc606142a887270aa618d403a95dd038a0c0493582b1003a119c42a86f1096e15c42d283bd0c8e374225bc63500a21b8c256866e88cf015c1128d9b0c6a1c9c0c295dd038a0c041588015055e06b42d3928103820f6439585510e4e154c233858d043e38542e044678e4205fca18422580ae089416082bf1cc20e5e0df8cfc844b015c11282c9072e372c70b80510dc612b4a6e4397844a0e5c02b82c91bee0b141ec8cfc872f089406782a100a21b8c1cb8c7108cd0e5e1cb821527010e5e11280510dc631c403a82c9193e4c442d48438844b06c42b780510dc63a5c02b84a3021e131c6fb41c980ae177a0d8c0571b96043c65f405780ae1cac0c48075037e0b5416681b12bba1cbc2548e170392096c94283c90d62327a0e4d2870782390a0d8c057037e0b540d882cd1c2e098438c81c50e56062413c861d2ae506c602b81bf05760b342d381c5060a014437184ad0362226c02886e3095a169c39381850602069c395872102fe18d4b3a82b1055e1bc400a83412502070411a8019043e536c1cb41b180a21b8c81a866d0c6a368202bc0510dc6015c11281b1096e02fc25d8d33059e340c0ac84af021a038c02681c8897708940d884b7017e015c16982cb1cea385c02886e302b212bc08680e3193e01341e18e42896f1b1c3c38dc6844b577402bc057060a215402886e303621bc42a6854f095a056c2a041b1836234cc16a8ca483630b441698cee80af0c143938185038a0c0438c80570d5e014443786e2816b12dc0714057860a0144371926b1d2e2fbc67c82b71a0501460d8852f0962014432481b108fe02d403a852f2bba07b425d82c51b36033c0d785970a9e154470c8de3016e21543938185038a0c0431a82af065a35cc1c78037111631a40d08dd12aae536c3e687d71baa1e5c3ca8057170206cc112800e897719240288727030a14bcaee81c5060201d405a8597034216b40d8847f0aa215bc25d950524d637446f18d9b0712555c3b5862d0f9a17346ec46498a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216e76b83c91fb91a367e1919d0916464a2a9c68d0d121632147c1310a0105c62a9817106fa0194123803d2aee237c10c887702a6139c147885a8bb7176c0d0487784ca007c03282471a62000442b88890cb20dda2a9c24702c605c4132801f00ca00f4698952b10ee054c00e88df043206742a9828f8efa02ac135951f089a0a3a46fc11702e3088418e8171043608841be8065048e058ca9588df0296236c135854c91bf0df4032824701320dbc02488db11b209ac1998837286905c60b9817104420df42a6477d85261df246ec2c5224d236e9c2925d1a0123667798255119923562b98e528d530c740b146a58d4a1aa40d048d3889a2d7a468d05320b60f0482a48c584ca007c1358237114523064078d7d079e4cfa455d05320b2123c7c34893819a15fa34ac17b030215fca0592ea871f30f42b992e68497000413c406580ca091c125930884db22ac1368f45077e3d0a136c3c7079a469212bc4470771092e0328247260e397c2b9800104da33441c795090c8e092c46095cd0d2a475c12690fa8497092c12b90908c8f5304ab9438f848e0194983857304da334494382151126092c12b8b5484db191c1238065260e0004a958571250e0e3c108945304f2241c1368848871f091c0329307000254ac0238099250e15c432388c506fa04fc10f8893004e0734135838f07752316107821528a609e488980268c8f095c1238065260e0004a95928711a2191c108827904da0dfc4624647848e019498380012a56011c04c88d10ae24a1c09f821f119a073492e83bb0156191a468c24700ca4c1c0008571250e083c10a945304f2444c46648c7810602b245cc3cb22b122ce38d872d0c39224e45c88b311260f3c46348cf98d61c02424c84929e2470c1e091b4919b28f4aa88f5d07823da2145cf13119a0a2c78a48cd87820f0c78c48939126474a464c8c91e9a23347a448c9919246e41e391c291932324466c3c507a23d12465d1631e5e0f448ae487390e61aba45ac0fd0212062a013c027116a4692464c3c92369231e12690f6918b467c8ba83cb231d230687b824d23a522e67a7824d1e2122ce878824d236122a603e8098913f55b4a38489d91125302448c6850d5d222e3a5861d0002058c4178659111108a624691d4842f1d2437a4065848e222c114821700fe2244032889d04ae0ffc830945320da227c1e0826d20c654a413c489d848e222c114821700fe22441ff80652a96381c136805f206d09b60bd88a928e101961238891042e0ffc03f822911160df409f826b04da019445c889d20de418401c88b31dde0f0c831845717f649748349065080e122441587cd000e540ca8b489d84ae08a41238891042e0ffc445826d04d604fcaa5803d00ba044c2a94891842e01fc445824711822274448945328e20674461c61f17e122fe00e88769123222c46082291122095c83683cb078a22fa448d0a907960f1483e8891210d2306114906704ae426a44ec229113922fe830889120c5227645f8257113a41b245fcefd21360f4485448bd82f605cc0ae48bb8e3a1c4c35748a1aae2228477883d120f522861e583cd1df5085e11488a1042d22e61148f9704ae3e22032c07f00ca50fa452c7871f1d094e26c94348453222c452945304a609548e9824921f201fc12388b907fe46c41e083cf23763d3ca94822928e209e409188a9880222a245cd1d3238a187c1e283d117e246ec7a784dd20fd22461fc8890916700f402e94710336154a452c25504a6092487c888b04d6474c03f837d027e091c45283ff23620f041e791bb1e9e01a4a1a803d28e20e3e43a88b280cb01fc1c7814f00ca0ef2452c25504a6092487c888b04d6474c03f813f048e47141e283d123763d3c92e88a5289d22d68dc83cf1e8922ce0cd88369163459c16e8fb685570aac2c648ad83fe07f47a648aba36a3d241e191a8915300f40b9857f114f03640ae48a5807a51c4451c7ab0a9d222e44588a3114a095c45383ff2a95229e44588a504ae42a44518efd07a2426a452c88b20da228c77788a507fe0f3c83048a5911641b444e88a39116228c12582572076091c668857b2ae6187c22383ff23b1228e445824720de09348178cd10af641b4ab9861f088e0ffc48395a29143092c12b903a913f41b41e78eee8223044407f84ba913b419c1e88eee9137474c7a783ff11270f3c8d8488b911609541248253048e43e48e98cd10af60ffc8d882472ae60f3c7a7844707fe241c8d883c12375222e12388878c3e55ca43fc2ef1acd21c616a907090df08940f1485d8226216e080818a90ab21d40c5484b817e00b2406c0592b651f5e309923a8f9f1fd437947a9826213fa3ccc2752ae51e2607480cc8f0f0b4416a909c8f0b0a0450f4777a58a1e423acc6170f211d5e011887c8e630a1c578472f94aa295c52e850927410ff61fe82b08e57176c1f745ed8ba217b2314c893087e592a1c6c5cf071a166431492bd0ee51c9e3148b828e434b549d48e188e3304bc01647118e220b4415c8fb08e233efc16291208dc704bc36ec12b00591b46a178435087e2c2a078c0f101991b1e21e86dc8d6305cc9f2468786f603b40c54669a88a4e22324d53b0679191e1be80ef0336049441b811900e221d231cc237025e4fdc942463783fa07fc7c0462d8a961e12312c57f04f5177e03280610315) (ReplayFast.packedGroup 6 0x549c15649358a7224ce3a586f892633bcc42d82d7004d24be000874f183124b619882ae92570cc4263462382d2188a494c34b18c9249e3a586210e3e1be2492c3c51ed5248e1ac8357152d07d64918f4d03ea4322491c20d03ee3c12490c493091646aa21bc43706ed247eb0b891e91b352bc23c88d883bb07140ee8225805e089248fd5f9105d2476238936f294a0ed230dc61b2536548a48dc50d16e524668d78f4303f2430a098c13109f9245ea4c8a7c87fb0d0409583fd0679244679d9199040a4162346c4910d19243628a8513150d198e28b86628d171a2c2e0447388e64a5a484c3790315241609f80190de9240e26f962491ff2a141858a768a0f141c56748fda9c21aba47dc4b10cd5199e2b8857d0ccd1776043813107dd0d6e785835b243e0f447b4435b878a0f1c7bf434986b60d22297c5dd034113e68d88f4f079e474a23dc0ed06f61a3c672852f034203240bc84d909a613e423d435d96020c2c599434986920d7455948a5863a08823c3c8a50f0e0b4c80448f991f20af416a8fb091f3402415d914e91ef154c9e848e9833a0dda46dc32d055e160c72941638bc216320b0d4730a2e142456540658e3a23a2000c00102c2091cae1400180020584032824711b6187c459806f007a0404089844702c523d695f928091e74e0c357868503c523a62f0855291b31b2cac145378a6e56a4ad7908482c755dc2a84001848e236c00b861f00021d2c30e81630bfa17ec00c824d8802393a000c8db00ca091c46c824d0e9e18740009310849b236446d861f02c2091cae188e9043e4a1c4799275049923ce12388f291d3058446d824702c61874ae1871311b2187c0328371250e23d4324824d088e0c5c47448f5848e2364479c06502c233442b9931091b3058412388db2b86187c10d844724ba0ffc46c48f1a55250d225bc4b726590fa61f487a291df008c05648eb895a19b42b8869091d323a49408011002a4fbc1dc48e98ae215d475783b891cf004400d94292501236e0b095628ddf089425345e58cf61792374c6e90ddd0dd66b0817306e91cceace847486eb57b42bd84a682c305841ba87330c02092c78443758e660dd49748375270a0584123925d11b64c0412648dd8aa6068245fc71d06620bfa441c37d04ea4a1403086a8907701840f0424b8036092a409d05f207e0b247c343758e664e243a5861f0c0205841be8065048e01fc1ba8813110620ea409c813007a128a41dc24700ca1ccc9c4807f0ea6187c217860102c20d149c08de7107609e481c86b125860c14aae4883a8ee0ffc9c0861f00ca091c22388d907720edc92e857b2af203e241dc1610e6601949c0861f07fe49cc46c4757a0ba23747e34733848e058434c472f89925892354c22503c11a560c9818f13e9095617a81a08493123c2db41718b6e124c923416182e2306c0b8816125d2072c0e793850c02091c30f94c10d2a1aa46b583ff24ba09241488a2e84932344124825521d91a560b88161272a4ba403080a304ca007c032824706ee2184358820f11b505860b88c1b02c1092e00888be82c3092c0b8860104ca007c03282470d2a0104108821520e621f4a2992991076008c04d818128d24a1c1b892812782169c30f9389257e1ccc3a98291085e01941238377068a28bc0ad83f50a02058234ac24b00ca091c1bb837100e2231488a462da27e0b147f4424b82e2306c125433393ba289c5258a3b1492064408f862c84970ccc0b88065048e41cc1bb837104961d5c10f424b80ca0f64032824706ee05c4107929927121d4c30f945301360c141b892870e2a3df4399842f068a4c440ad83f50ae24ea4889829102c3092caae8a6b148229a45158a4d0c9e19ec26c8455031a1cbc42681610989092e23f824b14d629a454d8a5e8c0b29441858a26866705c460d8221043609ac1be8065048e0dc4199854c866b294c5288a27061228c2125d2db1106141c2848a5282e3091c0b8824b0d521a54132801f00ca0cd410f81cf039a239c47492850e3e000444488570c0a18d4a9e48e98d62028c132801f10c1239e1238163250a05cc0518065008e4c440aa8e0e849b0a2c12688cc8d530104108827500024a0234ac24702e2092c0328377066a087c0e78605250a028c75a460584ca007c0b1860508d300644444335848e05c4125820f0d5209d2149d0191fd20f3c771424b82e2019412388ef11d60cd4477824702e24a1c132801f00ca0dc4149832d046e0ccc473821f0082092c03792810f5600b413788610ae2033434a88e908d1239e47781710eaf011c462433591de091c0b88065041e0c5c18e883b0eae058c13c8181014e066c132801f024a0dc419a8237065a0df40239311005a15c40ce80cd0eaa068426588e691df091cab7817091db12743154757848e01941b5804704ca007c940857300021d5c12148eb86d6235646a931084970104108824b2501227e25b877d87424cb2377c6ef034111a6a2982470efa290c2718469089a3a9c202477d848e514c3be819d113d1df63be844d17e2144c9f043758666052c1ba48e982b634c2149c291052629ba473c02301d251a406681a1096e1a42472c8e5091e12448bb48e5a2e2124c8ce48e3891a3f0a470cc0d182a145c55f48df95b2144c56948778b5a0ee242dc85b1fce3b841e18ff290b7216c1e783c11db1)) (q (ReplayFast.packedGroup 6 0x4732114c229235d238e48b8b128c7737bc31f833d067618ec93e48ab97d23f523bccad50a1a2b220fcceff215607e4815443983ae10e2279c30f252910e6076812526710d76430933881bf080410690a2816b02d406f84692981037e3bc835d01be025c1b940df816a22ac2ff890311c6037a1aec0b50ef20d7423484f30d4610e21aec779016a2f6c00b835d06ce049c51888ab0e3e399c444435d8ef2087c1bc80df016a1d3c9c484df09ca23fc455871f0bfe222425489011de60b4442d810901fa4b041ae8ca89203096cb3a9391269e4c5a47fc0b509be1d3c1bc80df11561c7c2ff84a911c70dfc01348aba98202d2445c2d50b8920dea4b9371201a121c7f34779925e02d22e2d50d278a478c1e4920283eb0a1c53a40df816a1d3c30e85ff1206008205ac0b5012e037c00b888a81bf087c52e80b503ea037c06c8ca9043e553477385c511c51cbe1888307178107d605a94cf03364d3c358883703e90c2e28c8a80816b57dc05a810901fa0c2c3a593892bc622cc30e92c70bfe12d492c92c106bb02f42a8430b843e52c4434927106ba187c10f844b12be4ba4ac4830b00410d7610f80b5019e3b9c30f94b1085e21a4225872f06ba23fc50b94048e5f187c4a0821f08963b9c010830b25d2097c1168a5e861726e480540b5928257dc05a874b06160984480430b843e29744a080b50e964e24a67821f2bee005c307861f2bc652c430e86f9258e09fc2fe85ff07ea097c4dd895100424224455872f21ce0a5479d94071e7102d6a67934f1282087c52b895f04c2187caf194b1068221a452f80b506ba23fcb0e830b023a009c3bc8a552809297eb0e88e294af087c52b8a5da96221a49384a579dce533c358821f0c3e4a64af1900b004226e452ac4dd0ea6112425449b9874e10bc4728ea3088e307c41087e913720a1cad38af89283250402288a9287e01ec52a4941843e250252ac8b31169293603d88b494931d1c0ac46978e7e1a5a520ca4105aa0af47d54a419fb60aec89a4a3f807200d476a49418d622502500c00f0316020c01641f58336005c6df8a0109d102d605a81f48aa7154c4344a3daaea159a518c0910116289e3d593388b5f020c2d74a05802a551a500c0df10a204624f2c0fd13b712eca1f4339817e131a17bc9dd14961444529402180420bdc19c4927889614cc49343bf877e3b62395c6810e55274623f932d134d273e373840e88d3005c2fd85fd08d117161aa85c4939b10040ae49cba99a468c36c919a93930f3c7eb48e3a2c645641e78f2e81ef03dc47149c7aaba27d2472c9f51c1627ea471c0a92cb91e364728fb911c63f22297c78d0a5e394a010d17300423cc24e2c2c92239270e2e88cd293831b041b749bf85860b6c7d449bd8a2230aa3d9c5170f6526ee32e86650b1926e653d93dd14e926de7a082dd1da526d6300897293670a1c57b49b18c0221f23bbc59d0eee06ca4d6c01d135911c692e84709343268489049af80022b740a08ade8603154c1804471a47e0ed423885bb06011cae34183ba8103020439549ad803604d42ef49ab806a00e476949a9a75218fa4d2c0c30569268e16c915c934346441639056933f144452f48b1916241424cec72528d9141e1c885130a0d266e162912a9333450c89c83c1229926568a682c5213126469859076931f11e42db498d92da41b24c5c1530296062a032c72500c926262b8938e929300b4061c0c31291252e2fe85c092831a6494c95c28b6f25042db84911295261e3a8874d0cd526167e2905b058a44924c1d3a925a92426b178635018e030c48482ae93031d2435745db8c6a19ba2ebc16b00321502181c5d70bb50aa6154830292ff1caca91846692fb0efc7f9497b8cbe06fa3eec427084a52040b981810fb921ce3a4887291bb0dec46e4979a59e520219bc3372a320ad2446c05f121505deac88d9f2b2222340bb497790ae09e24bad15b22c60f048ac4973a8ee1d8a4b8c55310d925be18a8c3483734dbc2df81b892db25b416b82bf1f6525b689882c51fad25ae8218f8b058241824b4d08f22920b147fe4761903e1d846a34967a96221b20b0c55502c1125e28c84968eff00043bf4125833604924b2c3551519248e1aa892291b7097c46d48d584be23521bac26b06e921ee2ce887a88ab1d0422a487da98a21f24b1c001183121e62b9887892c300046ae4863802e218a413c017104d2536025894c925b18f4496495f84ba55ba4aec19325e90e3e12e838e8c73028c31c46f780021bda370c0eb0dc11b16196857504b615ccb138242844b0714112412b82561b1214fc001053d1e862cd87a092b70d44a2c4169800205a24accae1052e28124abc2d705b23f224aac0ad031508d6095823482c7005c0b14951991a25424a9c787297925464f8828715dd149e8b68fbf09264642009c0130a4d253e17f95b10fd5253664d8ce29297121412491fa90db56c443648b99172458a11ac13f046a0d024a4c0c70315251e8b1820b1e5d0c2e57d830b160903ce15680f3055d0aae5d98b8517620c245c64235846a0aac19f494583aa086a4a1c25d262a59d20b1c82f02c52506923817126e616da49fc1fd214524f67b791ef079e48e2440cdb50e9622cca588881113a09fc00c493b905e06822dac2670b6924e63a7888085bf193c16f93c28c4700043a78622926f) (q (ReplayFast.packedGroup 6 0x5160a2835913f505163a5861d06ae05144e9456f890232ba2a7c1a105e215ba041c0fd01ba03640cd81ab0a9e006c04181250e31153e12182410afe153a607cac90df9303600a801d00e5301e02c80ac8d1713243454a01978213445004255a8a6182c12a4b83a1062e0a3d6c7ad041607cc782491da6de2472600cf5123660f3c8ea4bfd8a7e1bea5fac33f29f52fce2e7899a97df401492082dd21312fb620186fa95c32b8483043c7878e2fae1e883c51ec90f1e90c83c71ef524965f583d112492fae91083c71f012cd67ba924107924842245cb3509152b3e56785c497d3236c56b477d897a132439044cd899a1df20d8c4ed05cd05260a481b097cb083c98445ad8b5a0eea2c9c59d0b252f8e41b820b1ead2f8645d821697bf1b0410b4bd98ba2266a5ead61d004d2f4e16782b722811a762e1869c97a33efc8b6848923112f2e49180269793035442d4bc7a25a48025e2d15f22ce121c8ac4bc1835201a40164bbd91d606824e0d17107ae3f0a38cc0fd0356069445a87190479129e0e2802f14724d3c25349118de6270437d40df81be24425ddc5712cc12eb63658bac8aef14542bb4bada87652ba583c635160d2e3616491d4970b087ca1a802697073dfc0f890dc96ef0f0c7f6499b8b3232524c6c99b20c125b608782208e230c1c1888bc889ef50d410d4443888621a20bec71102f908fe11f857b292909de4b68c471319021e064808709ee09da58dcb772ac12c2e26c8e1495fb12cc08c4a2ba3323cec1e4917c927f28ac49f45938b2642a42cc90aa8b27165c2c9859121591bfe5798b1b15fa1bfc5854b819f023b8416e8efa810b062c061808496ef428c0f490da959b2a3c5664b73830203340524b6fa36644ac1648fca96db1ce42af4b3f850e2cfa55bcab72b352d5e0e59452968705a4ab9837d03412cb69ea8d531add2b4e00b802d15a60262588c07b0159277e242916e8c9b09a43bd864d24b524362a285490a962f92292c52507d50c2e486830b165924fe49f8f7a8d9b1b34207450d8a1a277a3d6cf4d03e2432236ec33b0f5a1b7250dc28114352b660ff820b1d95231e13588c683ef07dc84c40df81be3dec1018ef894a341ac89782b922c110ee5ef8a5108763042569c875019929564388ce324c124ae4958e5e801707cc0054977a8fe21c219bc6fd168502160428336920b005c4bb42498e2624120b8c1710a0a0922239c35516ad04b609684729287018458849398c0e29521bac17b06e921e62c089388bb3005c43c426f8bb209ba425c1ad109523ae38a88ea925709844a142df86220b7a2dac0010b69241638f892a8ef31d244824171873205c2124c3990491141e6ac85070ef12b365bd8b730a222a424dec9bd15a62b642848acc96d755045bf4b5b9b7656045ad49bd937a145c2858c3296c70a744ea4b6182d21e625acca0b053a2de2583c2b1055e031c9934a418d220e5a137c26f2bd9255e18b8a38916351dc0eb872510d921c64588a4112ae21c47c44957859e0b347cc48b19162255c82f82db1f0d268e4d19263059e0b4c8334a5f94be2c1c1a78a8696ab193468249a3a4c6268c82b4a4185a20b2c1698fda8c4b2904b1044438e4a1892025c04b08852d4606182ac830f061c39687a296973f5483582dd23a126a64d492d4966b2cd4248848320012d260cf80c294c749cc37e8a62968f24b499d86ee815310a49b780a8968b029430187a29477293c2198a3a96871094213806117cd2cee99f936907a235f2507cbc7141e2cc2245cb35246a122c8014b35a01248dc242923c962309ac0ed4b0189da298257dc1cd0ec52bde00a8cfb0afa3452578d61d10912a762488a9c92fb46dc8e683c12359245e1e5897c8b47245c2d192ee95cb02942154ae19f960b748d943e9805a02941f44adf9fce0b1489e4a01810a280256bc05b1acd2b568f2922b0782481a567c2dd10b529de1e08f22923b03e448e4a5d94ba29dc1e583cd1f012b2e32a877b8ef6595a02dd38500b52b2692580a701560eda563c827279a2aea554cfe1200a0f3c76d405b955249742b8805a8fbb53d43ee4abf957e224a031c08300c602b2560ce39150924dea7f856f04e224da184c30914d1243648688e2957f209c2358abb8afe09ca4dec9bd18712ae60e6802c946b07cc1058f0c91c3064c2af48df91c2237c28a8519187128ae10581ff1df10c265358a2b061228d2477d2c1088623bc0714ab7841607fc7784a7198760a745384ab5806a00e47654ab384360c646b3490192022c524a4c1c5005e06ac13581cd045e2522558c21b062e359a53cc34714f10a2614496088153109c21280a9232d2556264847885e7177c179895495534e1492e88272c7a09ca1a9c3532c3a18ec2db4a9d891a3f2a54dcfdb091e46ca54cc1cb04352a360f1831903bd224e139817b0302224a154d3f505512a2631b8eff041642aa540c57f25090aa6413827303020aa42bf4a7f879e3bfa52fc36314bd29ee7c081eb21bd081610281ed1e1929de7af83d12405298e9b781db292601842164a5f86a229e244ac43f087a27da052c0a511292976a4f9240861b1c5c1864a57abc20c7a33ecbc5179219f46124a55875e1a2a518c2d705b23faa50bca5306be27724dcd45d0ce218f4a434941957a11044ee49178b464bc2480c29d13e123fe7a591ad079e) (ReplayFast.packedGroup 6 0x69407e8045017e25343ef85750562055c097883f0175069607e8045017e09743ef85750562055c22180ba81fb12bc130939102ae097407e88bb09be139419e8ca701761bbc564802681fb03f44cc8109097612bc130939102ae097400b8045019e02ec68286dd0dde081c38a88b5034a09cc942811b028e00b40eb946f24e21d04b0a8ac08e2b4e442bf930d0182036c050831117891b7636e80a7108d1bbe130815701764e4412e80450dde2aec13a80d928de5872377c2612722025cb0e87df2c1a1c542b892c1292112be6db815704ba01146068abb0175055e086861f07fe12bc087815729624f4412e80b50dde01849ca93868ddf07842b887de895f06dc30f810f02ae09741308017012e023c1ff83f50802111c25786ef10be01bc0ea821e8ddf098412e8157021e025c30f83ff0802111caf1833d12665874a5893d11332011425c81051b6e4ba447744b9843e2b5c01344afabc60cf449994b127a226640228163095e12e407192c10cd602f43a79073021a042437744b9ac3a217c26c806f170912beaf194b124fe19020abc10f04c202fc4cc8045021a03f408484bb012e392c25a84b3016a2f0401085c5059e009a05dc10f017609840228383095e025c72584b5096613640ab44af808a01bc144c08f109502ee04b8999017601ec03e88b481770e0c0db825d04c2011405d83f5051212d4b06877b2c0a043c00b84af09ca2cf2144c10d07fe011412e8261002e266496081090dba012c477841b0512009a05dd50b0706098405d92c1021a043c26c84b502af5834b028b848177055c1c181b7002e011401680bb017a101400b8999021e0424086855107ce23dc5bd838282af0e0c0db825d002e011420183fb02ae12e40118401021e04342578b7b843e359c7a944af80ca253a0abc40302ae09741308017008a12bc96086dd08022dec087926917a22f4cb04861722e92f468ac912b057a46ca5bdc38316f64de418e84e701a649a4b1f810d087a0f3421f8a372c120a8c78f4b7b84d2496c3298c27021e04349348b7b2c120adc30b91a296f70f347a84b3da4b630943279166939722cc1be8382933322cc1be8383021e043401781c5043d246e459838291f31ca45a1488f805e071410c46239396459c8b086d522c90916a7c82448aa7223c48d8b7a88a71634198c1d30aa509be56494808257109413784268107005c0cd808310a20fb2041c0970256020c055957282b7024c569412b81062cf4b4d4083812e2cf431180830256025c59e84e509be139c5f88a4302b6122c23c88f91372114c293415b97ee066c04181270256057404b8b3d02b626e4358415b89ce2fc426f83791c2a045c48a8ba702d20aec16a899916be0cc4207412b82b604aa229c4e508a526e618e869888a7329c35894e112a504ae041809308a615fc0c084e509be04ac23c80a7076e100c04b8b3d09ce19c4b378bf114862f4448a82cd109119c608b8f5288a7020c0468097180e1ac418e95c2810703740938379116a03642bf8017014a055407e819b012e1544229806117b626e4338858301052cf60938379002e30ac59e8c2b088e066c09389cd181e0d9cab94c0f98560fd426f8c0e9857139c2268097125d2cf606c80dd1679299e3719326928f0a645334847a83e211a103c9470412081c7a64bf78b4a2fda612d5b724b5308e615914f22aa308c1e88f2c9847308c61291551856453c1e583c52282451c88a83928def1674000817f0ded30ae8aa8c2b07fe4502615cc2518460f3c1e08f2d228e44547bc4c25a2aa30ac8ab9155184a451c61c83c5229d30e61ff8c3a984b30ec61283f92296308c827915503fe000495c88391872210a61dcc23209e45540ff85970002450436f878f255e1dcc1e0914b228e45541e58bfb229d30e6003879524ba4b242038008986b01747844c3380ba01ca4f2c10913c930c634289809847309c1308c27250e4504023931122aa308c7968dc507960f048a79147257e55dc20d885c98474a1c6114c27a26a309c1bf9128985b0ffc30f4c2b8c26455a613d155022e3cb41e783d1228230961ff914e984745541e79140983f13941d285711c6130762e885cf221d276e0aa810701f6276a53fc5d112c118de2e281e50c6e28d49b7805b03ca014251aca35282d18de31b8ab714fe42aa60cc74b0d3103e618f8ce525aa03e260ac6bf081d26fe4df96231f912ef606c94a88e2b1c54a994a3194622b825b6c6590e152d8e37d86f91776169c3fa46ef8dde154408180b4899b13340c5481990320e6a59ec0a511692c6e45d86f2952f0e8c43d4a958d5651ea549d561204a2c6a548c19d089929ce2ba85712a29275696894af28c9191e0b4864692f7071401781a912f511a62348a9116c62a4c3a981692cf90bb617681c528a511a62aa846913aa065c5398a9716da20b43e48b6315262a5c49793c3152929ce5b18a930e96258a471c7cd073511a62348a908e3319ac3738bbc88d310fc4ea430b8616238a0a2c46913e6051426f89f8828b0c449e789f50c3e10bc4e39599028a27a2234c61f089611a44fc89f50e7e29cc4fd874b0c3a4e242ff871913d529ce4fa84690d7227e2234c74f0c3a4e244f5846913f6139c4fa87390bfe1c664f78199167911a63a7861d0bf621e430f842f2bc6005c234877900320c141a28a73138d)))) (q (q (ReplayFast.packedGroup 6 0x536426c89e3146e2984697964e85cb0df41bd80d3044e1c8c38d8175060a0c7492d867b0e5a1594b1f82e5033212c4379818d0ef51cb61be925b044e329c113842f06f60df4069867b0e461c6c271963f033228ccb18877a8e0b4c34113470185ca12ac11342e5994e089e38287011332089c3ad82e5022e1cb413083cf119e317c1608c488e5b1cb438d861d0e4623e2172c7230e5a1c6c394899f13321d6c113872d0e360dec1be82610c3a034c4f2802f1b920b946ce470593321c147048cdf044e0b046dc49e586fe32d41608d9893b701bc038802c933f18745a14705800200bc1bc837d044e36e44cc8cff0eb6362413082670e0a2cda4c3c633093d25ce26495208f4b3f547e984810f79109e05284268d431294350479b8d5623ea0a1c1431785071e0e3879b2bae1f7a3cdc9870f363fa416d91b08f37071c14fc0fd2a99071e4c3920103ca083c10a90d31eba014c2d88973019e1e943cd8265053e071c6a0479b8f360154882479b8f4a08547ae9201041e434c2d88053000207941338bc3053e1e6c4ed8d408f4b25cc0679201041e434c2d882151eba014c00081e5130e02bc8f981c700aa27920e3d0d304ca071c3cd87a5133e44144af825d080205a445e8278933f0994000899e93cb44141338bc30f36276e3d2899e930f261c1ec9204930f4e0400082151eba083c869920104c2022c0b48fe9130e441413a8267178627f43cd80af0f4a47cc4cfc81f07ea47a24c3d3110d8a0b2489f4973821e3fa24acd1cd24a21b5c927492192424d4a49dc93b13ae0a044e9493b852e07d249bc0a1136225421d7caa91ee62aa41e883ae877f0efc1e68b76877f0efc76d4925815e29ba191c3230bd9143e17b89e70a1e299247bc0270b8a0b6c42d40a981522fc2479c043186523ae95585711aa9234e3fa86f8918f121c39748b581422d54507422ba51a0c84115476b8e4a1daa443c13f14cd21364cc89da9017166c3b943bd93320ef2303c74d0c0d03a60748bbc9003018446342498e4609223dcc017038a00bc3a5893a86a70d141a942f386f60bca3d1cab304410ff61bc83fc8ed71ca44754715aa0224da377c5330df51b7600c962c8c0f1afcb384581abc6005c3a586f30cba1c2a2bcc9251669149e2418edc89f7427c27d8f99090a428227dc48309223e42257c35906ae2a1a22ac00112b10ebe77083cb1dad0c0612790ee85430b74901418789c60e92073c429110e10a4073861f0705039e30f8607084a0ebc21480e709ce593c92d85bb0b7e0e9c6d484e301a609a49ea86531002213422a40e78c0e10941d78429030e16fc2dd8da9074e593cb1f925b01a6309415080e727aa202c3dc87c92a5e0b0c92b42a1ac9e58fc92d80d3184a2cb20c3c6070f46060421285bf085216042bd8571063a0864180821f036a307c272810d030e0c1c06941878c0e10941d38429075e593c2bd85710b7e1e8c0c085810602034c9ea880b0f7209a40bd81870afa51441508b7308ea13ec4398acb095d13ee60a9674895f45dc29383cb2341110e82d83c520a9081e70a84dd17e105c60b8900909f6081c7f5417182e23b9480d84fb116905c638a803d002e1b74200901709f605c42d58f991fd633ac2218ff700be044c08084bb005a12bc20d83a1018640443b58c2289fb105c48344fb87fe406c3778ee5203a402430883f909fa100c80b8fff00861b7427d83a50ae215e41e28ff71aaa353c808813109da298426e88d289fb402402f83c51fed13ee24d900907f23ffc2019017202213b43778ee50086406c1e28ff700be23cc27e813109f605ec78b871f0d8523ce804901b203a184436e8a6109c6234e21f8c288ddf406c1e886ee8dbb1b74772901b185a22d61e78fea8e2b0fd47ff46dd8c3e1c547fb83ff0db91c5638a8c2d1fd5002641c8843000e1e5400492c88e2b1c5410390088e2b3de493a817122291b767f583c12035081e1e5901a82e3081c80d87151fd60f047fb8e29022e22746db81011cba3f2436e9009088e385448384d90d161cbc20081708e2b1b748048207194e110c2238b0b1fed1b76a1982068887406c1e283c120120ffc7f54207840e08547e48db72036110c1e583c51fd63fdc653810109b2139472e8ac91849110e0208207042a110c0db9009095e406c6db86dd1f9201bc7d081a719d6040408986ef1fd60f047fb8e5d0836034c0c582e50dc62d4461146ef87fe4022257d01b089a137470a84ae8dbb514c22684dd159212be7fb83c1290a3faa103d01b1ef23fdc1e082071fd5110e9878443042a08447e484af062233da257c4e509ce137cab98ca728a62b244694443a61e08547e48db7000252c444e8da9169d092e1258072840f16a49d341a587e61bf20b0c2b91845055e3a98e8e829f086411283aa828f0584ae0412f8a2e267a05dc74f11e5022e087810d0176053c0a3808b2612005c4cc821f0bbe293443040bb811626644f2408b821e023c0ab80bb01fa097400b80450212022c0bd80bd157209ca045c01701fa055c05d808b008a1eac12e9437270a06dc1308999031615fc05f80db0dba016c0978211039e005c65384b91ea65874200844d0fea1be44c386fa825f34f407e408b9332051c0a7808b10c2003c37040fd821e055c12e8261008a03f405f894d0fbe15d4158812f06821c7c4b980ba825f) (q (ReplayFast.packedGroup 6 0x6fe01781be834300bc0d0418b805e062a15ac02f113d076e3a9844b0a3e4eea0d5c02f099901fe33582b50482097403f8105821a088203fc507056a0114725807f0482097415a8045020a076c283825f0356196c1de8833179e12bc38e87130e3e53ec29692d309ce175a32dc2b50a0e4b022a0c4e70a810ef6022807f035600b405e8bcf17e9076e028813d00ba076c4259378820b141c15a824104be097411690731a524de432d8051027a250c02e81050779196e067961d0a5a0fec200842909ce33040bb8a83165240c4598452d89ce0c2c52842b58cd60ad4120825f0a0e139c5fb825d044204f418584af0f590ad633584e70482097412f82b5179e20cc3359379007a141c0d594d50cb608b429683ab0bae0e44b0c9341152612bc4be465b848219ac15a825d10662f3c9bc807f007a53ec83981130cb64d0402894530e021134104465b805e1a9c0d587ab06f6086401681c504d6019c1d0865b0e6e1b3215ac66b0482097415a822d0f720a94606883307551ee601e807f035600b402e8bdb2c5d0ad631a803d0cd601fc0d587b9005a0ad402e8bda8f7319ac6068bcf18aa5914a7d47ad91fe10047064507812e09021c8c507274a0e4460485171805090603f866b10662f3c2e6834d1ca6090404194411ce251c4358822103c205a413c438d891e0e323d2c0d50ca605c23bfc2b905a23ecc7d683c11f5d1d6e15c82d11f651cb615c82d11f5904b6011942b0cda04b41f7472989624fc2391c2d302e11c6e1a781a28e0b0604b2f45b98b7226e44c04701912a27d42208b288b7326e42dc46f7acfe24122dcc02f0cbe1d241a685b902d206844e786c118aa0144b0789ae8b7316e44bd9573039e1a622dcc02f0cb2139c32f86610e920d3400b871f0b72215c38088d310de14fc738434d8e0a0c6c342834d0ded1c160b4802f081e578c37b47018b72005c378865f10d61ee442b92dd089a1f9233bc37701060dc21a4c3490ced1bde34c96452ae51b5e1f286fc8d170a5c5084677925211a2302c2c1058605c21c7c20f036e06d41b242eb805e066c42a429f95f621f2104c95318aa05f20c2c5170309005600a82a5129d07ce112821e83e300bc264850283df56f477041e789ca0e9207ec02f0226128a028c051022e07940f3930d00a20794080811303ce03f40f981ef233e45cc0208f79000201cc02c8ba703e243ac13382990f420fd48c141f383ce0794028808b01fa42f47cf930f04c20b3486441f1871e257c12e83ed27cd03f60f9820903ca01447bc8c43022e42dc1e0930d216901460f8903903ca014407e829f0c0a124c02394d114690a7e07e81f100a240e40f2804729a228d404584931dc103f607e81f1a072079414f820b03e24c34868429fa072079414f81f3261a3c1a14fd03903ca4c347ad4051a072079407e82eb0f5a0144302829f1dc1181681c81e503e60a7c76642eba07207949c0405181fa000481c81e505d6011c5c194d1146a014436b8bd91e310bae07e8001207207942ca81f305d61f44957805117064a9478040fd800240e40f2820b03e2011c9c090c921ba06f4a688051146a42bc36b85d101fa266c7cf45238c6623b2119c1ab005a08cc940449f841e29cc0e0412b82560f648d4412b821e0dfc8b64089a902022409541a39fae068c24f44db800220f20d1c1a30712136c27ec11710e1136e04294e11f950e267eb8389093f3f4404283ff1f950e26217861f010a3f2c7ec83c5194e3f3425884ab2c1a05c47ea84d90daa2b243bd41a387a23b52042cfd7010a0f2c7e8408593923b540428db71f123f5c04289c91daa3f64000861303fe0f0436f8fcd0f1e16fc27e92af10163f3a042cf9d13923b547ec80011fae07cc30983c11f9a02147c486f71f9e0f2c7e894b3082e13f41f98e150d161e92062d28d0f2e002a042cfd91f3a02147d282671fae1dfc7e783c11f9a0f2c06284171fa1021601789c91daa3e747eb83c11f9a3de410a804100be16c47ec86130002068c2cd8389027e0314a2983cb1fa204040898417083639742d78fcf0316021401685cf101603247d5883929d23f4a062c9c91daa3f5c1e08fcd1ef208547db83cb120e11c4a948e151fa215c42be84df09ba1a2c26c844d1fa6187446380c502e110eea298ac909b61132205c0b50705093e1278d34871b12340b8437da41e283215bc2cb056e0b347c2437b80de04621b2c22d158d047e21a844117b902e69e7819d09c625041be842f295a138c05c8441182502e61be818f06f6139c27180b906ca304439a835f070a02848198b57023d0d96220837c81730df41bd84e3017211041be84e3180a3acc08fc43517b902e63e188450f8e1efc3c087c1085e139c05c811f0d6a14449d88b9506ca0f54214843b0e6a11044cb8bdd06be148c2059467106219dc1c6437d885e138c24f8a4b295a294c0ce89dd06f628ec50183d5276620543e48a5313ba285c1be449f89c63acc51d437d8322139c97d80a10c0a2d5c51d437b89c609a21bcc86509c65a245c9433b845a0cec0bd884685cb00bc5a4422780de01c43714183839a2aea0bad4d70aea127a017c18302ea00bc0e284311395060e1be891b111e05d611387010e0a22cc1728ca706fa55cc113818306f21c6c0ba837b0e522bf4271809711fa58fc92d8c250e5a37a46ed85c3087e) (ReplayFast.packedGroup 6 0x316c64b8523021e0eb43b788390b2217443098c87189631cc2f38489016e00e41af80d6875b172c1014053875a080c0238d4d0b4e0f642a3854908b611fc2b484a50a4618ac54a86270b0e02dc23087fb0eca014c69c82c11a85014e10185cd008e53440f280530b620f6c72c8d788b0f38ac1ff85888ad3116c1d6820309120f3c2918e9e88b7116c1d6c56901161f6c1d64569821e19421d6c08b0759116e22d84a507b6080c2e680471a9a35246bc8523178638ac3ce87f92d1d129671a83ff0c61116e01883cf0c623aec23b87f287bb080c0238d4d0b9a315c62d80c5192d0f6e1ff84030c2a152c1fc84a50ba616cca81885907c50eb61ff8cc2810f31fc23b8c96801b00142a585470a920fd465787cd000e1fc422d800d01660f74016805f1c8d001604380050b0d021e40b8569000a0f6c71083ad010e352408b8dcf1b6e341c08682d119850f6e40b8569078239cc1ed87e10fb21f8c42348179032001442e45878b0e38ea2b4c3f50ad101f603d807d0aa11fce1fa8e728ad3001432583c10c61001600284a584061694a7183ff094a1622002c00508b301243948202800b00141018459198612d440b445988b20014b4787f30fb2021c6a48e35079231cc08b8db71b9e0b446834459800a192c23f881708b212142b44817800a192c22783a70802205c087808b1b9e0ae46834817808a080c2a385490a8a36949358d291c963394a57819d182d15a62008e2e88b3330c1ff8650800b00142408489078615a408684588ad319142008c8a88b319442008cda800b00143e687f12d1e211a002c5470a92205c22d8459000a15a41cd4817902e211e1e0969110330f0c1e08c90902f0f0c1e08c9107821fcc3ec87e3810e358c6db81171a4e0b446f547db879e33820f8c4c91c2a106c0f845d589125a3a2c3c3c11d75147626f866a891b3aec1e78c9687c71214b4743ad8fb61f8c1ed420384060ffc1d642038b0e21bc10183e31c5e1244661808b1a0e0b4c0878dce87c7080c4378587091a211c0458d2305a6043c6f2420390de175410180350a3a022c44a8587075a0fd416983e31d6211dc73743e38b0e167c1cd87d310361f3400385470a8a206428d8e771be21b641f18e111b22097c426451d90de17541018035075a161c2a38545102e227c1e180070fe23ae41fa888f254639dc75887d307c6206c6c8851d026e257c16e8d2c913f175410180350b0e167c47148958b0e348c40c8d2c902f161c66d881919cd175643783ad0b0e38ec40b8e2e840721bc1d68587040638ec71785d5102f5a341fa8e208bab080c639886f1c5e161c2488ea8840721bc2c385d5091a080c42345d590de0eb42ea8eb1112a336c0458d230076205a44ac86f1d620eb401c881788ee22522eac587102e00e440c8c970b0e00e440c85d4902f0eb42c3889f116600ec6c2808b19ce33b4731881719aa001c1e083db198e003c66548b39166161a44fc5871d76227c01d881891672064673810d192d227e670808b1a4d22561fa8e6e9033167c40c488f8b0e167c1cd87d310360eb423b8ced1d3a39bc0078e54903320646764877806a00e4625447788ee0f6a437c401075b161c43783ad0c96124c328810f011617e416985f4875b100c1d6486f875a21bc201864a90df0eb42c385d30b3221dc2fa803b10de0e6a43bc3ad0b0e174c0458651254621be3e6800707b60fec2d943ad8b0e174c30a83ad10de192c676881b0fa632bc95185f501161942437c615075a174c2c383f92d1a16ca1d6c5d30b0e1b542cc848d0c9618c41fc85b30c2639aa043c54b0a920eb2007c4c9082e0edc48680870ac6003a42ece35079231ca106c1ff0f79080e0868c8a84030804628820d1a4d080610182011921211e246849319b5161e76385871d820ffc72080010c26211c3f3c3db0fce202a42ac00118f9211e1fa8e7a8e7f005c038806f05d517c600b841b00be0baa224c00f076d0de61bc885517390de61bc84e717361d1c50c843f09be52845cc882129821fa42f885ff1726027c9cd437994320de45c98435173e11245cd873f032e157c41687c904d20a5c5778c41281e4f0c5d04449a79e09a21bcc269088e0de45cd8a19173e10fc74485ff0c42211a1bcc855173a1124203837890ab0a7450c47a9805a11bc3d4484786b22e82422d4df182120f653e8b13030a2c62418c59d275a06ca40ad4110b82234a409c169250a55ca3f2d2af25711bde0e786f68243204c09081710f870b146114121858e048208fc11f1475149e97f81710a4e3b7a3dfc19108d11ee6177892c8f5b14cc3a683ff27750f868848ea3028907de1f0856683d342e40fb81e9040643520fbc1f7204504467ca803920f500be01781108ea700bc4d245af805e16ba38cc02f0e311cde0178b468a9f00bc2a745ad805e16b212ac02f04a91ba60178a00829300bc0a4404b805e012a366c02f16a11aa601788ee867300bc19c46a5805e273a25bc02f096d196e01789ac818700bc06145df805e262a181c02f0605175e01786e88aa300bc42e454d805e21da296c02f0d51147e01786a48a0f00bc2ef4189805e0622007c02f001d103e017840e8a0700bc2a844cd805e153211ec02f0479131e01784c6897700bc25d44ad805e12b2254c02f0951128e01784a2877b00bc28143a1805e0e8213fc02f04fd))) (q (ReplayFast.packedGroup 6 0xacc502825f055e0f6437681ad025a16941fc806502460494417815b062e088447e807682b716940928382825b0f6406c86350566281412f86f1080a1bb497b80230c3618d415980230de24bdc15786ed0dce06b410181ab041204b40ad886b08cd056e31a82af0dda1b9c03b815b024504b601183ef12fe15cc0964209a86e0954a91854e840700746068203270a0e0a101c54d1ea506ae31a82b300461bc497b82af0dda1b9c0d686650356180c1f388dc83570fbca91830302b7153c17c8218829f005c417412584ca007c42b40d981b2080a07dd34b269222f439f40e581f60492002c00501c9048e37686e7034103fe25d82f281b308240cd81230296036404b8e5f029e1bb425686e7034203fc25d836b062e31540aa940f035608dc10d84cb0a0e056a11bc19b09760c5c62a831d02aa005c109807100de00b456984652856394c3cc41ab81b21bb425686e703420dac18b831d012e1c6434886650af61bdcab940ff863a0c5c07f80ef0d2216f410d414f8246052c0aa80d90dce1bb41b580971cbe066c00b819d035608dc2ef8687047654ac0a7423b953e1eaa11bc6e70dda06842568017030201ec358837b00e21a940168237043208940e586910e2a132c3c442378dce1bb410c814f05f21a3c3c4849d09d106ae091814b02aa036404b853f1cbe066c0d581810d620deca7082370a061074211423784e208620d5c3db0247048c06c80972cb505760878104824714fca08934301b2025c72f819b033a057445e93490252049c091873f26960c740d58d772856394c942831d1562435a0d5c53f0336057406c9411012e397c00b823704fe024c43a81ab2ae508de0cd853f117a4d2439f815d01b2025c72f80171376024c4a288748413025c0b441ab839a01bc10d40d9865203620a8c84b129d036606c81512ae5036606c8151035503660cd853f01b2080c1b68aa3061a0a7c09188a6835708dc1f1853f01b2080c00b819d1c9e06ac9c28275250a07340c080a3024a0d74108844d17e208220d5c20301b214fc11b8e4f26b21bec1f1819b033a4c94ac381551ca615cc2c1823b260e052c29788db24be0df420b81ab09b211f410c926f074106ae0cd81ab01564f4a20bc0d90a7e08dc37d81550336394c2b9823b02960f8c46d93591c9e14bc92f837d0a7a16dc521437d802e0124513802d25561e2211bc19b0a7e005c093941306d608dc1be815d24be21821f1c53f04064d647be437d8d82395a0a4c749163503761be843f08822de206cc14901ba03640ce815117fa0d141b683e32ae602ac0008b5b19ee0c14226955f0b862fba1f1cbfd07b7005c42885de829305240a8c74b2bf618720a4cbfd06d614fc7278203041e235413a836081bb0c7410140d997fa054429f8e4f0652036406e81490afe503cab9421d89e60d34187830715b9080e04b82018d3230644b141f194160a5c5734143a33a41641639122810f2a7454d40538e261d2ca9e40358e9e197c00b8b6c801f2d7c4838a5c801b00341ec91ad01163f9402394d11882503c73f82c1227500368ff808b1fca578c963800f27020032007c61f23fa022c7f282d522e2045c7ac820f219e003c0458fe507ea4794006800106e20c84164913b065a050c880400f84c2003616d91ac800b00140068585001e0ffc70d400f800a00340438e5a801b0034007863108b20f3c325400f87b607c4007800d00da014c101854b08020f8c22d8ead1bd63a7c10082d10902338425a80351ce6105c5fd821d161100d60068481006a01b423b848c88b7021c0f843e383e2003402983e287b707c4006805307b60f8e1e78d2687b707c4007800d07b60f3c6f543db84060f6c24e897287b7030406582d1057232c20f8c45900a6341c0078dcf05a2330c0f880bf057236920f8c20308b2330c25a800f1b9e014c68382cb195237ea007c00d00a6080c0f886ab08b2192c71a8d070802043c7178cc3001e38ac1f187fb0f2a136a007c401040618cc24e84c912e6003c23a801d01924e7c33383ba83e300340f883cf0c6107c6101854b0a92100408780871d5a338424781f11d3e1274264897317ae03241d6c41b099907c60298d270baa1fdc3e9856e810f0f3c006c0530406151c2a28087001a045c3228c510802043c6458c4b091e32bc3e687d30fe2206c2ea851b190e1b3c24e8c8e801b021c00282030a8e003463385f91ba610041fa8de5021a375c0898cb703e2123c6f88de119265a3a006c053001a314410182d105720b2c6258c61195a31b2006c053001a17d408682d10ca100360438053000a003464e8053000a021c00682d11a19003603e820308020fd4086811303e2003401c82d12662344423b8d2c801b005c01e8cdb19463354240800c810f014c101808729c2341c086811719860b446e7408784062fdc639405384060f640298087075a37ec1bf8dce810f021c1e783da87bb23c456b4087810e0f6e318808b07ea3384739803908023aec756848f08ed021e00283db07ba31e43228c5708ae022c6438bfb10ee312c244808687bb0f6c6db860d1ad20fd41ee8d5087b7080c2e683da87bb000430987e687b700041ed85f71b220fd430987e71afd0f6e000854704ce0f6c2e983f50ec239da1edc0010b2a0314309846c80a7080c2d383d9008e32f42e69281048e014c6488c6d07ba) (q (ReplayFast.packedGroup 6 0x86c0bd81730a324a1c018861f179603944e6403183e2143410d92870a3205a413a8ac90dc20004307801706ee35b409b80e51ea6216c274847f0a76024c98383f51cbe26c4466858f0b8a02cc16480d7007200c479040d781ae1dc494f92af0fa620ac3c1451998361432287c0d909e514360f8850d063a33da286c50d0a1e13ca283c0010a0e27fa286c21d060a14341ac925703321f1c41495ad09b2290a287c0010e82087418280d908d21efc06e855f105a1f249bf450d843a000435c8a07053a2dc210ec00116b1038600b80e110be036c10e437d8e9250d41be897b2205141e14e8b4c89e700045b543b18f3e00b405283b1100e10b2277c64f0d39136e3698b68895710bc4614187822e136c25994e110e2538426d84b3073a13bc1ff861f0a0e025c66083f9034612ac37d849b00864e9c6db825d0a1a50dc55f89d5030e2fc4279915c8a1b068c37d877b0c46189416a84c723a2432c8e591c121f613b41338ba88a0f136c1ce84b329c2117c43844ef87fe0fe4406804309b613bc039860b09ca01da277c4db07f213ba279ccc1028e0b548e844ef884a13640738d4e89b7045c653810d29aa21c2265c1a30ebe0b4415d9040898f2b14ae244bb8b4a1a8225cc5a70fbd12d60768674815301440548ef6895b19ac32a8170894b0c140b09048891b0b3c1668170835b06b442444898072002a01fc03f01c512162738bf087af27041eb89de88fb1b5c226447783221f2a236c1252509119e01d8ab488c300e401b936a88b73484ab3861305ba490a078c2ef01e11166356875488ab17fcb1c4423a006462c16a923c883b043c4d142f185e24934248900e882f0074996440b959253ea1f1c2d705b205c21e9c2ef17d10586169816085ef0bdc28785190a190cc62a9889716c90c56a4087dc843b16bc54041e18cb60782100c4e509be4cb2098c8f300a1002e10e8fb91f8e0cc47c3804702623efc7e283cf04023b4c41c8db7251a1e5c7cd83c100163eec7d1895f04ba0c54080819d0be21132198c0011f7200ec7e2820103fe4b14964420182623efc00086130401087609883ff1f7d04c610e8fb9085e04c218ac60f1f8e00040f881e51f8a187c223803d07ea0ffc7de8fb91016210c3ca86df07823e1c47a8fba851b005c2b8857b066108761e58fc48403202c1fa8fbc826308047698fc50c3e0fe47e38fbf0c3200047de92b9078a20e47dd800708063f0c09884352a0623ac7e041319f7a3f0c00b8043078a3eec475805f1f8204c458042019f8a0f447df41f1840207c40b494c10d3107c6000821d15da07c41e986990816000457589e9032a5184ad6421d87a61a64000840b051a0c541f195e503e3000410e845507a610bc34c800103e22bac576841d082e11a220ec00115da136420e8ae283e31154000828d07c60a5c0f884d9140d07c600081f10cf200040ce84690f7e1724b2a441d833a07c635c81f0882f0614205c44b03e10f8e000868a851b0a5c14643d38c3e1a621c5c38b056626da1c5ceed2a4a3b2a0f7cad903dd0e2637286eb0341089eb0b8580805300a43c289f483eb00043ac41a5834a11320b5c25b04e503f61598f9305aa429a068c5d7029102ee0ca87ca80ff24bc1ff838b00fe227408781170b8a216c16d802704c20b74779407f81fa0c7407e801710f21d3c30e85fb02d61004af186dd012e0ffc03f80d1043e088405d826112560744b0e84b881a3112c04a808f002e21e420095e30e9e18742fd86dd02d603f4839809707ea111c603806f021a044c2a880bb051e03441138219072258741b98389225e0aec8b040fd802e21e43a7861d0bf605ac20095e30dba41cc04a80970896111c1ff83d3292601440a2830b095e1aac028842f016a03f426f811b0dfe4adc0fa43d3802e21e43a7861d0bf605ac20095e30dba023c04a809708960ffc1c587eb06361c3c1e986351c9659d409e830b1de628ac168885a817741cc05d8879151902ee04a808f002e00b4223907307b61d3c05d803510f252c430e81df03c617ec2a1894f02d659d4063855104410f6e0308b10871b0074263438b8e9e111c481861c86fb1c7434185ac86d717644b841f7800607da179c2f3025d0d7600c838a86530e343de430d8066363a181c7f10e4d05fe0bf93c8825f13bc0978a650a1629aa179c0011b7e025c5088a090a122ce2178c483090a05c2172c4d308361c12159c2d10e4509fe43a850284ab0a1c534423b8b3e4fca11bc29d2ced082614b89b284070d1410181ad05325822101c699070608b413141ad86ae29e20add2b110f504b63a68530803304b400c86ed06d2258a096c0d900320da4502863505621bb4373812d05f22d0a096c369065a2d8200cc3d90c6a1bc437686e701b21b3c69482b3003a281412f812d07fe056c00c844b088a153427182b3181a4b540d6813d171640e20d6c90126660e0c14588cd04ca2a5a00cc15b01b218d4159812d07ea0ffc502825f0c6a0acc00e82af25aa1bb4373820904060bc42a7890b19ca0e0c31a81ad04fe20bc2fe80190cca13a2104c6ed00b61bf49c4844c840718d41598c0d003a102c0d5c22503bd056e31a82af02b6306c18b888100ee503a0adc12d0c6a0acc157801d00460f640ad82f90396048c0d58445015a0b920d5c1ad089a21ac03b415b862e0862096c0d90c6a) (ReplayFast.packedGroup 6 0x118c981866b080a12746d18017005a0fbc2ee89d50f11118e29b94811ea6045c5d3810d09ce2fc4231447d8a6e118e168891488ab520445b402f805e51c220bd4e104410ea6309836b800202ea1aac2870a7d0bee17d90ad1b6e045c086817106aa468c166826123ad0d56000925506aa02ecab9890f0b86514c9218d0b19ed0d560b491a300025304a588869169d0c96a1b822f06d50bee08681170566468a174c42f0e02115436842a38b3a3c0a111c273133a09d20f9c2b309f507161da83b70afa105a0e1c0bf0966062407141a1893e004457b40bb83e2068418b957303e206840e5816904f2060417d83a916f228340ca94390e3a19cca1b944503862df4188818d16fe06741aa8a29151602ea0e1c3a9168106860f881c3063a118c0e286c107522de45be8741033a11a40c881c3060a0d549bf84e303421f1c5b385210f0251e45ba41c596fa0ea45bc819d08d206440e18305169a2abc5a996350f8a1f0415187b50f760ba419281c504462d820d0c16907522de4231874d034219cc0ce84690322070c182847d16fa138c0f98b6688fb05a428f962c88c7070c0f8831d16fe0d641828b4d16fa19ec32780bb1419070e5a6830707522de4231846903222d3427184dd09ce2d9c5be867d0bca2dfc3a681c303e7194c3e541c3aae607c41a28aaf0d822d0c37a862f0d2207cc0e7807103860862231c3a9033a2de21d4c46307520d341838b4c88c72df418883a98aaa13dc26d8b6708fa11a42858b752ae6143429183a908c62abcaae447d89b62d9c06c8b7f0a122dd4ab985550a1a13641d4c52316e22b2423e93ab22f20ea45ae4523885e4eac5ad44db8a2a144c26d846889ef155406e93a106aa0d6426dc0d916fd0af6727940e84132684291955a8243048410482d3057912362468624891329ec0fc401f84ca007c433812288cb062444c44518ba225840628838882b19e405d427f802e09fa1f6c08301b20dc21f5c20b03fe3bf21a4c07f0c3d0cc644495d8849b0fb43664243848644c416d8c2284870b045c64189812e054e01881f081cb517c43440558cd6136c19891d08063043c086808b0441003612681f102d2011c00b808d02a60034016818911cd0036616861f080201fc072800d02a652c4126808d1b7e111c06c81f10002011c1fa808b0c1e00749408e5f00aa15c42b983b904862b54b0184db08fe12f423280cb1efa23145a7803122a256142e7848919a503960b4861f049a100402383f52bc64edc0468dbf01b207c400b83eb01ca062601681cd10f90396126808d02a6011c9408573048636fc000861f08020fd4af193b701b20cc40458c2d1cbe12f42c783eb0aa652c409b81f100fe02cc06584651efa23145a780312b0a002c07280390eba0e6a018c0310169054e126861f0802011c1fa95e3276e05a46df80d9000230b404583490c92397c0a9833107d612f40658a8082a70004126861f00fe111c1a481272bc60d040a98047250215c40c480d91cbe192420083f5185a022cb0184db097a13643904349849a187c20083f52bc64edc06c8c2d01160dc41a443eb80020fac22843499b7e03640009349117a4e54228834907d70bcc20a85092b950d2606c81f10e7e11cc47f424d8002187c61680470bde026445484010a8a112c03d824d2bc611441f58377151e0d041a4855111fd0936af1861f0e96503c35983d904990d561ab835508d1114e00888b0849f1674127437b81d60dea0c1c01103050a6e14d8452891b12344df4175893605d2019c03310a90c3601d830c802b008c00a428d862e0a32262c1a716c506a60d486e8826704cc5d644c395620882229c31708a511460008b388873385427b441580022cfa208c29714350e7e0d48438857b0af416a8f84873b002c82d82dd234108260b88c23057604820edc4e309ce19aa0c9d4530705051e0978441028d059e0b390131fce120480641679226123ca0e4163802e10bc5f883e502c60e74202416387ca2b1434f8b45073e1012002d0d9000a2cac0b18dbf1509058e09b8163000b00140008aea800b059c5998005160a160c54290d913f250cc9fe4005a016059c5998583150a08b486c835f272a00142b7416793f22cbc2c18a8502ce064c582834b0009064e0b381f10d820da449a41678b062a1458b851503e227e40c9937710464b84afe8b05041218043b441639656138c0ed40058c3e138c59589f90e8e528441087e9104a201421f955d060a07c41048195088e2c3c04f84d9163e47dc26283a915fe059c208841507aa1c3438484c3089e1804af18c1b29622ccc43493d1000a076458293cb045a2e5c15282a7132615fc5428163164a1fb41cf81bb2af5076e58b8a850896076ca568b251666137458f933708a220443ff84968adf160c54289f901562c3c21a80a710ca2cac0c283050ade3c243584583812e07c22b7c0a3014e0c14022884b24e24aa443284e88ad3022c0d1455f923e18822a7c37101b20dba2a5c5a5152915263f2878e810b0b4416580848a8f0b541698f968a8b05a4a958eb48a8725ec4c0453f86222e2229ec9ed053a2c0a298c751112114bea588a5686731c7445f833905fd148e0b089a0884f005c213451981ce0eea252c92306ee061a0a1c4a5028503964e2917681af10bc4658187117100c60f88ac90dc2143400b816904f2))))) (q (q (q (ReplayFast.packedGroup 6 0x37e06f804d0312139472540df8806139c1ff84e5194e14fc06f831b022e1ab408189d504920d8c1c88083049a0e54a7b82ae86c71bcc49686fa84930c7420184e71d6e24fc38040df8a7e137c2728ca707fe139c06f83a50ae222246a7895306c62fc206fc0170232214420184df09ca11e4358934f147213fc29f8ca707fe139c12485450846037c380454589ca329c1104249818614fc272840309ce09241c844ff89fe52bc31e87528a7f13942a5863529aa12d408c42498df60924b1642a38b420a8a29bc99520090c960228150836b06d40db81cb064914ae9e5822d02f6060402d93d88a4724840d1452186e658740d1451386d22f7a093c923024e11ca284c4711acd13ee275947d0f66142c5434421a332184c8cd441d8daa24fa1f5c3eb29350d9e2e185c700090c5604883150966539c653841c862b024402684b3194e043ca7381551c960822167c613031d0a262c8909a81133a9c210808906ce0c52135c09129863bdc0f28131012104ae17794ca818b011442540918c3e13ec095850904ba097c83a91a90122042c167409189f6142412f91a904ba031411691f1035a350414480170436073c0e6826b292a0244b044509835a016c06243a38746093a144c1ad1ef2063c1058f54825745b427d81ad018a0dfc8d4825f00b503160629075025646a414482cb22d90a26062812b235241d414482cf85ae3f82144c0c509f604ac61f91a90a1241d40d68017057e44e443f80bf13b6086a095c0c523e614240d6812b0512084c261428989f6097c87f91f108a24332095c4fb018a41d428481ad22da088402f803d05a20ae47f082892271031627d80c504c246a2062c50923e247cc2c88d41000204ac8b6820f219a0b3c7f082db23ea173487f80c50ba220e41ac85e6859f04ac087916c82570b3c16691f502563f82284c1ad26de01446a0818e89f747cc8f8861f075111862728ca687af187c2d492872a72025c0c38db729c2013c5f6823e870b46648cd90bb08a243a21b2c96f02ed08feb0e83652c0908f611f823c804b009482e42ed85a20ae47da4135981a128c009813482c72dbc3028c2305b63eb20a3c163028d0a46b1f925b145a593a0b6c3d7001504ee0ca819113c502c62308f8a813f007423f92c113a10276050809d06f20a1c527409d813a027cb228307177d02761768c1105221f1c41480b105da304414887c5109e1d0409d8bff02da2af4a46884506ae14cc04e42ed82da2af41ab8a4f09ce302c21f955c8277137c60882910f8e137460887411052302c0b68abd02762382148c74102da4dfc55e416d812e290a09dc4fb181502c660585092942293a04eca4f05221d340cf8565085e293c284828706f2139c60884dd17fe19e414b818f033a2af40ca809f070a1f2c3e287c70c861ed43c0876d0df602741b480b1179a01b408e8dbd02762efc0678956813f0c44608409d949e05b404f809d17ba2efc39782ec8a131d1c3a08c0b09ce304227dc43f149d027604e809f06f22d5c5ee44db83124ce2260d08d1f26463485242eb82460dca048c09105d512b60e79452838b126c26481c4892f25943608922889f1b3c256442d9fda40141e48eda86030c048d1442b822616bc4ed43c3878629dc79443c387860f3c8a244138b4e176a1b1c3f907fe10920cbc42b07ea10b20c7c4c1162a063c541819d1652065c59189f706c62cc435a8413000a0d643d7441386c62cc40c78a8301062c0c0ce8b2909822c54380895a86c7063c2844197831e2a0c09481970a5611920cbc4c1162a063c541819d16520364598851313ee065c1a281f1070654b458186b714b5063e27d8b1d06c6001433c84c1162a27dc0c7865306ae0c443e5436389b6130458a84fb163a139c59489f70a422cc439c8363284a195424b8b230cae113c4c9870907aa0f942098b0c8a43136c2608b1509ce2ca428a89f7031e4ddc000835710462ba4970838325fa046c6a244db89822c542738b290a2a2c0c06a84da89f713742608b151652145426f928b0009125e4ae87fd092d1306272800509822cc42718b290d72136458e44c183e2138c59485210cc21d24291834506da2a0c38087031646142c26092e309f5148e29c85210cc21bea290c0d909c61c040028b291506147e1ab8e8885230a4405d450981b22a0a260ca8309822c542718b290a121c049d045098622139400244fb8322142c2ac44f78cfe190226dd37525c64dda250c0110036075c4364463aa2202ea0d6cf5308c630d430f80510359118e231847c835b11f47a9803d012e118c6068c3507062aec116825f035911f67a9810d08fa136c48a447d88fa187c7a9807d007a0264000819d01b911f63388ba71ea6043423e8f53174e0b542508b5e89b7245c26d41e9986a07a226dc9151fba0f147f34237846e362a24fd267171e0a1c51b44639ea6045c5d3810d08c6136c29b849f0efe006415944db9ea6045c5d38261093f0dfc4244463812e3d4c038861f08c636dc0db82611092127c1b2961c88c714dc7a98117174e043426d84630565136e00b8f5300e201bc047802d012e187c08b849f04c214dc10c849f1ea6045c5d3810d02260dcc168877f0566348415287370d4e1c4224fd6051091118e04b8f5300e2118c6db81b704c20d945784463a902023c7a9806f00e2187c08681172b6a) (ReplayFast.packedGroup 6 0x22c7a7803b0c2600040d1804f08020ffc7a58f43091e28fc4e140e5875200ea027ce0d1e920394777804f0b524a1c30f8ca700ae172cb068f4b012e52140a340e59ec22fdc0728f5081ff187c0c740f9858a068a072c18705ba0b1c0d1804d1e3d00fe2d284b10cd900be187831100090046afb82bd04660044606802f049203fc61a8013007a005c3d580e501b2306c0d39271281e247c01f800b12a2035449d4011a3ba1b9c00c802f183608cc3a580f9016a06ac0ee8011003652c44a740f9802e01241ff855f27e100be0178c2d01f100be0d380d9046630340178c3501fe3a4429740ff86d21b0449940f98466069c18f874b253a306c12a85710cca169c13393431266249c36080f907720e3448e40f989d2040c08a80f908f603fa133c74b253a006418f891d1de608ec08782c510b509560d3874b253a306c119801723ba006430f844b0b021c2c18f94b10c66247486b42498b06004ca3842338466503a11dc3c3227a44dc1e48f20846731040d3c07f006a506cb1640818102101203dc04704c24c1c2ba807b261255dc502895f2aaa10da0bec07b04c200340be895f033a14320bec261001a01ec5f28b6080f70984943808b001a0f6403d800b000202ecac7840107ea108411481a7046645d48c2803904761f34946824902fa43b2124c261001a143c4af423380020ea48b98bf3230508a68d183a92341069e130807b001a000405d958f08024a1c02383f50842022c00586d522ea461401c823b0f9a4a340be90ed07e20b24893417d8002207c132957280f70984023817d01b201ea0bec17d034e09840b4800126120844006804716c255cc5a783f128c621f20d3c2610ced05f613080470116069c0be8377011a289a0bec26101b2011c03dc09900f6257c006881282b7000493680ba82571e1c00c817c81e70ffc83381871dde0f4401dc08507ea021401d83ff235d00ee09590f70732474c0428401239a056c0d1808b20da00ec12a91d504521b54079415ba39a43dc0ad916323a600e4247882b0fa24abc3e6928d0b3646fc04280010466373440f91d504ce0a1486487bd18b241b20adc15b034609fc0428401239a474c14a91af02b6068c01c848f10561f3400383f5237e09248ea85cd21ee550c6a391c909d6127431f82bb22610a561ff808482b7022c0ad810d2b8d056e042808b07fe46bc095826303e104ae0958085852a061c8d7815b20da043408b808522c50a568e9829f1e9a056c8368cc1052a173c1fc91be853f36c47a6415b8c3e470c14f81871e9a056c8b18cc1015e0c442308a6c853f474c70683a5000233048d78e0d0b360844864829f21ee34d4133808b10821e840d187d5237e00e41cd83fb091e473214fc0010c3e330412e80ba82b7022c14f91af02b6475465e8e0c853f470c0c3930d250e3a8430f8f4d03ca330412e90c9015e43dc13385b51442016c8dc415b83460b74836829f02b6458c10a82c92262187c66081a100a2063a14fc3991c19056e0ad81a304ff0b44836415b8346056c7a6811705aa458a0adc15b235e01b41248e0c82b7474c3218ca700ae58348e686d507fe470c30f8cc1124904ae8e9859b080247341cc812b23aa08a411992b102b504ae0008401239a09540d1848f0b9a41b43de808504ee079402888ad22c618d40f8812b045a2e2a12ac08b20da474c2cd840107320954086802684ab0e6412a87930faa32bc4c385e284ab000401986df1e9a07947bc42498116068c2cf92a30fa24abc119c00108020fd48e691bf2a3a474a0adccaf254615a483640f382b620aa059c60f098241e2056c0ad17622e8c5228a1e815b0954143864f177211dc4f0406380c6431423840638c3e111c95f80b3120e16ec2be8e1524ba38a4038806f00a6005ca0795e30432117c05680f32c3a1b8c2f58233067e02fc03140f3a4ba458c8b290b308a203cc87240b3888e409c0008b4f016603ce0868063abc6497471489070b763854077807100c60a7c94c852b02f603cca05406380e201bc03192cd0aa102ce517805b06a902b600b837304b61b8c295832b015a1542029c0530b0601bc00b807110ea00040cd8189218a025c30f89cd07da2d3c076866904fd014e30f81890016160c037801700e221d400081e5033604dc1ff8447139a025c04683e9001a00b460d82491ae202cca58821924ba234401b93c900a61e4c23f877480a7160c037801700e221d42a893cf06e210244b180831002014c31f90d6881307c4006821887e31b1494043e98336005c428850287cb1e34a90816c87bf38cc243849320010e9601e961903590c0e18188388513165c1444395808258620d0c20f0341070e2e783de809b01340e142e3a86a0eec2dd8868856f1d3422293ba8493187caf183f52ba10826171956b079e4f1a0c9cec5062a10b2075c0eb1e65050e217822101521c02075c4091e6903a626582b700160b5c160903e81bf0424052c0a5021e029418e84e701d2113406f937907e2298c0c940e9814a0c7498680df26f20e0c4bc84850d564da2052c3ff0092037c20180a509ca329c9f88142814b139406f840309ce4a0c9f885710aea052444484df014a03acb1583e508ea03a41c840eba7e2329c06f80ea814b137c941857127e2329c27380a501d7121410440a5802e02941f48ae50d8603ac6a784db0721)) (q (ReplayFast.packedGroup 6 0x25c0148297005206d412682270046288c1898a250c9e1cd49bf87c5109e523420884dd2b56287a113c0290046288c1898383068a07c41b48a150e824dfc0c8811d0f8a1f1c4278829044e2544329931b291a287c26e8410844f008c51184e3143e503c2ad8505044d09361408028836b00a414089d6805300a42c1816f94ea0a1c4e9402987060d1401481370d2a008c002816f0c86193c1249545281d05be26c81b50046001433c802f0f9504de9e7838280530e0c09b895101aa00a40b793bd12a2008c124844f033e0114354402992a2008c0028adb0051092657c828713f506d639889f280470d241c18023049a1aac124834903e2045c14984d7036a2b24116825b061a171447b82c3129a08ea149c023049a0d2408b86ab049207c4050829301b2283c32a86370b8a016c116825b061a0d4429e429386920284011824d022e1aac124810f061e063c19580d5075e0a4c42d843b0c26115c41b430f80a22f8c31b81a108ae0c3a126c33f00461aac1a4831b0206137c10b811515920934add433f80460d2419f818f0656043c011811704920d2427284df01422b245e4433f8046045c19f8249156e0d241a183870142043c24981ee86870c6c011433f8d562a22156c29d13e509260118349049109e6544841d07d5092608a80a484630cac0c740238046182ca2980ab09be50d40cb402380460d2427384df159211345fb81ac842f05cc0558216804722241a4802328a609e40b9821789ce137c0528ac9017f11340d64023869222240f880bf0d0a12842988c31004608c410b887106e608b49e5938502e60dfa10bc349017e222434284a103e2008c298930d09ca137c9bc833f286a085a118c0bf0462004c1cf423183e20d2444486850942008c298812109be066c27280a515920cfc10bc1a5035902fe1b8818903e222ec4448371008a02fc156927f09ee0d0c118821714aa0dcc0a48249080616aa10bc34903e2096c10b810d2c3a0c36105830c8687220c942874910760dcc2b892f312ed02fe5cb822d06aa2a0412a80bf06850dc644488bb069207c41b8822d27964e1444181730ea20dfe35880a5089a0e921b8d2730692222445d81f1055a1234090930d04b606b49c288830ea21132156c2ad055e0074695435589ca4b0219fc98f01410cae14e89d28213062408486a8861f08ec164885a861b063c01d861311363302180c3cf009d082e027820b007507a600981e503d10bce009895282a303340164023808a1d8c011815085db03540d142e5832a2782142d343050902c6233830d01610b1e15f8fac857b0a5c4a342b18c3e1f5c0c741b5a70a13840a04017802e06d214fc01708550a5600b89da8523005c1d8428f802e228a142c017102909fe00b88d284cf005c36e4255802e1b8a124c01710e5090600b87ce846b005c1474233802e180a0dfc017037d077600b87f4837b005c3d5402d802e00b20d5c0170b19050602d81ac8133216c162823a80cb13ec59387b31641015e180905e8083414c16e9176804b1d5c1768024802705040328057002601bc08680410802026406c805912be098429c888701b206b402d816b846e09a424f80d50e35026603e814100ca100402b8117021a01046db816b0132067429d847d00020d8405d8b61148603745648d41048213241ef416b80ca100402b81ad04ba004c02d8065080201bc04b83fb02d6137c0d5416b802601bc0b584dd0357146470a416b9b6e045c20681412c7e1dec11b925b184a56aa0a0d5f700c904fe440934680cb000408b810d008236dc03e816b0112019409f80bb0356348209fc00b04c20dfc0d1408987fe0f5a032c16b00fa004c0378117021a01046db801700ca04fcab9809902d22d840d58279159203eca3484050f52022209fcdb7022e10340b58017002601f44ed806f02260434130825d01f6050402d842f027e106c11b84450186064406a848d04d2190c26c84e5184a0a42032c16b00fa004c0208db7035a06ac0db8064835755cc04c9453152101960b58013022e04340208db704c2097407d806512ea07741c24065802e36dc08b825d035a004c086826101f60fd4032816b035606f4166897c80cb019443441dd847e04e49a18275046d06f627384e51a16514c13482370a2a58fa0d5c71103530a74517416b802e004c03e89db00de045c0208db700a64f3c00695e30c3e52c4031807f0022259c4af81b704c20ffc1fa894b25d208d4147961d12fa25d41aa82f280b301f404c40139b6e014402081c10aea4c34a6981bd00e601646068013072a045c0868db7035a10bc0d482b102d6014c9e79299113a0f8449d851f000905ae1c1816b091906a64b38453070505060778db700be01042068f7901f6187c4af805b16c2034c0db81a92c7e06ac37d8887160e050424f41ab846e2d8411f877b0076145c86391cf08a243d20d4c4e3295a139c326823f0cd630948b3413f876e137422640ef90e23de407784c9028d03be7bc81470352504407794e1043216fc09f969905ca101209fcf79028e0864031813f01d106a67bc814709b23de428e8146827f044c038813f0186276c0d48c3f1025051ea1a8218809f013c0a383ff1e85051e0a38eef007607fc0008f4f009e1b7c3c792af07ea573c7a341a7891e334a0a3c03b1e9e000430981471e22097400680ba828f) (q (ReplayFast.packedGroup 6 0x3c3c161825105ce06c478e84eb1e72126c31f414f827e3d0402782d91dd901d601580751e6104fe027842f027e002c16b8eed029e3c3c12e861f02b5053e79f80bf1e76013c0608f351e7a164436d832304a217b40d88f1d06423ce40658e90827f10bc79f8f3d0c22022c07fc221027a03fa060c02b07f23cc205fc02b08063cc2015cf3f017e022c776802b009e09640b280bf008a053c79d839908fe12040a98f390182025c071402b817e022c776814f1e760e6469d802b027e06943de84810042115c79c41a5811604f20a7c399029d02fe1cc81a5001602fc7a082db009e098400683a91e7902fe0d28f311356002c0a783d91e76013c2478001017e1b6c51e41a580023bb4798800b029e3cec2478165827a1ef20a9cf3102a6053c79d4153891e054c005414f9e7a3cc420083cb1e6d04fe05a8f3d00a2087c16740bf8c263cf205dc6131385027e05d8035113a00d4273814908061d24357867f186202fc26f84e501b204fc06a814f060e002c04f810d0e5600820a7c035004601540699421042e218a09fc29d013902fe05f80d901020d1401a84df00460c7409f814902ca08dcaae964515920c1c55581a513b209bc11340bf81b22784011829d063a04fc568408180460c745f08035806a02044528022806b0f6411487490df21b041ec865f0cb21aac045804703824a0401a80810cc20364358886302d5020600881bf017e103c35f94e10452053c04041bf9a16053e009810d017e103c35e86c10cbe1a8c0df86a50d5608a43a485b9029e03bc142414f8026098c61a84ad29f502fe32f86590466053ca7080be8453100c32c865f0452053c11980bf89ce240c05f42298dca103a113caad18422a9a10ec3a71592034c24f964f0b164f52068c12301a1066e23f844e8307040414f416980322c1a093c713024d053629982b6803b00740c1414b80463412095c2fb1f0501de03b8028815307940544129972259aa093c71f067103ee01188b481cb0ad419384b681bf100c5fb86fa81770c74011409394ba0ebc16d8e0c811b0c0401d4071812e015202cd55d05560a1c1844055800207c40b48059062e0c7405d8157281e187c04680710126054c06f8465001a04a4093821b00aa0ffc26c94351261037e0f8861f02d2503c0008923009e068c01d83c901be23fc8db92872236086a06fc03b009e0f3c56689d5001a0ffc4c64093abee02ea046c059022e01640f880bb0c3e111c2a78169281e0ddc307831703ca003404683ff0126086c147925d06ea0f6c4668ef3051609941d140bb83e2016403880010a1a0674234831d2ae6043c26e84e31592290c06a844f10b61eb42794071822e01660f8805900e204dc0e7834d02d2039406c87490a861c7405d834512ca1de411c83fc817701c40b481f1026e01640e780e50a861c740e6837d2982000405d84e701ba03ec0a5958f035a037c943812a82970694226826707ce1bf207dd411034a3302072c07102d253041a68507000202ec33b80e5124600ec309830722c9039603881f10cee05a4a60800101760624041819b01f611cc0a689cd198101c607281f104ae039400081f100b219a45a78c1b12460ddc0388063094a25d2038c07103e1039600080e501b211a40a5821d000233dc06e851e8297052c0728cf701b2000405d805903e2138c3a68a430ca604dc2e181cb00762d3c24b91a1044e2d0a0a5c0e519ee036400080bb00b207c41b786c10296138c3a68a431686194c09b85c303962d3c8d0822789ba1daa0a5c345043a000467b80dd1d11039600080bb029633dc072819d1246170c01d40e5829613cc67b864f03e2000410e80e50312066c07d930310e208a4009822681cb13cc000846912461efc0728662829723a410e84f30296000405d834501ba33dc3a18557104a213c32785c304b61c1c34b414b80b207c4000851708d206240cd837b02fa052c11082190aa2073c05580dd077211344a984170359096e3d393e280b307c4ab9805904af014c038c00d044101660f88257044201c402c4257801a55ca0ddc4d9170905960b2843d037509360c8819905c909263bd864f24b508be1178a6f086a2fe2117c4410866291a113c957169d021e04388aa837710fc4f141378432004c10f40f381e64182026c02903e204dc116825f009a063c52f8cc1007610041fa861302de473a026c13703e200a4116861f04ba097c1ff8023009a26247488d29003a303412b8930809b04dc0f88029045a187c21784af04ba097c1ff860125aa013401181bb060a0c7ca3b80c50802148c25e883c837721c44bb804508a6212a09bc1370c3e00a409b939502e60ffc0bd81f1012a10041fa805b094608240b7c30b00ca260c263413780524e140bb818f0046016c2268367035a4444014826500020fe42019227026e13ec3b04145907e0a9c0dd846c809b00a40f880a3045e4e149ca8177031e00a405181f1045e4e549c2802300b611341b381ad11f601349868bee826f0ac491c402980520a1c0148281028a0e0a014c02302de288c1c18137005217241138a1f124e28941ac803a844f008c0b78a23070600a41138a2501b2503c9a187b713ad089e011816f144604dc2e482de82df0a5c09bc16f049227ac09b8af300460014a3094a282df04dc57989eb0046001406c816f036b10fc28f402983e2) (ReplayFast.packedGroup 6 0x12cc04586cf00d64954927922f1efe1b640578033010a0bdc3c5825f09d6001c6a3911680d7185c032c10f01fd018e159854721590166087893080a70f3c01d403d83f208142444011833e0462006c011001a00f461a8c0d016d00460298011001a018c087861f00fe0ffc18f80710802112c1fa844700b201ac1b9837704be0254af1806480d700340d1804f0076009c60088ff079e4974164891902de44aa031c011069219ac029800d063e1e6c26c80712bc60164031837704be0dcc04a8065892a26d40144063804e2b240144059895e0a5cb3340538692014c02c8c2d016a094c010406182e6060403080e10d61016602a80530022003430f83ff016a138c04b809507ea111c200925d2bc60824014860100b21ac49a792850a02257c09e806480b3003406d89b524e1014e00680290c022bd4a5881f10c3e004404b8095088e0ffc20080b524ba082486b84e907220c2c237813d04ba2a02006c06b00b2014c110809700190166059805904c2003202cc06b0442018c09b805d007a4f3c059861f00b201fc00894b12bc610041fa823500aa023c12f90d7052a18fc0648ebe816701ac09b861f00b201fca5880b304424f3c031844700aa098c08990d7030620041d040b380d604dc30f805907fe01fc008800d04ba022c009866b088e100492e8353004d01ae038861f07ea0ffc200844b00b201fc00895e30166004c006826104ba011c045820f25d219ac03588ff180204a446f40b3822e187c1ff840100b201fc00881e50c1e086c88d88cd04123bcc000815d0cd602c43bb85c480b30164045896d00b2022c085810480b3016401e806d08fe187caf181e50002004c1ff806f022e014c031840107ea08d405980bf80e61ef446840b38c3e01fc0ab801101d602cc18889bc8167000405980bf05a23f92056c6db0db20bea02cc61f07fe187c2238059043e088492e800d04c2008442d82cd004d016630f807f02ae000402a8097012a0c141fa84010022578c0f2860f062e02b426c811500b22334104885b022202c47798777058a1714484823a8223098412e820f00d6009a02cc097012a0fd4200842f24ba2b2421c83b504c209742be85eb00d60162056c3170c3e01fc0ab800100aa025c18283f50802310430e80112bc610bc07581e50c1e05ec0b9850109b2112446682090b2204bc05682870222097c0be828b0ece3bca088d3f917a902b60978287154a55740568bb28203078c93293d081d7431430f80eb0202044410f925d02560ffc010800d0116098442d82cd007504ae1ff8ef2822304ac30780eb002600041fa83ff0802423c83d90a30b9e04347ca8111034d04ae07581012152004c30f821f088e49741ff88cc81d704fc0758011026204ac1ea81af02020794123861f0432025422583ff08020884af1805d2402493c11a87bd08fe0e4209fc0eb027e00441bb413f820200ec09892b281d704040d780ea8263183c0f28101025604fc01d85cf0b3a04c4000877318ee210c3ca86df05a60b440a781711dc253847f3414f857206bc0a7816129ce44f20a7c155002204041bb8219011e031402e8220826300042e7859d0ee631dc0988842827f173c2ce82590ee631dc42182cb02631e5436f8072825704ac1fa861e825706bc0958ffd02020412095c10105a2460a080cc2d00aa079430782470c3e0fd40808d71025648048f3907b0b9e1dcc63b88431eb61e5408593c91fcd04ae080861f0802091c0f2812b2152493c3de848f021e4062095c1011ae2187c1fa8401048e183c0958d350ee6159c915910d0db6097c01d412b8202091c0f288430f2a1b7c095911b04263bca095c4310203578c30f807f07ea100404b80950022004c107808b04ba098401d806bac3a0cf41a08e7f02f205ec12a83530efa01aa075c0530441030692e911304f502fe000820c816f26c4014407380e600ac05f917320a607fc8ba86130182187c0c782190002200c0d6810d08ae051c00584bf27921e3c957878b0fe2002c8b780b722ea184c829800112c2159c2b5856d0d9e1a4c22e847f0cd6269a060d17322ea414c0ff80011006043400593c90f1e4abcae783f522d5002620385cf03fe00040048960817f004c01540738056004c01580c107fe00da02bc073101a2fc2021c1e5026100de1fc94e101d646848c88037078a460201bd4e120be0434005918723220b5c0c3807d006e4684021961900be23ac0f280630226040405f8207048e015c2148ad3065a08f2075c10d001603aca5d849b255615d4475810d29c2010c201812b0c3e2fc421380cb024104ae9dd84dd0e261cca075c403021a538417980eb09b2138c30f810d00162fc40738d4f05ba110a075d4e1021a03ac021812b03ca07a41c98c0d11e602e42138a9317e21b5400886288257538402182f3073a184404e93cf066230bc17484e90202018c26940eb8d1a002a060c02b29c204ac086905d00eb0b74005402b80ea3cdc01583ff1e6101d62178f3f1e7a184403a80fe817f16442a481b280eb00ac79880bf110a01d205fc0bf1e7e10bc79e861101fd02fe787802b1e6202fc1fc8f34817f01d406080bf07b23d0205fcf3f017e07d479d40c187aa02fc79d802b1e6220e400393a31a8e101c07584ed038a3ce203ac0bf1e7600ac7988f3f009e1b6c0608f35027e3d042cc814f00ea)))) (q (q (ReplayFast.packedGroup 6 0xdc01a81bd063e007c5dd80190dce1bb4378836d001e0bd40918039014200a40a5807f03ae03540168061008e3e5c80c81ff0b86063a030c0d5006a0c1425d80cd0e82046cb0a4047805209c402380c90999011e006933302ce07fc1674039a4b24b0405e8107072e077a01bc36d003e043c043401f801e00e412f8047012a14e40118029063e007c7278a81250a09d406d84d902f60bbc0dc81d901e211ac8228e4f006e0fe47c6401f8cca007c17a82a8808f00e412f8061005214e47279285008e09d2030c03904be199432e8029024a209c9428047814e3c24030403f801e098a01cc0950a724d0c01c824b005100e606c800f004f0034101830c803b3bcc01382bf0475003e130801d0102003cb06865d007200fc00e8261001e14e49a1825d0102023cb068039015e09d4023808b07f202d400985392c1a534410f9411268617042bd827501b202cc49c83b3110e00341828317043902ce00683ef05fa02ca05ac5392c1a19742d380d903ba06ac09683e7001a02ce11b800d00262fc470683af027224f2057c65d0b4e02bc1fc81ad0b7e06ac1f3925c815f197401fc03f11ad00e6006801d04c2003c29c9343008e5834a68865d0b4e020406c825d07ea00dc01c81d503a6083c0e7888702d2127c11b8c2501a60d3c5d54039ac1a169c32e8539268600dca68808104ea003492d842f0c86036401c964f015e1114b1f824d026e0c1451640af89c601e6006844c8073003449c84d5089900de0ee85e10355007612e804704c200dc047809700f202bc00681b7003a08fcb0e802d039e00e2057c079012e0226006960480f302bc0598089006e09741308247007604dc108804f09f2184c2c883cf012243c41fa8d35234e20e403c928d000e54d49d183c904ca101c28491a4815f022401b825d04c2083c10a80b5009e00ec05783cf21e2114486140b5801a011c01b81b7012e083c11f40b3801a025c0448037036e011c13080b5041e08fc05940b58026003404b808f011200dc0db800f04ba011c13081bb047e5814b0e81cf003a00e401640b3885e085470640af879e071a01cc2550071022600784b1011200dc0db8047290902262018089001e098404b84e5012700343bd963f049208dcb0295948113098412e8037036e003c023808b01122afc107848c8113003401b825d003a098404481b7008e0ffc0478097005a016c06388c9047e58740e78039a79a1b240d54037a61a00a425c800f04ba011c130808b006e1f7c2b88039097a022c0098401012500e606592d525a22aec41a8639028900de01b825d0972003c23f82610116091c611817102c6090c160803923ae02ec87d4037801a052c3278a0e801f025c006800f0b4e097402382610116023c0598081006e02d433686330c6a02bc6a6889302d502be006816b003a06f405740b58972003a059c00f008e5344006800f08260984045808f04ba011cb3a866b125618cc0b5801d037a0c74057c013269e054201bc0810b4e00da007c00f012e022c043c00d02960284329817101aa01fe03f800d05320a5c4f1407f801a08c2007c00d00fe025c12e804704c2022c0db800f041e005c13a88af047e00ec04380b3001a19543298a70810f475c87d84512195005e0068237016e09a2007c00d0026098404b825d01164d3c358800f04d205aca558086801f025c007825d04c2022c942871f115e0d04290961d015e0ffc2008016815f471c16a915c80ff003404b825d04c2022c0118081015e150418e8013080637bc358840109be05acb0e8273286a09b2007c00d00fe0984045800f01b2020405a8237016f1e9492d40b5801a09749c280b717e1003e007807f04ba011c130808b012e021c0db842f25060502043c00d2c0a0bb411b400f812e0034045826104ba01fc01480b5016e03ec1328047048e023c007961d23ae43ec30b930d010e46cc1fd87a12381003e31d930d001a00a419d93850046003c13a81a1107e243c38889a6801f00a42178609001d02de13086ee816b00340a5825d00524e14011826106ca05dc15e82970532025c4f1966d0a2a283c96d946f0ed20d2c51b407f801a097405a8268802f01fc00b40b5a70a047a00bc00d015e098437d809d04d202cc00b872f0c460a7452940b3801a0974134809d036e011c107838f05520a7419a40af994e098437d825d0116004c04b8353063a137c5c2407f84c2022c04382610df60974045809706a500de98a866c8013167430b842f00021014004803724561dcc4218795279204348094037885e10140048f7b0b3a00cc057878f255e0fe4006861706d6000400680970ee634d42b389e322160d7c12f91bc801300245f58009078a2fdc90e810d05ba3fc2004c00d17ee185c0ff818f035e0f441fc803704363db4004925c806f10bc086811701fa00da035c06b214a428c3098117001a010c0c794e120b2041407e406b9df2428c1e883ff212d0196045806b2ace0192035c08b019e01ac0c9807f0166043c11080ff2b1e00a402d822d1a520ae48a640b380fe022c920810f01fe0b4cac7407f862a022c1e78f7100c901ae006808b00d607fc30c815d031d01ae045807f00d62f1a03fc08b07f2100c5fb807f00d6003415184b324aa493c9178f7f06b600cc0ba87932492207424184ed013a10f428d407f97ee0a8c04b840307f2) (q (ReplayFast.packedGroup 6 0x10c273819d06e60ddc197832d011e0254087819f037a062c03080ab09c6005a030c19f037a062c04d800909c6137423c88d90b6e018417782a5062e24da030c09d053a0cca01bc2b3006d017e349805e80bb01e40d6405990b6008415d823a80af0b440d1404b80c6417403a91a2808700140ed40279116216a00ec60b0156065a008c357030a1fb416a8a48801b08b401f40058a66003400294ad0e9a06743d693fb05fa1be435e856309ba00fca7d8095001e102c008815d003a04dc4a480e8803b045c02c4011826a009a006c1f1000a020427194ad0e9a067437d86f92686503491884c517761aec13f85a501b6111472980c104ea4a140e580a3055e51c400e4005800a0034271874d0d9e045c27384dd021e50d40a687ad000200440f28317041e02c477988cd10b60b7441885c50ba21c64069828a8023138c00680050f5a1374a1a810f022e06740508bc900fd0016273874d001a138c087819d000a1bcc727838104ea005a002d4ad088a1d3400684dd033e138c08794ad033a190c08b8305085e014400881230e3219cc4ab800502561cf434d885310121fbc02185f31e360ab2021c12b053a27ba008c019022e1c9452b807b0435003627194ad0e9a003427384dd0f5a004422280430dce12a409b805124e2041c010810d181a0f92021c19d0e9a003400894ad088a0d8c3798e4f09c60e040308095001e09d4084812080234d84434801926b10036a56819d002200340a487ad088a018402b81cf09c606745518109002d00363d680430022012c3a686e7044a003402e81cd033e129a006c74d0022010c373822503c600d4025806503ca138c0cf84dd286a003413883bd000205b4010806d002602fa025c74d0dce089401a84e3033a4b040f1819f09ba0434006827100960882032c035008606a408d40118086138c3a6819d00ca1b9c112852d0392562c960801080cb010c3a686f30d82181c93987ad00ca49c461a802080cb52b43a6819d2706158c0f0404381da010a02bc74d033a0904a1089108087010c17f80190e9a1bcc093874d0de61aec35e819f0232004c61a829b0f5a16aa021c19d0ce61a1417c8057008601fc2b0805f8b9203da02bc0650e4a1a3c0e581d100ae4d642d285a700be0be40cf82e30efe138ca56874d019e4ccc22280e480cb015c9ac85a70209017e9ac80570b4e072c271819d020a002c06780d501f9015e9ac86850d1213c2024c0d50aed010e07080c7039609f201bcf9505aa42aa016c2a11fcd0036376871880130ffc1cc800904d60fe42018001006e003425884b309362fbc144845b005a3adc1cc826b07f2010c7fc8f8f200e400436a877709da07da021c3f905ba4a3c845909506061e42016d229213a490c0bf8170801b0124941803700120ffc1cc85a5062a0034ab38d2105ba5562006c39900120ffc18a803707f2100c04e848b13524da2004c0370012015c1fc840307fe012400680970e52037c2558429005a043427e402d8052017c05a87a30125003600080dc801300041fc83ff0012036c214800c80132fdc27183ff0f5a0fe4a71802d0ae201ac07f8009021a0192004c05708060ffc04283c507a200240e289070a4d002602b840307fe02d40c38043015a002490d406ba9c615c41ff840307f2050202bc04907fe100c1fc803700aa2fdc0358057015212ac09c806501d6086c03b845506320cda03bc21b07a62cea02bc39900da04342558057028610a40738117022601cc052807708aa58ac47584d903e60272035cbf700aa025c12f83ff006e00041fc87ad01f60434021814300d6164c004802d0daa05c460e85e91072210c94680070f2a4f24849938b207a09946a3851101f900b60168a0301e101ae5fb80fb021a00dc20182fb017201ac0a28f9681732fdc07d82fb021a100c0a583c505ba3fd480a88eb05e202e20a5d24f2032051624880b881f705143d68bf707fe100c07880fb006e130c05a414587fe00dc07d821b08060fe45fb87ad0852497405a802c80130fe4201800900d503ee1ff8403006e01545fb87ad00ca03ec0a182790255050e487956705ba3482042c08512b1050626e93bb0e2e58aa042c0850db21b6c92a40b586b615e436a83c680c31d34488405f80be10fc220806080bf02d421e8a6a803700d400d842909d201dc02f40f786ce04aa02fc01b084a133c1c4401b8a7200d4a158bbb0a5205040a183890036133c1dd401b8dd61b942948539006a50ac0a0801b0a66017c03480f709d1006e1f7801b0a99050e20f8ac32a3505061fb83f303590036006846280af003402b413f801a0c3209dc00d0491029600680a4827300340a14131801a04ea097c00d093d04b60068d0a813b003404e412b801a063a094c00d06d504960068360823f003429e411b801a1c42088c00d08b102a600680a8821700341014107801a240207fc00d023d037600680dc81fb003411b40fb801a283a078c00d0ef503ae00687008143003405040e1801a052a06dc00d2ae5034e0069028819f003413440c9801a58fa063c00d24b502f60068ba48177003452c40b7801a2ed205ac00d14dd02ce0068a20815f00345d740a7801a2a82043c00d170d01860068c36808f00345db4039801a2ea201bc00f250d00b6006822e803f097c01b803500320c7c00f82230051007e006808f012a) (ReplayFast.packedGroup 6 0xb613280c68057000445040298002559a012c0012a95007e00093328033000482d4017800242a2008c0011de900360008f94801708b400240078002418a001c0f3000300c40008003008206bc005812b0092184c0124001800607c4087800103fa07fc00840018002000c0958031005600a430980168003000c00f8097001200c4000800302560c14021829d11c900060008003001606bc003880f004605c488c87bc8007000c0d7800d0441005e00581af021e09da006c031002e003400081e50016000c0d7821b00222b7c3de83cd003214dc200845702cd005e018800d0002002c0d78011002e1674019878f07fe0fe495785370f6225a200bc00b22a5003600b80090062002c01c83cf001900ae15f80f88053002c89982d71f69005e02a81e500120004018802918e21aac0d7800301624b243c792af0f261f542cb825f00560b1401683cf0736005c767819b194100b6005862d14fe3e9a015c1af000602c42cb800b005a0f3c015402d801618b453f90e280573b44793848f073500a60058003035e230200cc00b0006026200bc00b00063caa008c00b0006057a006c00b0006013c16b82bf1da1002e0048003035e0044005810f001a082c16b81ee801b00640f88019002e0044001800d023e0d1c09f40198022005c00c81af00062a6462a800d00a9006600880190062000c0d783e3041600ec82586130255006600b8011000606bc54c821b039a0064a2e86390189002e00880310015005e0148031035e000c00b8011043621fc4984019800606bc1f1808d15c1002e00180570056002c16b805322b1005e00181af044200a2008c031002200b4638801700320444355898906ba323c1828635068a045408184d9007a29cc028812b01d60a744e3403da56a000c0d7821b12ae1ee45208736805b004431a8019000606bc110813d008612d426d804c80230004016801100b60f4c02d8003035e01141e7805f0f7a018c16e803c80bf11fc4aa8836808b000c0d78b81008a1ef401e81ed05ba3b32022c47f12aa3d5a016c011008a00b402d83d10122000c0d7805d04360bbc92e933b0759017602f80e080b7000c567404580063b5c16e8f5e8083000c0fe81fb0055004600181af07160acc00582dd00820f3c8d040038062000ca7080108007045c0018057035e002c16b80d712ea457420080ee802300c400183e3035e0044000818700b60ca45a581a305ba00ec1e58401238d000e0188002800f0b743e14003822e000c036839900e653841594003822e00c4001801100aa011402480f7026e01741e0825f07ba001a02ec06d0e5a01ca022c1af0006048401a802300aa012409b825f00c20f741e080078efe002c162911e800700c4000801100ba006402a825f00d619ac23f84e30f7a0114014813700da01cc1688fa71fd23f9c30980010022093c41c884304a6001c3ca81ad25920fd403c800303863f7a035c05d0032015412f8061004604dc0008011035e1ef4047809708fe0a541b98833054a0eac56b9385025a06b2030c69300aa01b403982d11fd23f9c7d385d10c260004008856b049e025c96488390a42000c115405d8002004403681af0b460acc025800b00e6015419482dd279246743c792af04be100487789530c2e093a01cc1af0071016e0d78a3080af0b2c02b4049835e1d6c4c2404780c227d2022d38500b6017201cc03905ae263201cc2c7034500460f28c3500a1001602280390e8a011c0028011062203c407e937f0f8a213c27740118022031a023c011008e01d45d84047808a0c4401c874501fa4dfc3e388290d8e0322022c011033a011406c8077176501160ce801100d60322008c047002203640424011808e0124043807b00220114512851713ad00460238049010e01ec01c843d03321d140149687105a1f240088045144a275c50e8185060a57c45098685002a026c0188092810f00e400090f28023012403d8039008e10f414e8a250022275a03dc0350a25012601c8047087a1d14097807b01021d2401a809f068a275c08e804906f21c0c50e81590aba142c41093a10f760aec96b4085810601ea023c039053a139c50f4045853a00e60598039008e027c0228071014d011605b8039008e001405781b5016500e6367803900ee02bc0ce80a706be01dc05780b70166137409d8311082a02f201cc0290116021c18b873b0d9e02cc0ca812909ce021434280af014e01ec00a843f002200e436580450126026e047829481271a140148317002a0a345ed80f50202145c26f84e504020b8c1bc813301aa19541df8498808b00a407a8045064a1494071408b8166065404580b70cf60632045c4e70d9e021405380b3015e10fc1838184810b020c0ce80af00f701ec023829d144901ee097807b010a02cc053843f26bd021614e812f13ae10f49af407b812e191c03b4075816e0a7403a407780ea01ac14e804680eb288c059873d062201d44eb937f0f8e20a4363407580d60364512406b80d601d400089fc80eb01ac5118311012e56ac4eb406b824a01ac14e80a680d752d406340639f2a3e7c0f58ee0806300c4087808b00c6043409e4063804600bc03280e10e82062403f835726fe018c095806524da271a032c297053a04aa01bc0370739018e0178061800a27ec3e2884f0322017c141853513e613544f84017800a))) (q (ReplayFast.packedGroup 4 0x1408b802a8003002409b80050052000c0d6814724ba115c26c84dd013a000400f801b0cd500161ff8005048e001c10d80b1008200942008069286a497422b841917f61344267841b003e025404b808f0522004c00580cd04aa005412f8277009a184c1e78dcd00210056175803e801718d417780451716002c56b4013918204540614007822e00161ff8221000601f420082950026010c03c8015000e0014188802c802b000c0a3888d01de133c26c81230cd5004e02581210196000425e809d0c2600da001c023063a137c2728003026e50d40038ca705c20292003c04900260082001c0070006088427384df0226051c05281ad000a01e2001c003000f118409b80130062139426f9435004e016401a8412800704dc110806f000e020461f803f002a347402880030106013a00ac221026e01bc0038c3f052a00fc551868509ea005452a806700a6103a003c221003a00f42b881e7007a1a04110806f026e00cc068857d0ae234740ae84e5000e19bc7c6401d8442007408980a4803b4de4003c15d09ca137c23c8147035a00e4200801e8007000c01d83c1000d001600e800480a70994a01405184ca0912027c265011100060008990809b00044b5404980022342022c26510fd01060008ef2807b09941d5403984ca033a019c26517cd) (q (ReplayFast.packedGroup 1 0x1fc09880d50506027426c80ba800f003c000812b01c21d040328003005e001400b861700e2042c03f955d008e4dfa002c05d000300c400780090002) (ReplayFast.packedGroup 0 0x2a800f0002001c14c800300ca038401780050032043c038800d0216)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37409 : (runProg 6 (evenMask 217) (s37409,get4 s37409 0) p37409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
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
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h36 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7152,(R u1 Z3 1)⟩,⟨Z984,(R Z4787 u72 72),(R (R Z7766 u116 116) u118 118),Z984⟩,⟨(R u102 (R u70 Z1965 70) 102),Z5842,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R u127 Z2841 127),Z6504,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z3984 u72 72),Z7258,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5069,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2141,Z6000,Z2141,Z2141⟩,⟨(R u127 Z3049 127),Z6631,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4296,Z7449,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1392,Z5246,Z1392,Z1392⟩,⟨Z2345,Z6191,Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z6764,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4638,Z7659,(R u79 Z751 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z5417,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u113 Z2533 113),Z6320,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z6882 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,Z7177,(R u65 Z27 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4810 u72 72),(R Z7795 u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2016,Z5858,Z2016,Z2016⟩,⟨(R (R Z2909 u88 88) u118 118),Z6539,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4032 u72 72),Z7282,(R u15 Z320 15)⟩,⟨Z1235,Z5099,Z1235,Z1235⟩,⟨Z2168,Z6102,Z2168,Z2168⟩,⟨(R Z3097 u44 44),(R Z6664 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4340,Z7571,(R u15 Z634 15)⟩,⟨Z1447,Z5303,Z1447,Z1447⟩,⟨Z2377,Z6218,Z2377,Z2377⟩,⟨(R u127 Z3255 127),Z6808,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4670,(R Z7686 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1757 102),Z5493,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2550 49),Z6408,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z7067,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,Z7216,(R u65 Z64 65)⟩,⟨Z1072,(R Z4879 u72 72),(R Z7831 u116 116),Z1072⟩,⟨(R u36 Z2049 36),Z5907,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2961,Z6567,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z4140,Z7342,(R u65 Z441 65)⟩,⟨(R u26 Z1294 26),Z5177,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2209,Z6130,Z2209,Z2209⟩,⟨(R u127 Z3154 127),(R Z6707 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4440,Z7596,(R Z695 u6 6)⟩,⟨Z1497,Z5323,Z1497,Z1497⟩,⟨Z2397,Z6250,Z2397,Z2397⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6828,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z914 u90 90),Z4710,Z7711,(R Z914 u90 90)⟩,⟨(R u36 Z1821 36),Z5636,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2645 u116 116),(R Z6443 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3614,Z7112,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,Z7238,(R u65 Z126 65)⟩,⟨(R u70 Z1119 70),(R Z4895 u72 72),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2109,Z5979,Z2109,Z2109⟩,⟨Z3003,(R Z6596 u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u76 Z500 76),Z4194,Z7411,(R u76 Z500 76)⟩,⟨(R u26 Z1311 26),Z5201,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u108 Z2280 108),(R Z6159 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3201,(R Z6745 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z727 15),Z4492,Z7639,(R u15 Z727 15)⟩,⟨(R u26 Z1518 26),Z5397,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u108 Z2491 108),(R Z6282 u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3326,Z6849,Z3326,Z3326⟩⟩,⟨⟨Z967,(R Z4764 u72 72),(R Z7739 u118 118),Z967⟩,⟨(R Z1896 u38 38),Z5822,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2750 u118 118),Z6471,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3663,Z7130,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3722,Z7157,(R u1 Z7 1)⟩,⟨(R u24 Z988 24),(R Z4794 u72 72),Z7776,(R u24 Z988 24)⟩,⟨Z1978,Z5846,Z1978,Z1978⟩,⟨(R u127 Z2850 127),(R Z6522 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3992 u72 72),Z7264,(R u65 Z239 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5073,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2145,Z6008,Z2145,Z2145⟩,⟨(R u127 Z3057 127),Z6640,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4302,(R Z7459 u118 118),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u26 Z1398 26),Z5285,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2351,Z6196,Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z6776 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4648,Z7667,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5441,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6338 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,Z7042,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R Z7186 u118 118),(R u65 Z31 65)⟩,⟨Z1046,(R Z4832 u72 72),Z7802,Z1046⟩,⟨Z2027,Z5863,Z2027,Z2027⟩,⟨(R u49 Z2920 49),Z6546,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4040 u72 72),(R (R Z7290 u116 116) u118 118),(R u79 Z344 79)⟩,⟨Z1277,Z5120,Z1277,Z1277⟩,⟨Z2172,Z6108,Z2172,Z2172⟩,⟨Z3110,Z6671,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z648 79),Z4348,Z7577,(R u79 Z648 79)⟩,⟨(R Z1470 u31 31),Z5307,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u102 Z2382 102),(R Z6224 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3259 127),(R Z6815 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4680,Z7690,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1770 36),Z5500,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2577 113),Z6414,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3525,Z7095,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3848,Z7223,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1077 24),(R Z4883 u72 72),(R (R Z7840 u116 116) u118 118),(R u24 Z1077 24)⟩,⟨Z2064,Z5958,Z2064,Z2064⟩,⟨Z2971,Z6572,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z450 65),Z4160,(R Z7350 u116 116),(R u65 Z450 65)⟩,⟨(R u26 Z1298 26),Z5183,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 Z2217 108),Z6136,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3165 127),(R Z6712 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z703,Z4450,(R Z7609 u116 116),Z703⟩,⟨(R u32 Z1502 32),Z5345,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6255,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),Z6832,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z941,Z4720,(R Z7720 u116 116),Z941⟩,⟨(R u36 Z1828 36),Z5650,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2667 36),Z6450,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3619,Z7117,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,Z7242,(R u65 Z130 65)⟩,⟨(R Z1155 u31 31),(R Z4899 u72 72),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2116,Z5984,Z2116,Z2116⟩,⟨(R Z3013 u90 90),Z6603,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4224,Z7430,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1363 u31 31),Z5205,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6164 u118 118),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3213,Z6749,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z732 15),Z4504,Z7643,(R u15 Z732 15)⟩,⟨Z1535,Z5401,Z1535,Z1535⟩,⟨(R u49 Z2511 49),(R Z6287 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3393,(R Z6854 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z972,(R Z4768 u72 72),(R Z7746 u118 118),Z972⟩,⟨(R u102 Z1901 102),Z5826,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2776 u38 38),(R Z6482 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3680,(R Z7135 u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z7162,(R u65 Z19 65)⟩,⟨Z999,(R Z4798 u72 72),Z7781,Z999⟩,⟨Z1999,Z5850,Z1999,Z1999⟩,⟨Z2871,(R Z6527 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u70 Z290 70),(R Z4004 u72 72),(R Z7270 u118 118),(R u70 Z290 70)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5084,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2155,(R Z6019 u116 116),Z2155,Z2155⟩,⟨Z3068,(R Z6646 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z608 76),Z4308,(R Z7471 u116 116),(R u76 Z608 76)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5293,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2358,Z6203,Z2358,Z2358⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6782,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4656,Z7672,(R u32 (R u15 Z761 15) 32)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5452,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6343 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3493,Z7047,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,Z7192,(R u1 Z37 1)⟩,⟨Z1053,(R Z4842 u72 72),(R Z7816 u116 116),Z1053⟩,⟨(R u36 Z2035 36),Z5867,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2943 113),Z6556,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z375 u6 6),(R Z4044 u72 72),Z7320,(R Z375 u6 6)⟩,⟨(R Z1285 u90 90),Z5136,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2176 108),Z6119,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3124,(R Z6695 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4358,(R Z7585 u116 116),(R u79 Z659 79)⟩,⟨Z1480,Z5311,Z1480,Z1480⟩,⟨Z2386,Z6231,Z2386,Z2386⟩,⟨(R u127 Z3263 127),Z6819,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u26 Z875 26),Z4690,(R Z7695 u118 118),(R u26 Z875 26)⟩,⟨Z1809,Z5504,Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z6422,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,Z7100,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7227,Z88⟩,⟨Z1085,(R Z4887 u72 72),(R Z7850 u116 116),Z1085⟩,⟨Z2084,Z5963,Z2084,Z2084⟩,⟨Z2979,Z6579,Z2979,Z2979⟩⟩,⟨⟨(R u26 Z465 26),Z4168,(R Z7359 u116 116),(R u26 Z465 26)⟩,⟨(R u26 Z1302 26),Z5187,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 Z2224 108),Z6144,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3185,Z6735,Z3185,Z3185⟩⟩,⟨⟨Z709,Z4464,(R Z7628 u118 118),Z709⟩,⟨(R u26 Z1507 26),Z5356,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6263,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z6838,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z951,Z4732,Z7729,Z951⟩,⟨(R u36 Z1837 36),Z5695,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2707 49),Z6456,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,Z7121,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3886,Z7247,(R u76 Z181 76)⟩,⟨Z1174,(R Z4903 u72 72),Z1174,Z1174⟩,⟨Z2125,Z5990,Z2125,Z2125⟩,⟨(R Z3017 u90 90),(R Z6618 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4240,Z7434,(R u79 Z550 79)⟩,⟨Z1371,Z5216,Z1371,Z1371⟩,⟨Z2312,Z6170,Z2312,Z2312⟩,⟨Z3222,Z6754,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),Z4622,Z7648,(R u79 Z742 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5405,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2525 113),Z6298,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3415,(R Z6866 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u24 Z976 24),(R Z4777 u72 72),(R Z7751 u116 116),(R u24 Z976 24)⟩,⟨(R u102 Z1951 102),Z5832,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2806,(R Z6487 u118 118),Z2806,Z2806⟩,⟨Z3697,Z7141,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R (R Z7170 u116 116) u118 118),(R u65 Z23 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4806 u72 72),(R Z7791 u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2009,Z5854,Z2009,Z2009⟩,⟨(R u24 Z2878 24),Z6534,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),(R Z4024 u72 72),(R Z7275 u116 116),(R (R u70 Z294 70) u72 72)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5090,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R Z2162 u44 44),(R Z6024 u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3093,Z6651,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z612 76),Z4320,(R Z7488 u118 118),(R u76 Z612 76)⟩,⟨Z1429,Z5297,Z1429,Z1429⟩,⟨Z2367,Z6208,Z2367,Z2367⟩,⟨(R u127 Z3251 127),(R Z6790 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4662,(R Z7682 u116 116),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1712,Z5488,Z1712,Z1712⟩,⟨(R u49 Z2546 49),Z6402,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,Z7052,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R Z7199 u116 116),(R u1 Z44 1)⟩,⟨Z1064,(R Z4847 u72 72),(R Z7827 u116 116),Z1064⟩,⟨Z2039,Z5871,Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R Z6562 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4128,Z7336,(R u1 Z426 1)⟩,⟨(R u26 Z1290 26),Z5173,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2181,Z6124,Z2181,Z2181⟩,⟨(R u63 Z3140 63),(R (R Z6702 u116 116) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,Z4366,Z7590,Z690⟩,⟨Z1491,Z5319,Z1491,Z1491⟩,⟨(R u102 Z2391 102),Z6243,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3267 63),Z6823,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z906,Z4700,(R Z7702 u116 116),Z906⟩,⟨(R Z1814 u100 100),Z5508,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6438 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3579,Z7108,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,Z7234,(R u65 Z115 65)⟩,⟨Z1094,(R Z4891 u72 72),Z1094,Z1094⟩,⟨Z2104,Z5968,Z2104,Z2104⟩,⟨Z2992,(R Z6590 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z486 76),Z4180,Z7382,(R u76 Z486 76)⟩,⟨(R u26 Z1306 26),Z5192,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6154,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3196,Z6739,Z3196,Z3196⟩⟩,⟨⟨Z716,Z4484,Z7633,Z716⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5392,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R Z2476 u44 44),Z6268,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3320,Z6844,Z3320,Z3320⟩⟩,⟨⟨Z961,(R Z4755 u72 72),Z7734,Z961⟩,⟨Z1886,Z5818,Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6464,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,(R Z7126 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3970,Z7253,(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),Z5061,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2133,Z5995,Z2133,Z2133⟩,⟨(R u63 Z3024 63),(R Z6624 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4254,(R Z7442 u118 118),(R u79 Z557 79)⟩,⟨Z1382,Z5221,Z1382,Z1382⟩,⟨Z2340,Z6184,Z2340,Z2340⟩,⟨(R Z3227 u118 118),Z6760,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4630,Z7653,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5412,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),Z6311,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,Z6873,Z3451,Z3451⟩⟩,⟨⟨Z980,(R Z4782 u72 72),(R Z7756 u116 116),Z980⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5836,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u63 Z2826 63),Z6494,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3704,Z7145,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7154,(R u1 Z4 1)⟩,⟨Z985,(R Z4791 u72 72),(R Z7767 u116 116),Z985⟩,⟨(R u102 (R u70 Z1968 70) 102),Z5843,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u127 Z2846 127),Z6508,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3986 u72 72),Z7261,(R u65 Z232 65)⟩,⟨(R u24 Z1188 24),Z5070,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2142,Z6003,Z2142,Z2142⟩,⟨(R u127 Z3050 127),Z6632,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4298,(R Z7450 u116 116),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1393,Z5255,Z1393,Z1393⟩,⟨Z2347,Z6192,Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z6767,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4640,(R Z7664 u116 116),(R u79 Z752 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z5436,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u113 Z2534 113),Z6323,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z6883 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,Z7181,(R u65 Z28 65)⟩,⟨Z1023,(R Z4811 u72 72),(R Z7796 u118 118),Z1023⟩,⟨Z2019,Z5859,Z2019,Z2019⟩,⟨(R (R Z2910 u88 88) u116 116),Z6540,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4034 u72 72),(R Z7287 u116 116),(R u79 Z340 79)⟩,⟨(R u26 Z1236 26),Z5100,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2169,Z6103,Z2169,Z2169⟩,⟨(R u108 Z3100 108),(R Z6667 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4342,Z7574,(R u79 Z645 79)⟩,⟨Z1452,Z5304,Z1452,Z1452⟩,⟨Z2378,Z6219,Z2378,Z2378⟩,⟨(R u127 Z3256 127),Z6809,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4672,(R Z7687 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1758,Z5495,Z1758,Z1758⟩,⟨(R u49 Z2551 49),Z6410,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3519,Z7070,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,Z7217,(R u65 Z65 65)⟩,⟨Z1074,(R Z4880 u72 72),(R Z7832 u118 118),Z1074⟩,⟨Z2050,Z5915,Z2050,Z2050⟩,⟨Z2965,Z6568,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4142,Z7343,(R u65 Z446 65)⟩,⟨(R u26 Z1295 26),Z5178,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2210 u44 44),Z6131,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3162 127),(R Z6708 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4442,Z7598,(R Z696 u6 6)⟩,⟨Z1499,Z5324,Z1499,Z1499⟩,⟨Z2401,Z6251,Z2401,Z2401⟩,⟨(R u63 Z3272 63),Z6829,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z915 u90 90),Z4712,(R Z7715 u116 116),(R Z915 u90 90)⟩,⟨(R u36 Z1822 36),Z5639,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2664 36),(R Z6444 u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3615,Z7114,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,Z7239,(R u65 Z127 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4896 u72 72),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2110,Z5980,Z2110,Z2110⟩,⟨Z3005,Z6599,Z3005,Z3005⟩⟩,⟨⟨(R Z510 u90 90),Z4196,Z7413,(R Z510 u90 90)⟩,⟨Z1341,Z5202,Z1341,Z1341⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6160 u116 116),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3203,(R Z6746 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z728 15),Z4494,(R Z7640 u116 116),(R u15 Z728 15)⟩,⟨(R u26 Z1519 26),Z5398,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u108 Z2498 108),(R Z6283 u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3327,Z6850,Z3327,Z3327⟩⟩,⟨⟨Z969,(R Z4765 u72 72),Z7740,Z969⟩,⟨Z1897,Z5823,Z1897,Z1897⟩,⟨Z2764,Z6472,Z2764,Z2764⟩,⟨Z3665,Z7131,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3724,Z7159,(R u1 Z8 1)⟩,⟨(R u24 Z989 24),(R Z4795 u72 72),Z7778,(R u24 Z989 24)⟩,⟨Z1980,Z5847,Z1980,Z1980⟩,⟨(R u127 Z2852 127),(R Z6523 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 Z281 70),(R Z3998 u72 72),Z7265,(R u70 Z281 70)⟩,⟨(R u24 Z1192 24),Z5075,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2146,Z6015,Z2146,Z2146⟩,⟨(R u127 Z3061 127),(R Z6642 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4303,Z7464,(R u76 Z605 76)⟩,⟨(R u32 Z1401 32),Z5288,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2352,Z6198,Z2352,Z2352⟩,⟨(R u63 Z3239 63),(R Z6777 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4650,Z7669,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5449,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6339 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,Z7043,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7187,(R u65 Z32 65)⟩,⟨Z1048,(R Z4834 u72 72),(R Z7812 u116 116),Z1048⟩,⟨Z2028,Z5864,Z2028,Z2028⟩,⟨(R u49 Z2921 49),Z6547,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4041 u72 72),(R Z7291 u116 116),(R u79 Z346 79)⟩,⟨Z1280,Z5121,Z1280,Z1280⟩,⟨(R u108 Z2173 108),Z6110,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3113 108),Z6672,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4350,Z7578,(R u79 Z656 79)⟩,⟨(R Z1471 u31 31),Z5308,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u102 Z2383 102),(R Z6226 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3260 127),(R Z6816 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4682,Z7691,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1784,Z5501,Z1784,Z1784⟩,⟨(R (R Z2593 u116 116) u118 118),Z6416,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3536,Z7096,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7224 u116 116),(R u65 Z69 65)⟩,⟨(R u24 Z1078 24),(R Z4884 u72 72),(R Z7841 u116 116),(R u24 Z1078 24)⟩,⟨(R u102 Z2070 102),Z5959,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2976,Z6574,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),Z4162,Z7352,(R u65 Z452 65)⟩,⟨(R u26 Z1299 26),Z5184,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u108 Z2218 108),Z6139,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3166 127),Z6731,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u70 Z705 70),Z4452,Z7611,(R u70 Z705 70)⟩,⟨(R u32 Z1503 32),Z5347,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6256,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),Z6835,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z948,Z4724,Z7722,Z948⟩,⟨(R u36 Z1830 36),Z5651,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2669,Z6452,Z2669,Z2669⟩,⟨Z3620,Z7118,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z7244,Z139⟩,⟨Z1167,(R Z4900 u72 72),Z1167,Z1167⟩,⟨Z2119,Z5986,Z2119,Z2119⟩,⟨(R Z3014 u90 90),Z6607,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4228,(R Z7431 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1364 u31 31),Z5206,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2295,Z6166,Z2295,Z2295⟩,⟨Z3215,Z6751,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z734 15),Z4508,Z7644,(R u15 Z734 15)⟩,⟨Z1536,Z5402,Z1536,Z1536⟩,⟨(R u49 Z2514 49),(R Z6288 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,Z6855,Z3395,Z3395⟩⟩,⟨⟨Z973,(R Z4769 u72 72),Z7747,Z973⟩,⟨(R u102 Z1906 102),Z5827,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2777 u38 38),(R Z6483 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3683,Z7136,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7167 u116 116),(R u65 Z20 65)⟩,⟨Z1004,(R Z4800 u72 72),Z7783,Z1004⟩,⟨Z2001,Z5851,Z2001,Z2001⟩,⟨(R u24 Z2872 24),(R Z6528 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R Z4018 u72 72),Z7271,(R u102 (R u70 Z291 70) 102)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5085,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2156,(R Z6020 u116 116),Z2156,Z2156⟩,⟨Z3071,(R Z6647 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4310,(R Z7472 u118 118),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u26 Z1409 26),Z5294,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2360,Z6204,Z2360,Z2360⟩,⟨(R u127 Z3248 127),Z6783,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4658,Z7674,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5481,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6344 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,Z7049,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,Z7193,(R u1 Z38 1)⟩,⟨Z1057,(R Z4843 u72 72),(R Z7817 u118 118),Z1057⟩,⟨(R u36 Z2036 36),Z5868,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2946 113),(R Z6558 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,(R Z4046 u72 72),Z7332,Z406⟩,⟨(R Z1286 u90 90),Z5137,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2177 108),Z6120,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3125 63),(R Z6696 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4360,(R Z7586 u118 118),(R u79 Z660 79)⟩,⟨Z1481,Z5312,Z1481,Z1481⟩,⟨(R u102 Z2388 102),Z6232,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3264,Z6820,Z3264,Z3264⟩⟩,⟨⟨Z887,Z4692,Z7696,Z887⟩,⟨Z1810,Z5505,Z1810,Z1810⟩,⟨(R u49 Z2608 49),Z6428,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3574,(R Z7104 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,Z7228,(R u1 Z91 1)⟩,⟨(R u24 Z1087 24),(R Z4888 u72 72),(R Z7851 u118 118),(R u24 Z1087 24)⟩,⟨Z2089,Z5964,Z2089,Z2089⟩,⟨(R u26 Z2981 26),Z6580,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u26 Z476 26),Z4170,(R Z7360 u118 118),(R u26 Z476 26)⟩,⟨(R u26 Z1303 26),Z5188,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2241,Z6146,Z2241,Z2241⟩,⟨Z3191,Z6736,Z3191,Z3191⟩⟩,⟨⟨(R u70 Z711 70),Z4466,(R (R Z7630 u116 116) u118 118),(R u70 Z711 70)⟩,⟨Z1510,Z5360,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6264,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),Z6839,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z952,(R Z4751 u72 72),(R (R Z7730 u116 116) u118 118),Z952⟩,⟨(R (R u36 Z1843 36) u44 44),Z5706,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u49 Z2712 49),Z6459,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3637,Z7122,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3946,Z7248,(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1176 u88 88),Z5057,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2128,Z5991,Z2128,Z2128⟩,⟨Z3018,(R Z6619 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),Z4242,Z7437,(R u79 Z551 79)⟩,⟨Z1375,Z5218,Z1375,Z1375⟩,⟨Z2318,Z6172,Z2318,Z2318⟩,⟨(R Z3224 u118 118),Z6755,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),Z4624,(R Z7649 u116 116),(R u79 Z744 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5408,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),Z6304,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z6867 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u24 Z977 24),(R Z4778 u72 72),(R Z7752 u118 118),(R u24 Z977 24)⟩,⟨(R u102 Z1952 102),Z5833,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2814 63),(R Z6488 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,(R Z7142 u116 116),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3746,(R Z7171 u116 116),(R u65 Z24 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4807 u72 72),(R Z7792 u118 118),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2010,Z5855,Z2010,Z2010⟩,⟨(R (R Z2906 u116 116) u118 118),Z6535,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z300,(R Z4026 u72 72),(R Z7276 u118 118),Z300⟩,⟨(R u24 Z1201 24),Z5094,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 Z2164 108),Z6026,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3094 u44 44),Z6652,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,Z4322,Z7567,Z618⟩,⟨(R u76 Z1430 76),Z5299,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2369 u38 38),Z6210,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3252 127),(R Z6791 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4664,(R Z7683 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1737 u38 38),Z5490,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2547 49),Z6404,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3501,Z7056,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R Z7200 u118 118),(R u1 Z45 1)⟩,⟨Z1065,(R Z4876 u72 72),(R Z7828 u118 118),Z1065⟩,⟨Z2040,Z5872,Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R Z6563 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4130,Z7339,(R u65 Z434 65)⟩,⟨(R u26 Z1291 26),Z5174,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2182,Z6126,Z2182,Z2182⟩,⟨(R u127 Z3151 127),(R (R Z6703 u116 116) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4368,Z7593,(R Z692 u6 6)⟩,⟨Z1494,Z5320,Z1494,Z1494⟩,⟨(R u102 Z2392 102),Z6244,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6825,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z909,Z4704,(R Z7703 u118 118),Z909⟩,⟨(R Z1815 u100 100),Z5633,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6439 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,Z7109,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R Z7235 u116 116),(R u65 Z116 65)⟩,⟨Z1107,(R Z4892 u72 72),Z1107,Z1107⟩,⟨Z2105,Z5971,Z2105,Z2105⟩,⟨Z2994,(R Z6591 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z489 76),Z4184,(R Z7392 u116 116),(R u76 Z489 76)⟩,⟨(R u26 Z1307 26),Z5193,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u108 Z2274 108),Z6155,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3197,Z6741,Z3197,Z3197⟩⟩,⟨⟨(R u70 Z717 70),Z4486,Z7634,(R u70 Z717 70)⟩,⟨(R u32 Z1514 32),Z5393,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2477 u44 44),Z6272,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3322,(R Z6845 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z964,(R Z4760 u72 72),Z7735,Z964⟩,⟨(R Z1892 u38 38),Z5819,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),Z6466,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3645,Z7127,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z3978 u72 72),(R Z7254 u116 116),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1181,Z5065,Z1181,Z1181⟩,⟨Z2134,Z5996,Z2134,Z2134⟩,⟨(R u63 Z3025 63),Z6627,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4256,Z7443,(R u76 Z594 76)⟩,⟨Z1388,Z5235,Z1388,Z1388⟩,⟨Z2342,Z6186,Z2342,Z2342⟩,⟨(R Z3228 u118 118),(R Z6761 u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z748 79),Z4632,Z7654,(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5414,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z6312,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z6878 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u24 Z981 24),(R Z4783 u72 72),Z7758,(R u24 Z981 24)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z5838,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u127 Z2834 127),Z6495,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3706,Z7146,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R Z7155 u116 116),(R u1 Z5 1)⟩,⟨Z986,(R Z4792 u72 72),(R Z7768 u118 118),Z986⟩,⟨(R (R u102 Z1971 102) u118 118),Z5844,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z2847 127),Z6512,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3988 u72 72),(R Z7262 u116 116),(R u65 Z237 65)⟩,⟨(R u24 Z1189 24),Z5071,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2143,Z6004,Z2143,Z2143⟩,⟨(R u127 Z3051 127),Z6638,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4300,(R Z7451 u118 118),(R u76 Z602 76)⟩,⟨Z1394,Z5256,Z1394,Z1394⟩,⟨Z2348,Z6194,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z6768,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4644,(R Z7665 u118 118),(R u79 Z753 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5439,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2535 113),Z6335,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,Z7040,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,Z7184,(R u65 Z29 65)⟩,⟨Z1026,(R Z4812 u72 72),Z7799,Z1026⟩,⟨Z2024,Z5860,Z2024,Z2024⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6543,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4036 u72 72),(R Z7288 u118 118),(R u79 Z341 79)⟩,⟨Z1273,Z5101,Z1273,Z1273⟩,⟨Z2170,Z6104,Z2170,Z2170⟩,⟨Z3101,(R Z6668 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z646 79),Z4344,(R Z7575 u116 116),(R u79 Z646 79)⟩,⟨(R Z1468 u31 31),Z5305,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u102 Z2379 102),(R Z6222 u116 116),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3257 127),Z6811,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4676,Z7688,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u100 100),Z5496,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2575 113),Z6411,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3521,Z7071,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3823,Z7218,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1075,(R Z4881 u72 72),(R Z7837 u116 116),Z1075⟩,⟨(R u102 Z2058 102),Z5931,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2966,Z6570,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z4144,Z7346,(R u65 Z447 65)⟩,⟨(R u26 Z1296 26),Z5179,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2212 u44 44),Z6132,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),(R Z6710 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z697 u6 6),Z4444,(R Z7602 u116 116),(R Z697 u6 6)⟩,⟨Z1500,Z5325,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6252,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6830,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z917,Z4716,(R Z7716 u118 118),Z917⟩,⟨(R u36 Z1824 36),Z5640,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2665,Z6446,Z2665,Z2665⟩,⟨Z3616,(R Z7115 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,Z7240,(R u65 Z128 65)⟩,⟨Z1129,(R Z4897 u72 72),Z1129,Z1129⟩,⟨Z2113,Z5982,Z2113,Z2113⟩,⟨Z3008,Z6600,Z3008,Z3008⟩⟩,⟨⟨Z512,Z4204,Z7423,Z512⟩,⟨Z1343,Z5203,Z1343,Z1343⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6162 u118 118),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3209,Z6747,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z730 15),Z4500,(R Z7641 u118 118),(R u15 Z730 15)⟩,⟨Z1520,Z5399,Z1520,Z1520⟩,⟨Z2504,(R Z6284 u116 116),Z2504,Z2504⟩,⟨Z3328,Z6852,Z3328,Z3328⟩⟩,⟨⟨Z970,(R Z4766 u72 72),Z7744,Z970⟩,⟨(R u102 Z1899 102),Z5824,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2774 u38 38),Z6479,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3666,Z7133,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R Z7160 u116 116),(R u1 Z12 1)⟩,⟨Z990,(R Z4796 u72 72),(R Z7779 u116 116),Z990⟩,⟨Z1989,Z5848,Z1989,Z1989⟩,⟨Z2855,(R Z6524 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R Z4000 u72 72),Z7268,(R u102 (R u70 Z282 70) 102)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5076,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2153,Z6016,Z2153,Z2153⟩,⟨(R u127 Z3062 127),(R Z6643 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4304,(R Z7465 u116 116),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1403,Z5289,Z1403,Z1403⟩,⟨Z2354,Z6199,Z2354,Z2354⟩,⟨(R u63 Z3241 63),Z6778,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z758,Z4652,(R Z7670 u116 116),Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5450,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6340 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,Z7044,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z7190,(R u65 Z34 65)⟩,⟨Z1051,(R Z4835 u72 72),Z7814,Z1051⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6548,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4042 u72 72),(R Z7292 u118 118),(R Z349 u72 72)⟩,⟨(R Z1282 u90 90),Z5124,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2174 108),Z6112,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3116 108),(R Z6691 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4354,Z7581,(R u79 Z657 79)⟩,⟨Z1478,Z5309,Z1478,Z1478⟩,⟨Z2384,(R Z6227 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z6817,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4684,Z7693,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,Z5502,Z1791,Z1791⟩,⟨Z2594,Z6418,Z2594,Z2594⟩,⟨Z3547,Z7097,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7225 u118 118),(R u65 Z70 65)⟩,⟨(R u24 Z1080 24),(R Z4885 u72 72),(R Z7842 u118 118),(R u24 Z1080 24)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5960,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2977,Z6575,Z2977,Z2977⟩⟩,⟨⟨Z455,Z4164,Z7355,Z455⟩,⟨(R u26 Z1300 26),Z5185,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 Z2219 108),Z6140,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3175,Z6732,Z3175,Z3175⟩⟩,⟨⟨(R u70 Z706 70),Z4456,(R Z7615 u116 116),(R u70 Z706 70)⟩,⟨(R u32 Z1504 32),Z5349,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6260,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6836 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z949,Z4726,(R Z7727 u116 116),Z949⟩,⟨(R u36 Z1831 36),Z5690,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2700,Z6454,Z2700,Z2700⟩,⟨Z3632,Z7119,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3883,(R Z7245 u116 116),Z141⟩,⟨Z1168,(R Z4901 u72 72),Z1168,Z1168⟩,⟨Z2121,Z5987,Z2121,Z2121⟩,⟨(R Z3015 u90 90),Z6608,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4232,(R Z7432 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1366 u31 31),Z5207,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2300,Z6167,Z2300,Z2300⟩,⟨Z3216,Z6752,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z735 15),Z4510,Z7645,(R u15 Z735 15)⟩,⟨Z1546,Z5403,Z1546,Z1546⟩,⟨(R u49 Z2518 49),Z6290,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,Z6859,Z3397,Z3397⟩⟩,⟨⟨Z974,(R Z4772 u72 72),Z7748,Z974⟩,⟨Z1911,Z5828,Z1911,Z1911⟩,⟨(R Z2778 u38 38),(R Z6484 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3684,Z7138,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R Z7168 u118 118),(R u65 Z21 65)⟩,⟨Z1010,(R Z4801 u72 72),(R Z7784 u116 116),Z1010⟩,⟨Z2002,Z5852,Z2002,Z2002⟩,⟨(R u24 Z2874 24),Z6530,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R Z4020 u72 72),Z7272,(R u102 (R u70 Z292 70) 102)⟩,⟨(R u24 Z1198 24),Z5086,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2158 u44 44),(R Z6022 u118 118),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3086,(R Z6648 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4312,(R Z7477 u118 118),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u32 Z1412 32),Z5295,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2361,Z6206,Z2361,Z2361⟩,⟨(R u127 Z3249 127),Z6784,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4660,(R Z7675 u116 116),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5484,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),Z6346,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,(R Z7050 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,Z7195,(R u1 Z39 1)⟩,⟨Z1058,(R Z4845 u72 72),Z7819,Z1058⟩,⟨(R u36 Z2037 36),Z5869,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2947 113),(R Z6559 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4048 u72 72),Z7333,(R u1 Z414 1)⟩,⟨Z1287,Z5165,Z1287,Z1287⟩,⟨(R u108 Z2178 108),Z6122,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3127 63),Z6699,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,Z4362,Z7587,Z669⟩,⟨Z1482,Z5314,Z1482,Z1482⟩,⟨(R u102 Z2389 102),Z6234,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3265 63),Z6821,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z902,Z4696,Z7698,Z902⟩,⟨(R Z1812 u100 100),Z5506,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2610 49),Z6434,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R Z7105 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,Z7229,(R u1 Z92 1)⟩,⟨(R u24 Z1089 24),(R Z4889 u72 72),(R (R Z7852 u116 116) u118 118),(R u24 Z1089 24)⟩,⟨Z2095,Z5966,Z2095,Z2095⟩,⟨(R u26 Z2984 26),Z6587,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u26 Z478 26),Z4172,(R Z7380 u116 116),(R u26 Z478 26)⟩,⟨(R u26 Z1304 26),Z5189,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 Z2269 108),Z6147,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3194,Z6737,Z3194,Z3194⟩⟩,⟨⟨(R u70 Z714 70),Z4468,(R Z7631 u116 116),(R u70 Z714 70)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5361,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2454,Z6266,Z2454,Z2454⟩,⟨(R Z3316 u96 96),Z6841,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z953,(R Z4752 u72 72),(R Z7731 u116 116),Z953⟩,⟨Z1871,Z5707,Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6460,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,Z7124,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z194,Z3951,Z7250,Z194⟩,⟨(R Z1177 u88 88),Z5058,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2130,Z5992,Z2130,Z2130⟩,⟨(R u63 Z3019 63),(R Z6620 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4248,Z7440,(R u79 Z555 79)⟩,⟨Z1376,Z5219,Z1376,Z1376⟩,⟨Z2319,Z6174,Z2319,Z2319⟩,⟨(R Z3225 u118 118),Z6756,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4626,(R Z7650 u118 118),(R u79 Z745 79)⟩,⟨(R Z1550 u96 96),Z5409,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2527 113),Z6308,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,Z6868,Z3418,Z3418⟩⟩,⟨⟨Z978,(R Z4780 u72 72),Z7753,Z978⟩,⟨(R u102 (R u70 Z1954 70) 102),Z5834,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u63 Z2815 63),Z6490,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,(R Z7143 u118 118),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3747,(R Z7172 u118 118),(R u65 Z25 65)⟩,⟨(R Z1020 u116 116),(R Z4808 u72 72),Z7793,(R Z1020 u116 116)⟩,⟨Z2013,Z5856,Z2013,Z2013⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6536,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4028 u72 72),Z7277,(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5095,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u108 Z2165 108),Z6027,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3095 u44 44),Z6659,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4324,Z7568,(R u15 Z621 15)⟩,⟨(R u76 Z1440 76),Z5300,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2370 u38 38),Z6211,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3253 127),Z6806,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4668,Z7684,(R u79 Z788 79)⟩,⟨(R u102 Z1755 102),Z5491,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2548 49),Z6406,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,Z7057,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3813,Z7201,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1070,(R Z4877 u72 72),Z7829,Z1070⟩,⟨(R u36 Z2047 36),Z5883,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2956 113),(R Z6564 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4132,(R Z7340 u116 116),(R u65 Z437 65)⟩,⟨(R u26 Z1292 26),Z5175,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2187,Z6127,Z2187,Z2187⟩,⟨(R u127 Z3152 127),(R (R Z6704 u116 116) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4422,(R Z7594 u116 116),(R Z693 u6 6)⟩,⟨Z1495,Z5321,Z1495,Z1495⟩,⟨Z2393,Z6246,Z2393,Z2393⟩,⟨(R u63 Z3269 63),(R Z6826 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z911 u90 90),Z4706,Z7708,(R Z911 u90 90)⟩,⟨Z1817,Z5634,Z1817,Z1817⟩,⟨(R u113 Z2635 113),(R Z6440 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,Z7110,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R Z7236 u118 118),(R u65 Z117 65)⟩,⟨(R u70 Z1108 70),(R Z4893 u72 72),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2107,Z5972,Z2107,Z2107⟩,⟨Z2997,(R Z6592 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z496 76),Z4186,(R (R Z7395 u116 116) u118 118),(R u76 Z496 76)⟩,⟨(R u26 Z1308 26),Z5195,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6156,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3198,Z6742,Z3198,Z3198⟩⟩,⟨⟨Z720,Z4488,Z7636,Z720⟩,⟨(R u32 Z1515 32),Z5394,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2478,Z6278,Z2478,Z2478⟩,⟨Z3324,(R Z6846 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z965,(R Z4761 u72 72),Z7737,Z965⟩,⟨(R Z1893 u38 38),Z5820,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),Z6467,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3656,Z7128,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z3980 u72 72),(R Z7255 u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5066,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2135,Z5998,Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6628,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4268,Z7444,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1389,Z5243,Z1389,Z1389⟩,⟨Z2343,Z6188,Z2343,Z2343⟩,⟨(R Z3229 u118 118),(R Z6762 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z749 79),Z4634,Z7656,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5415,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z6314,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,Z6880,Z3454,Z3454⟩⟩,⟨⟨(R u24 Z982 24),(R Z4784 u72 72),(R Z7763 u116 116),(R u24 Z982 24)⟩,⟨(R u102 Z1961 102),Z5839,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2837 127),Z6496,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3708,(R Z7149 u116 116),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3721,(R Z7156 u118 118),(R u1 Z6 1)⟩,⟨(R u24 Z987 24),(R Z4793 u72 72),Z7772,(R u24 Z987 24)⟩,⟨Z1977,Z5845,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6520,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3990 u72 72),(R Z7263 u118 118),(R u65 Z238 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5072,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2144,Z6007,Z2144,Z2144⟩,⟨(R u127 Z3056 127),Z6639,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4301,(R Z7458 u116 116),(R u76 Z603 76)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5257,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2349,Z6195,Z2349,Z2349⟩,⟨(R u63 Z3237 63),Z6769,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4646,Z7666,(R u79 Z754 79)⟩,⟨Z1659,Z5440,Z1659,Z1659⟩,⟨(R u113 Z2536 113),Z6336,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,Z7041,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R Z7185 u116 116),(R u65 Z30 65)⟩,⟨Z1045,(R Z4831 u72 72),(R Z7800 u116 116),Z1045⟩,⟨Z2025,Z5861,Z2025,Z2025⟩,⟨Z2912,Z6544,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),(R Z4038 u72 72),Z7289,(R u79 Z343 79)⟩,⟨Z1274,Z5119,Z1274,Z1274⟩,⟨Z2171,Z6106,Z2171,Z2171⟩,⟨(R u108 Z3109 108),Z6670,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4346,(R Z7576 u118 118),(R u79 Z647 79)⟩,⟨(R Z1469 u31 31),Z5306,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2380,(R Z6223 u116 116),Z2380,Z2380⟩,⟨(R u127 Z3258 127),Z6814,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4678,Z7689,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨(R u113 Z2576 113),Z6412,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3524,Z7072,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3830,Z7220,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1076,(R Z4882 u72 72),Z7839,Z1076⟩,⟨(R u102 Z2059 102),Z5939,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u26 Z2969 26),Z6571,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4158,Z7349,(R u65 Z449 65)⟩,⟨(R u26 Z1297 26),Z5182,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2214 u44 44),Z6135,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),(R Z6711 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z702 70),Z4448,Z7604,(R u70 Z702 70)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5326,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6254,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6831,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z940,Z4718,Z7717,Z940⟩,⟨(R u36 Z1825 36),Z5643,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2666 36),Z6448,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3618,(R Z7116 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,Z7241,(R u65 Z129 65)⟩,⟨(R u24 Z1130 24),(R Z4898 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2115,Z5983,Z2115,Z2115⟩,⟨Z3012,Z6602,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z531 15),Z4208,Z7426,(R u15 Z531 15)⟩,⟨(R Z1362 u31 31),Z5204,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6163 u118 118),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3210,Z6748,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z731 15),Z4502,Z7642,(R u15 Z731 15)⟩,⟨Z1534,Z5400,Z1534,Z1534⟩,⟨(R u49 Z2510 49),(R Z6286 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3392,(R Z6853 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u24 Z971 24),(R Z4767 u72 72),(R Z7745 u116 116),(R u24 Z971 24)⟩,⟨(R u102 Z1900 102),Z5825,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2775,Z6480,Z2775,Z2775⟩,⟨Z3668,(R Z7134 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7161 u118 118),(R u1 Z18 1)⟩,⟨Z998,(R Z4797 u72 72),(R Z7780 u118 118),Z998⟩,⟨Z1993,Z5849,Z1993,Z1993⟩,⟨Z2859,(R Z6526 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R Z4002 u72 72),(R Z7269 u116 116),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u24 Z1194 24),Z5083,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2154,(R Z6018 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3063 127),(R Z6644 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4306,Z7467,(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5290,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2355,Z6200,Z2355,Z2355⟩,⟨(R u63 Z3242 63),Z6781,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4654,(R Z7671 u118 118),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5451,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,(R Z6342 u118 118),Z2541,Z2541⟩,⟨Z3491,Z7046,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z7191,Z35⟩,⟨Z1052,(R Z4836 u72 72),(R (R Z7815 u116 116) u118 118),Z1052⟩,⟨Z2030,Z5866,Z2030,Z2030⟩,⟨(R u113 Z2940 113),Z6555,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4043 u72 72),(R Z7304 u116 116),(R u24 Z372 24)⟩,⟨(R Z1283 u90 90),Z5135,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2175 108),Z6118,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3119 u116 116),(R Z6692 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z658 79),Z4356,Z7584,(R u79 Z658 79)⟩,⟨Z1479,Z5310,Z1479,Z1479⟩,⟨(R u102 Z2385 102),Z6230,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3262 127),Z6818,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z864,Z4688,(R Z7694 u116 116),Z864⟩,⟨Z1808,Z5503,Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z6420,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3566,Z7098,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,Z7226,(R u65 Z71 65)⟩,⟨Z1083,(R Z4886 u72 72),(R (R Z7849 u116 116) u118 118),Z1083⟩,⟨Z2083,Z5962,Z2083,Z2083⟩,⟨(R u26 Z2978 26),Z6576,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z459,Z4166,Z7358,Z459⟩,⟨(R u26 Z1301 26),Z5186,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 Z2223 108),Z6143,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3177,Z6733,Z3177,Z3177⟩⟩,⟨⟨(R u70 Z708 70),Z4460,Z7617,(R u70 Z708 70)⟩,⟨(R u26 Z1506 26),Z5350,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6262,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6837 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z950,Z4728,(R Z7728 u118 118),Z950⟩,⟨(R u36 Z1834 36),Z5694,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2706 49),Z6455,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,Z7120,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3885,(R Z7246 u118 118),(R u76 Z175 76)⟩,⟨Z1171,(R Z4902 u72 72),Z1171,Z1171⟩,⟨Z2122,Z5988,Z2122,Z2122⟩,⟨(R Z3016 u90 90),Z6615,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4236,Z7433,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1369,Z5215,Z1369,Z1369⟩,⟨Z2302,Z6168,Z2302,Z2302⟩,⟨Z3219,Z6753,Z3219,Z3219⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4512,Z7646,(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5404,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2524 49),Z6292,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,Z6865,Z3412,Z3412⟩⟩,⟨⟨(R u24 Z975 24),(R Z4776 u72 72),Z7750,(R u24 Z975 24)⟩,⟨Z1923,Z5831,Z1923,Z1923⟩,⟨(R Z2779 u38 38),(R Z6486 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3686,Z7139,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,Z7169,(R u65 Z22 65)⟩,⟨(R Z1017 u88 88),(R Z4805 u72 72),Z7786,(R Z1017 u88 88)⟩,⟨Z2004,Z5853,Z2004,Z2004⟩,⟨(R u24 Z2875 24),Z6532,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R Z4022 u72 72),Z7274,(R u102 (R u70 Z293 70) 102)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5087,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R Z2159 u44 44),(R Z6023 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3092 u44 44),Z6650,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4318,(R (R Z7486 u116 116) u118 118),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u76 Z1428 76),Z5296,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2364,Z6207,Z2364,Z2364⟩,⟨(R u127 Z3250 127),Z6786,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4661,Z7677,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5486,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),Z6348,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,(R Z7051 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,Z7198,(R u1 Z43 1)⟩,⟨Z1063,(R Z4846 u72 72),Z7822,Z1063⟩,⟨Z2038,Z5870,Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R Z6560 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4124,Z7334,(R u1 Z415 1)⟩,⟨(R u26 Z1289 26),Z5172,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2180,Z6123,Z2180,Z2180⟩,⟨(R u63 Z3128 63),Z6700,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,Z4364,Z7588,Z671⟩,⟨Z1490,Z5315,Z1490,Z1490⟩,⟨Z2390,Z6242,Z2390,Z2390⟩,⟨(R u63 Z3266 63),Z6822,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z903,Z4698,Z7701,Z903⟩,⟨(R Z1813 u100 100),Z5507,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2632 113),Z6436,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,Z7107,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,Z7231,(R u1 Z104 1)⟩,⟨(R u24 Z1091 24),(R Z4890 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2096,Z5967,Z2096,Z2096⟩,⟨Z2986,Z6588,Z2986,Z2986⟩⟩,⟨⟨(R Z481 u12 12),Z4176,(R Z7381 u118 118),(R Z481 u12 12)⟩,⟨(R u26 Z1305 26),Z5191,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u108 Z2271 108),Z6148,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3195,Z6738,Z3195,Z3195⟩⟩,⟨⟨(R u70 Z715 70),Z4482,(R Z7632 u118 118),(R u70 Z715 70)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5362,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R Z2475 u44 44),Z6267,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3317,Z6842,Z3317,Z3317⟩⟩,⟨⟨Z960,(R Z4753 u72 72),(R Z7732 u118 118),Z960⟩,⟨Z1885,Z5817,Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6463,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7125 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3955,Z7251,(R u1 Z211 1)⟩,⟨(R Z1179 u88 88),Z5060,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2131,Z5994,Z2131,Z2131⟩,⟨(R u63 Z3023 63),(R Z6623 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4252,(R Z7441 u116 116),(R u79 Z556 79)⟩,⟨Z1381,Z5220,Z1381,Z1381⟩,⟨Z2339,Z6182,Z2339,Z2339⟩,⟨Z3226,Z6757,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z746 79),Z4628,Z7651,(R u79 Z746 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5411,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),Z6310,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,Z6870,Z3420,Z3420⟩⟩,⟨⟨Z979,(R Z4781 u72 72),Z7755,Z979⟩,⟨(R u102 Z1955 102),Z5835,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2823 63),Z6492,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3703,Z7144,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,Z7176,(R u65 Z26 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4809 u72 72),(R (R Z7794 u116 116) u118 118),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2015,Z5857,Z2015,Z2015⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6538,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4030 u72 72),Z7279,(R u15 Z309 15)⟩,⟨(R u24 Z1205 24),Z5098,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u108 Z2166 108),Z6028,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3096 u44 44),(R Z6663 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4338,Z7569,(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5301,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u102 Z2376 102),Z6212,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3254 127),Z6807,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4669,(R (R Z7685 u116 116) u118 118),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1756 102),Z5492,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2549 49),Z6407,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,(R Z7065 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3814,Z7215,(R u65 Z63 65)⟩,⟨Z1071,(R Z4878 u72 72),(R (R Z7830 u116 116) u118 118),Z1071⟩,⟨(R u36 Z2048 36),Z5903,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2958 113),Z6566,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4138,(R Z7341 u118 118),(R u65 Z440 65)⟩,⟨(R u26 Z1293 26),Z5176,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z6706 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,Z4438,(R Z7595 u118 118),Z694⟩,⟨Z1496,Z5322,Z1496,Z1496⟩,⟨(R u102 Z2394 102),Z6248,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3270 63),(R Z6827 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z913,Z4708,(R Z7709 u116 116),Z913⟩,⟨(R u36 Z1819 36),Z5635,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2636 113),(R Z6442 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,Z7111,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,Z7237,(R u65 Z118 65)⟩,⟨(R u70 Z1110 70),(R Z4894 u72 72),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2108,Z5978,Z2108,Z2108⟩,⟨Z3002,(R Z6594 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z498 76),Z4188,(R Z7396 u116 116),(R u76 Z498 76)⟩,⟨(R u26 Z1310 26),Z5196,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6158 u116 116),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3200,Z6744,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),Z4490,Z7637,(R u15 Z726 15)⟩,⟨(R u32 Z1516 32),Z5396,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2479 u44 44),Z6280,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3325,Z6847,Z3325,Z3325⟩⟩,⟨⟨Z966,(R Z4763 u72 72),(R Z7738 u116 116),Z966⟩,⟨(R Z1894 u38 38),Z5821,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),Z6468,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,Z7129,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z3982 u72 72),Z7256,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1186 24),Z5068,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2136,Z5999,Z2136,Z2136⟩,⟨(R u127 Z3045 127),Z6630,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4288,Z7446,(R u76 Z599 76)⟩,⟨Z1390,Z5245,Z1390,Z1390⟩,⟨Z2344,Z6190,Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z6763,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4636,(R Z7657 u116 116),(R u79 Z750 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5416,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2532 113),Z6319,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R (R Z6881 u116 116) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u24 Z983 24),(R Z4786 u72 72),Z7765,(R u24 Z983 24)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z5840,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u127 Z2840 127),Z6500,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3710,Z7151,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37409 ok37409)
