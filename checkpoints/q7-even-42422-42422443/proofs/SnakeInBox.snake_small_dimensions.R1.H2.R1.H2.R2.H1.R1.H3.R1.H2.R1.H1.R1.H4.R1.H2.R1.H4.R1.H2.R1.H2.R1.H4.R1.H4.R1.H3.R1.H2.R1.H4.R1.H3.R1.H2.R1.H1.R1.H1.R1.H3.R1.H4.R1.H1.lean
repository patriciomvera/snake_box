import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s39669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 1062970465587003404) (lf 57349)) (node (lf 1368103) (lf 79169132494864) (lf 1368103) (lf 1368103)) (node (lf 16174882961) (lf 8265042165009354391606) (lf 16174882961) (lf 16174882961)) (node (lf 16175194345) (lf 122607895920682) (lf 16175194345) (lf 16175194345))) (node (node (lf 109960827576452) (lf 3342691) (lf 1062950678135930916) (lf 109960827576452)) (node (lf 63225878470707) (lf 7895990175650529263644) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139083) (lf 9298122893429356281928) (lf 138003542139083) (lf 138003542139083)) (node (lf 7986667575) (lf 1004418179181199434) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946329107) (lf 900827138327379996) (lf 1044932977064640562) (lf 1946329107)) (node (lf 12416630964) (lf 1116991671687872552) (lf 12416630964) (lf 12416630964)) (node (lf 1925351) (lf 74773166751752) (lf 1925351) (lf 1925351)) (node (lf 141304224719069) (lf 8117233999950018412552) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682645) (lf 900827140340645946) (lf 9003056051943247773766) (lf 121506840682645)) (node (lf 118211393151111) (lf 1116988373153087534) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388489) (lf 891794096455729172) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 101165002031116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3293509) (lf 8707628896098669903892) (lf 1335435)) (node (lf 8486322024707295297670) (lf 8043591143241168617488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 9298086856935755857978) (lf 14698569875) (lf 14698569875)) (node (lf 8255332403) (lf 105015306551346) (lf 8255332403) (lf 8255332403))) (node (node (lf 1946296333) (lf 3342709) (lf 8707773020082839044132) (lf 1946296333)) (node (lf 8929061901273685835922) (lf 8264979100320919928860) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369947) (lf 9298167932724164952142) (lf 8389369947) (lf 8389369947)) (node (lf 13872496543863466164312) (lf 1044950575089516626) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3691175955) (lf 10939269160) (lf 115461069619260) (lf 3691175955)) (node (lf 855786745484361882) (lf 113254932676648) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852630117) (lf 122606552645644) (lf 7852630117) (lf 7852630117)) (node (lf 1007711) (lf 8117315064743311228936) (lf 1007711) (lf 1007711))) (node (node (lf 86441664369572614215221262) (lf 123158389325888) (lf 1099008059235991640) (lf 86441664369572614215221262)) (node (lf 57730333745161) (lf 9298167915131978907694) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 1099000914557960212) (lf 15906726091) (lf 15906726091)) (node (lf 3326229) (lf 990882084149297164) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3195219) (lf 1062930883168141332) (lf 11074084997)) (node (lf 11745452171) (lf 1080943082922835984) (lf 11745452171) (lf 11745452171)) (node (lf 103366625961301253300994070) (lf 1117002666804314176) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867061) (lf 14966784088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706443) (lf 3539325) (lf 101166210547750) (lf 13892706443)) (node (lf 99517816152213) (lf 8855337961075482624028) (lf 99517816152213) (lf 99517816152213)) (node (lf 139103322218653) (lf 9298240000213807661152) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056315) (lf 1044956072647655516) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275651919880) (lf 107214061174830) (lf 129754720993368) (lf 1261056275651919880)) (node (lf 1564735) (lf 1080977167783411752) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 108864469516300) (lf 7047274567) (lf 7047274567)) (node (lf 2023647) (lf 101164197281800) (lf 2023647) (lf 2023647))) (node (node (lf 270365) (lf 1008919579315667022) (lf 270365) (lf 270365)) (node (lf 981897982089117834) (lf 1135006070465888308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091621) (lf 105014367027236) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490079) (lf 12348522508) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 7453232293481722200100) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 9298275985030361579536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120901719) (lf 1135026961187029056) (lf 8120901719) (lf 8120901719)) (node (lf 139104933028021) (lf 120952655151164) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1812111379) (lf 107212047908880) (lf 9003056034351061729318) (lf 1812111379)) (node (lf 11437512784544503480342) (lf 9150666010240467468316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12987084341976450695200) (lf 1004393985495842824) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846119099) (lf 101164196659208) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 900827139937992756) (lf 127550328864828) (lf 8043618171440365453450)) (node (lf 827465) (lf 1135039055815114792) (lf 827465) (lf 827465)) (node (lf 66528037642343) (lf 127558314950668) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249050873) (lf 8117477194329896861704) (lf 17249050873) (lf 17249050873))) (node (node (lf 319523) (lf 1080987066810892384) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 8855419039062914973748) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 909832139229970470) (lf 16040943791) (lf 16040943791)) (node (lf 3244331) (lf 909835981346619404) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3277117) (lf 6567779561946705330196) (lf 155659)) (node (lf 56628540203047) (lf 981863889644093456) (lf 56628540203047) (lf 56628540203047)) (node (lf 131955221397648) (lf 900822184887844922) (lf 131955221397648) (lf 131955221397648)) (node (lf 17248952557) (lf 105014769680426) (lf 17248952557) (lf 17248952557))) (node (node (lf 5033271307) (lf 3178861) (lf 990882084149493796) (lf 5033271307)) (node (lf 102816619602099) (lf 7379508363183486566428) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410684874907) (lf 8855446071655795523656) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130743) (lf 1004423676739420234) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 981891931620196380) (lf 9002902918560800620594) (lf 99516339626131)) (node (lf 16644513974) (lf 1080963973643681832) (lf 16644513974) (lf 16644513974)) (node (lf 1990891) (lf 1044940126038065160) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975724) (lf 828752500516749320) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120957017759898) (lf 981891933633462330) (lf 1044946171204403274) (lf 120957017759898)) (node (lf 8486466154191170060422) (lf 8265042160611307880494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465828) (lf 945837291984273428) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178765) (lf 945837291111350284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3260743) (lf 801722103438393364) (lf 1089541)) (node (lf 57727112224777) (lf 9297969740255699828752) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832787605) (lf 9298140900131284402234) (lf 14832787605) (lf 14832787605)) (node (lf 16443662547) (lf 1098983324385181746) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 3424633) (lf 1044925280483475492) (lf 1140973575)) (node (lf 64325524299827) (lf 900805692213428252) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510321693) (lf 8855446079352376918102) (lf 6510321693) (lf 6510321693)) (node (lf 136905775554745) (lf 1098993770618060882) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 113262784528424) (lf 129754720993340) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 131948912050216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 105014769303564) (lf 7852564517) (lf 7852564517)) (node (lf 909375) (lf 7305676339897124077576) (lf 909375) (lf 909375))) (node (node (lf 1564833) (lf 138551552344128) (lf 1564833) (lf 1564833)) (node (lf 128106595147913) (lf 7600896326860307644468) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250187) (lf 1004400584444756004) (lf 16846250187) (lf 16846250187)) (node (lf 3490073) (lf 101166210138124) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 8707754996888236507156) (lf 2617319431)) (node (lf 15771984011) (lf 7896107262643771342864) (lf 15771984011) (lf 15771984011)) (node (lf 118211661586583) (lf 1008919572671742016) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250681396) (lf 129755191378028) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 1098979475289178150) (lf 7600842263877932630150)) (node (lf 134702591025317) (lf 8265069172313467502620) (lf 134702591025317) (lf 134702591025317)) (node (lf 794719) (lf 12818571276) (lf 794719) (lf 794719)) (node (lf 8389615675) (lf 1062977068226936936) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 963877534318641198) (lf 1098999267706437724) (lf 3959660571)) (node (lf 516143) (lf 1008923970718318632) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 111057050353676) (lf 6912794663) (lf 6912794663)) (node (lf 9445859000902036996286) (lf 1098979473275912200) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270353) (lf 981902379597906006) (lf 270353) (lf 270353)) (node (lf 761931) (lf 9150485879449511854132) (lf 761931) (lf 761931)) (node (lf 1135039063399416036) (lf 1062972118612672548) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227941) (lf 120958627840012) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1140924423) (lf 3375457) (lf 828755800930730020) (lf 1140924423)) (node (lf 16040452267) (lf 837755296490520604) (lf 16040452267) (lf 16040452267)) (node (lf 8120901705) (lf 1117024657037197376) (lf 8120901705) (lf 8120901705)) (node (lf 16980549861) (lf 909835989198389318) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 963877532305375248) (lf 990893084500525098) (lf 5570453523)) (node (lf 101717107859607) (lf 900815587817930792) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564941984) (lf 105015709597704) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889492541) (lf 945830694041518088) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51131384569883) (lf 1080962877555081268) (lf 1062970465587003452) (lf 51131384569883)) (node (lf 12027736550504854519879) (lf 7600869301964008489006) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 66528037642313) (lf 134153237331980) (lf 66528037642313) (lf 66528037642313)) (node (lf 17249018081) (lf 990866690986934280) (lf 17249018081) (lf 17249018081))) (node (node (lf 1368227) (lf 1117024662070427760) (lf 1368227) (lf 1368227)) (node (lf 13893197967) (lf 9150593965840568942644) (lf 13893197967) (lf 13893197967)) (node (lf 8855513644349823500462) (lf 105014501244966) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457327) (lf 945866977925742604) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 738671708655091732) (lf 1204357)) (node (lf 100617059360903) (lf 1134986279256391696) (lf 100617059360903) (lf 100617059360903)) (node (lf 1522279352254513235) (lf 1080966172667019322) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 17248952553) (lf 1099000916034355242) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476787339) (lf 3441009) (lf 7453376408669798318116) (lf 11476787339)) (node (lf 133603213615283) (lf 8264952078723155656732) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191345281055680184474) (lf 9298239987019668127816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781943) (lf 1062960575552520266) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 1080953531236483100) (lf 8707809056576439468082) (lf 10537312389)) (node (lf 67624059232307) (lf 900822184887795752) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990819) (lf 1062972116733624328) (lf 1990819) (lf 1990819)) (node (lf 1153060609204256988) (lf 738665111585325064) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270359) (lf 1116999922454822970) (lf 8707908148962381332554) (lf 270359)) (node (lf 7047028807) (lf 8265069182209072152622) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621449416) (lf 122605479329812) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440913) (lf 747687700647411724) (lf 3440913) (lf 3440913)))) (node (node (node (lf 73733) (lf 3391821) (lf 101165002588180) (lf 73733)) (node (lf 1400875) (lf 7896044212248988041232) (lf 1400875) (lf 1400875)) (node (lf 14765670548) (lf 9150666026733141884986) (lf 14765670548) (lf 14765670548)) (node (lf 16846315731) (lf 14966784060) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 3539321) (lf 9003001990056021557284) (lf 5301723147)) (node (lf 33538661720085) (lf 1008892084880932892) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101305051) (lf 9298239994716249522262) (lf 15101305051) (lf 15101305051)) (node (lf 136905641238713) (lf 122610311200856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 963870385950048390) (lf 123158389325864) (lf 1044943977549987910) (lf 963870385950048390)) (node (lf 33539064504349) (lf 963880277192015912) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241445) (lf 97862910623756) (lf 15638241445) (lf 15638241445)) (node (lf 2105583) (lf 7305712368694143107080) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 1008916278633300040) (lf 1564827) (lf 1564827)) (node (lf 6107553867) (lf 9297996781644673400884) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 105014366797860) (lf 1941613) (lf 1941613)) (node (lf 3440925) (lf 1062940778772611084) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 8707809040083765051412) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 9150485859658302554128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553951382) (lf 981902372551442496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028083) (lf 134155385372788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224988445433233416) (lf 878287698908119056) (lf 990883183661121574) (lf 1224988445433233416)) (node (lf 1098979476296319140) (lf 8855401011470265925660) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1843423) (lf 105012487356424) (lf 1843423) (lf 1843423)) (node (lf 16980599027) (lf 1099008064269221996) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 1008913530592428078) (lf 909835981346619452) (lf 10537361547)) (node (lf 1441187619047702560) (lf 1008926169741606952) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15638257831) (lf 122609640030220) (lf 15638257831) (lf 15638257831)) (node (lf 8658067553) (lf 1044909887320457224) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830161) (lf 1117010368419266646) (lf 6509830161) (lf 6509830161)) (node (lf 7315480589) (lf 9150512901047276126260) (lf 7315480589) (lf 7315480589)) (node (lf 7584211023) (lf 860285396503117862) (lf 7584211023) (lf 7584211023)) (node (lf 3162407) (lf 108856349261836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2751602697) (lf 3490145) (lf 7453286336677250744356) (lf 2751602697)) (node (lf 8781505959233624260750) (lf 963856087935942684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033349713947) (lf 8043708267617806041160) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298276040563618513076) (lf 122608834773062) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 1062942977796276266) (lf 12013707411)) (node (lf 135801968418983) (lf 1116988373152940072) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 122604673794056) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419804) (lf 1062924286097981448) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 1008913531129298998) (lf 8707773038774536716358) (lf 51131384569877)) (node (lf 12027736550504854511622) (lf 819750793988456494) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 108807751488355205487820872) (lf 1004392886789505044) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3187075) (lf 8560280116893024223240) (lf 3187075) (lf 3187075))) (node (node (lf 10773348927599102173218) (lf 6862891436130552741904) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15101190345) (lf 9298276004821570879540) (lf 15101190345) (lf 15101190345)) (node (lf 13577380161132323242088) (lf 1004423674323501094) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227955) (lf 1062960569982205964) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 747678906030800916) (lf 1204359)) (node (lf 819750800901554310) (lf 6862999522521609830416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698602707) (lf 9150485882748046737466) (lf 14698602707) (lf 14698602707)) (node (lf 7852679251) (lf 891817741525762098) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 3539313) (lf 7748542328248197529636) (lf 13624500363)) (node (lf 6863008549520194945170) (lf 819740898383806492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810525) (lf 9150548944137946316878) (lf 1810525) (lf 1810525)) (node (lf 70926621122649) (lf 1099000918181838922) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1237015) (lf 95668450738216) (lf 9003056040948131495986) (lf 1237015)) (node (lf 102816351084699) (lf 1080966172666970152) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 81370235961356) (lf 7315726437) (lf 7315726437)) (node (lf 1056863) (lf 9002749773083725561864) (lf 1056863) (lf 1056863))) (node (node (lf 221199) (lf 117660831105088) (lf 1062970465587003480) (lf 221199)) (node (lf 57729259986953) (lf 9150548926545760272430) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266891) (lf 1062954525352886292) (lf 8255266891) (lf 8255266891)) (node (lf 3391763) (lf 891802890870751244) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 1098979474081218580) (lf 2483200005)) (node (lf 10994736874783047434250) (lf 927820693310537744) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 963880277192015936) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 111063023214666) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 3391869) (lf 765703200144965670) (lf 9731956875)) (node (lf 11363716799950764785684) (lf 7600959364060951412764) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14832853149) (lf 9298167939321234718810) (lf 14832853149) (lf 14832853149)) (node (lf 1153058410315284664) (lf 129749620613208) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5972959241) (lf 810743601377476654) (lf 1062960575082758218) (lf 5972959241)) (node (lf 68723839311925) (lf 1117002666804314152) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099008067021611172) (lf 14966784012) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 2056431) (lf 9002812823478508863496) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 1117002671837872200) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 981883680853590068) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 909832139095752740) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359007) (lf 97860561813516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 8707908119275567382548) (lf 13355786375)) (node (lf 15839084708) (lf 8265105194513416765456) (lf 15839084708) (lf 15839084708)) (node (lf 66526963769431) (lf 1135024762163740736) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664576181) (lf 122609103093820) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1187983) (lf 878297594512916496) (lf 1044926379995103270) (lf 1187983)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 1004384089891045384) (lf 1843297) (lf 1843297)) (node (lf 16846315739) (lf 738665108095467528) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 1135002774548742190) (lf 990902974870536252) (lf 14698111123)) (node (lf 1441222253865320480) (lf 1080987063388209192) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577781927) (lf 120959097602060) (lf 16577781927) (lf 16577781927)) (node (lf 8658034753) (lf 8560181037701221892104) (lf 8658034753) (lf 8658034753))) (node (node (lf 15100813457) (lf 1080983768276009050) (lf 15100813457) (lf 15100813457)) (node (lf 7315628045) (lf 8855401024664405458996) (lf 7315628045) (lf 7315628045)) (node (lf 16175194347) (lf 105014501015590) (lf 16175194347) (lf 16175194347)) (node (lf 3326247) (lf 120952453562380) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 909828290805055524) (lf 79791760605864921497911300)) (node (lf 1974417) (lf 1116978477548240924) (lf 1974417) (lf 1974417)) (node (lf 104576584825608357357895706) (lf 8043744296414825070664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 1062958370959122502) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 783715955829489692) (lf 1098979476094484530) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 900818886352863272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 909832137216704520) (lf 1925349) (lf 1925349)) (node (lf 139105067245805) (lf 828743704423596040) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280084) (lf 1135014320695902262) (lf 1098987168514900038) (lf 85837127663781805736280084)) (node (lf 127008023060679) (lf 963865983540789294) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 1004400583371014164) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 9003056017858387312648) (lf 3285391) (lf 3285391))) (node (node (lf 12148056197) (lf 8264843985735028801552) (lf 12148056197) (lf 12148056197)) (node (lf 15101190289) (lf 1008906378532094006) (lf 15101190289) (lf 15101190289)) (node (lf 1657395039200706664) (lf 1098983323579875366) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3408183) (lf 120952453791756) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 1062977062656868364) (lf 155653)) (node (lf 30239724216359) (lf 900799095143464976) (lf 30239724216359) (lf 30239724216359)) (node (lf 16175079569) (lf 8265105215404137693238) (lf 16175079569) (lf 16175079569)) (node (lf 1974511) (lf 93464864194602) (lf 1974511) (lf 1974511))) (node (node (lf 1138699) (lf 3178857) (lf 1098979475154960420) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 9297942725255005323292) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510733373595) (lf 8265123239698251857992) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130803) (lf 111063492919370) (lf 16712130803) (lf 16712130803))) (node (node (lf 3556941843) (lf 927831143905607708) (lf 1062947375842558002) (lf 3556941843)) (node (lf 136351858475188) (lf 1135006070465789992) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990887) (lf 122604674023432) (lf 1990887) (lf 1990887)) (node (lf 141304224653533) (lf 8559955857719852957704) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 87971467575444) (lf 927843788759089210) (lf 8707809069770579001418) (lf 87971467575444)) (node (lf 8486466157489772093634) (lf 1135002771931004974) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899593) (lf 1004411578487455764) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178761) (lf 81367887151116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3342661) (lf 828760197903564820) (lf 1335443)) (node (lf 22542605918217) (lf 8264952072126085890064) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092909203) (lf 8265105217603160948794) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 122607492595762) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 9002920925262728740900) (lf 9887580933094851559428)) (node (lf 1482805) (lf 8855274910680699322396) (lf 1482805) (lf 1482805)) (node (lf 6241869853) (lf 8265123247394833252438) (lf 6241869853) (lf 6241869853)) (node (lf 13872528070710259417176) (lf 1044950569250971730) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 5838659603) (lf 13086752808) (lf 12348751932) (lf 5838659603)) (node (lf 1126004372998078634) (lf 117653516058664) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 893029) (lf 105014500835340) (lf 893029) (lf 893029)) (node (lf 974959) (lf 8707610875103090622472) (lf 974959) (lf 974959))) (node (node (lf 1319067) (lf 131952334995520) (lf 9003074078436385194076) (lf 1319067)) (node (lf 12101532535098123534344) (lf 819754092523339828) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726059) (lf 860278799299035172) (lf 15906726059) (lf 15906726059)) (node (lf 3375385) (lf 1044925280483049484) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 1098959680723976212) (lf 11074183301)) (node (lf 15772016811) (lf 1116971880478670864) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038939215151126) (lf 1135017065582231616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329300533) (lf 120958627864668) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11745222791) (lf 3359103) (lf 990893084232089638) (lf 11745222791)) (node (lf 134702322573477) (lf 9150485866255372320796) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980353181) (lf 9298276029010826690656) (lf 16980353181) (lf 16980353181)) (node (lf 8389615731) (lf 1044956066809110620) (lf 8389615731) (lf 8389615731))) (node (node (lf 1261056276323024904) (lf 900827139535339566) (lf 134152767570008) (lf 1261056276323024904)) (node (lf 532543) (lf 1117005965339246632) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 108858027065356) (lf 7047274535) (lf 7047274535)) (node (lf 2023615) (lf 990893082218823688) (lf 2023615) (lf 2023615))) (node (node (lf 2214830097) (lf 1080977173353726030) (lf 2214830097) (lf 2214830097)) (node (lf 1053955576127045770) (lf 7896107282434980642868) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177957) (lf 122606553071652) (lf 16175177957) (lf 16175177957)) (node (lf 3522847) (lf 111063023042572) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 747687704002871332) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 783712100156768284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769417) (lf 1080987063388209216) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114405) (lf 127556167467068) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422724115) (lf 900827137522073616) (lf 801734196187250730) (lf 3422724115)) (node (lf 101717107957927) (lf 9298239962830412316700) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450662432) (lf 860280996443275272) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9298289549712696230074) (lf 74770817318920) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 963877534721294388) (lf 129749620555836) (lf 1286173)) (node (lf 178127595175940) (lf 1135043453861691432) (lf 178127595175940) (lf 178127595175940)) (node (lf 62129454243913) (lf 129755190755340) (lf 62129454243913) (lf 62129454243913)) (node (lf 17249050865) (lf 8707773004689676255240) (lf 17249050865) (lf 17249050865))) (node (node (lf 352291) (lf 1080987068958376032) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 9150566944242804670516) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 1004413778718703654) (lf 16040911055) (lf 16040911055)) (node (lf 3309867) (lf 1044943972181000204) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 9518673074317735018500) (lf 3350935) (lf 828752501322055700) (lf 9518673074317735018500)) (node (lf 88859811084653856798556166) (lf 1008885487810969616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131956429406352) (lf 927843783054721082) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952557) (lf 1044940128319766570) (lf 17248952557) (lf 17248952557))) (node (node (lf 2885804043) (lf 3285391) (lf 1044925280483246116) (lf 2885804043)) (node (lf 100617462112403) (lf 7600869292068403839004) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407855771) (lf 9150593976835685220424) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577880279) (lf 1044946177043005514) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 1008892084880695324) (lf 7748542335944778924082) (lf 10537312403)) (node (lf 16644513972) (lf 1116992771199516712) (lf 16644513972) (lf 16644513972)) (node (lf 1925315) (lf 1044909887320743944) (lf 1925315) (lf 1925315)) (node (lf 1153060609606975708) (lf 738665109706276872) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120956816408724) (lf 1008908582051905594) (lf 1062960569982320714) (lf 120956816408724)) (node (lf 8486466157489704943750) (lf 8855337970971087274030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461640) (lf 1004418175557320724) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244301) (lf 1044916484389896204) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3293511) (lf 8707664924895688933396) (lf 872488965)) (node (lf 1333122667058085924) (lf 819734301314039824) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 16443400341) (lf 8855446063959214129210) (lf 16443400341) (lf 16443400341)) (node (lf 16443662515) (lf 1099000916571226162) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 3449251) (lf 1062939679261392932) (lf 3154255887)) (node (lf 29140480991253) (lf 927827290380304412) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057693) (lf 9150593984532266614870) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775456441) (lf 1099000918718709842) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159239) (lf 117658683621416) (lf 134152767569980) (lf 12282159239)) (node (lf 35738222026805) (lf 136347495432232) (lf 35738222026805) (lf 35738222026805)) (node (lf 827429) (lf 93464864047116) (lf 827429) (lf 827429)) (node (lf 115457138689183988937637950) (lf 8560054936911655288840) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 927851487487967304) (lf 1826977) (lf 1826977)) (node (lf 15638012041) (lf 8264979113515059462196) (lf 15638012041) (lf 15638012041)) (node (lf 16846250155) (lf 105015709827108) (lf 16846250155) (lf 16846250155)) (node (lf 3522841) (lf 91263491948556) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 7748542319452104507412) (lf 4764803079)) (node (lf 102816082649227) (lf 8043681215233716191248) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116066455) (lf 1080977167783411776) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724918087124272316468) (lf 129757338861676) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187857) (lf 3506559) (lf 909818389160493094) (lf 1187857)) (node (lf 134702591025301) (lf 9150512887853136592924) (lf 134702591025301) (lf 134702591025301)) (node (lf 778331) (lf 105014501302310) (lf 778331) (lf 778331)) (node (lf 8255332443) (lf 1062977062656868447) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107144219) (lf 981880387217866798) (lf 1062977067757174888) (lf 6107144219)) (node (lf 1564859) (lf 1080981565829988392) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 122609103093772) (lf 16040927463) (lf 16040927463)) (node (lf 2105473) (lf 891787497708158984) (lf 2105473) (lf 2105473))) (node (node (lf 532513) (lf 1008923977362178134) (lf 532513) (lf 532513)) (node (lf 893003) (lf 9298059832039456702516) (lf 893003) (lf 893003)) (node (lf 1957999) (lf 1098983323445657636) (lf 1957999) (lf 1957999)) (node (lf 3260709) (lf 127555697704972) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541129293831) (lf 3408225) (lf 765702102512386084) (lf 22541129293831)) (node (lf 11745419407) (lf 85766202261532) (lf 11745419407) (lf 11745419407)) (node (lf 12691900407449987498056) (lf 1135039055815114816) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104664461493) (lf 1004413780866187334) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82814444134824463330082835) (lf 981891930814890000) (lf 1044928579018129450) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 927837185984806952) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 101164197339144) (lf 843877) (lf 843877)) (node (lf 68727329366077) (lf 74772696367112) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537319477261) (lf 100066497396790) (lf 1098999263142838332) (lf 33537319477261)) (node (lf 12027664488512367419398) (lf 8043591159733843034158) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 66528037642281) (lf 134148203995148) (lf 66528037642281) (lf 66528037642281)) (node (lf 17248952545) (lf 1044909887320686600) (lf 17248952545) (lf 17248952545))) (node (node (lf 1400995) (lf 1135043458626453624) (lf 1400995) (lf 1400995)) (node (lf 16040714439) (lf 9298167918430513791028) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 91265841168422) (lf 1974385) (lf 1974385)) (node (lf 3506479) (lf 111056580591628) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 8560027921910960783380) (lf 1335429)) (node (lf 127005875364007) (lf 6641611572038928285712) (lf 127005875364007) (lf 127005875364007)) (node (lf 1522266157846519826) (lf 1116994970222854202) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1974505) (lf 105015709941810) (lf 1974505) (lf 1974505))) (node (node (lf 13624270987) (lf 3457393) (lf 891802892078989348) (lf 13624270987)) (node (lf 102816619585683) (lf 8855247889082935050268) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 9298276015816687157320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 1062960569982378058) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147990677) (lf 1080971123422527516) (lf 1044932977064869938) (lf 12147990677)) (node (lf 94905178124558541550665754) (lf 927843783054671912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1597603) (lf 1098983321566609416) (lf 1597603) (lf 1597603)) (node (lf 1056891) (lf 8117306057544056471560) (lf 1056891) (lf 1056891))) (node (node (lf 270351) (lf 109964249595968) (lf 9003074068540780544074) (lf 270351)) (node (lf 4899528713) (lf 9150512897748741242926) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 990873288258060308) (lf 1925227) (lf 1925227)) (node (lf 3457297) (lf 801730896981164044) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 990893083024130068) (lf 1409392645)) (node (lf 32438747488267) (lf 9150422809263519252496) (lf 32438747488267) (lf 32438747488267)) (node (lf 134155184259220) (lf 9298239979323086733370) (lf 134155184259220) (lf 134155184259220)) (node (lf 16846315699) (lf 108864470450246) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239495) (lf 3187075) (lf 8707908128071660404772) (lf 3154239495)) (node (lf 64325524299813) (lf 1080949679992602652) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103322218715) (lf 9298276023513268551766) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956185273) (lf 127556167467096) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5972877333) (lf 131952334995496) (lf 1062958376059502662) (lf 5972877333)) (node (lf 68723570860085) (lf 981894675969933352) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443613413) (lf 122607492284428) (lf 16443613413) (lf 16443613413)) (node (lf 2105567) (lf 801715506368626696) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 1008916280780783688) (lf 1826971) (lf 1826971)) (node (lf 7181295691) (lf 900818886352961588) (lf 7181295691) (lf 7181295691)) (node (lf 7584194667) (lf 122606552842276) (lf 7584194667) (lf 7584194667)) (node (lf 3473693) (lf 101166478606348) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3178841) (lf 1062930883168370708) (lf 9597689991)) (node (lf 1400997) (lf 9298059812248247402512) (lf 1400997) (lf 1400997)) (node (lf 1108007568553853078) (lf 1008923970718318656) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114419) (lf 108864469516348) (lf 16712114419) (lf 16712114419))) (node (node (lf 1224996691971784716) (lf 89619861667856) (lf 1044926379994873894) (lf 1224996691971784716)) (node (lf 1098979476296319124) (lf 9150548916650155622428) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827035) (lf 74773166129160) (lf 1827035) (lf 1827035)) (node (lf 16980599019) (lf 1099008059235991647) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 1080959579020197934) (lf 1044943972181000252) (lf 12550643867)) (node (lf 1441222253865320508) (lf 1080983764853276712) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16040911047) (lf 12818513932) (lf 16040911047) (lf 16040911047)) (node (lf 8658067521) (lf 1062924286098374664) (lf 8658067521) (lf 8658067521))) (node (node (lf 6510092321) (lf 1135024766928781398) (lf 6510092321) (lf 6510092321)) (node (lf 893021) (lf 9298086853637220974644) (lf 893021) (lf 893021)) (node (lf 7584210991) (lf 1004400584578973734) (lf 7584210991) (lf 7584210991)) (node (lf 3211559) (lf 111055640952844) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 801730899531415588) (lf 4899086345)) (node (lf 1433745) (lf 981870486713860124) (lf 1433745) (lf 1433745)) (node (lf 104576584825608357357961290) (lf 8855365006862502707272) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023543) (lf 990900776048754758) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1116999919636250640) (lf 101167015624754) (lf 14161191059)) (node (lf 135801968320663) (lf 1135002771930857512) (lf 135801968320663) (lf 135801968320663)) (node (lf 942187) (lf 891817738707189768) (lf 942187) (lf 942187)) (node (lf 114852675792889672658419772) (lf 1098953083653816328) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 1080963977066709046) (lf 9002920943954426413126) (lf 51131384569869)) (node (lf 118211393167559) (lf 837765192497971246) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487820840) (lf 860278798225293332) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195139) (lf 8707854069482969071624) (lf 3195139) (lf 3195139))) (node (node (lf 10773348921001831055364) (lf 702640711002193936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16174932169) (lf 837769590544482358) (lf 16174932169) (lf 16174932169)) (node (lf 1657386792662171752) (lf 1044940128051331110) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3309875) (lf 1098989367538040844) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8560036929110215540756) (lf 1335431)) (node (lf 1035927981531652258) (lf 810727102059282448) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16309215443) (lf 9298059835337991585850) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 1004411580500721714) (lf 7852679219) (lf 7852679219))) (node (node (lf 909820593553129611) (lf 3178869) (lf 909817290588504100) (lf 909820593553129611)) (node (lf 8929061901273753084066) (lf 8264961085922410414108) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510321755) (lf 8265123242996786741326) (lf 6510321755) (lf 6510321755)) (node (lf 66528306077785) (lf 115461539430482) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 188435) (lf 100066497314856) (lf 9003074055346641010738) (lf 188435)) (node (lf 138001260109995) (lf 1116994970222805032) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 122605478772748) (lf 7852597349) (lf 7852597349)) (node (lf 1056831) (lf 828753600028393480) (lf 1056831) (lf 1056831))) (node (node (lf 188431) (lf 119857706909760) (lf 1098999263142838360) (lf 188431)) (node (lf 7047159881) (lf 9298122879135705120814) (lf 7047159881) (lf 7047159881)) (node (lf 7181262891) (lf 1062930883168428052) (lf 7181262891) (lf 7181262891)) (node (lf 3178773) (lf 909817289648668684) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3490127) (lf 909808493555843092) (lf 172037)) (node (lf 10994736881380117200906) (lf 963849490866372624) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106587207) (lf 981894675969933376) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867123) (lf 122609103994954) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 3416479) (lf 801731997163995174) (lf 9731956871)) (node (lf 101716973740197) (lf 7896107269240841109532) (lf 101716973740197) (lf 101716973740197)) (node (lf 139103053766813) (lf 9298239996915272777818) (lf 139103053766813) (lf 139103053766813)) (node (lf 1121531563521933496) (lf 129757338239064) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1261025489326342152) (lf 878301994572759086) (lf 1062964973129269330) (lf 1261025489326342152)) (node (lf 68723839311901) (lf 1135017065582231592) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 12818284556) (lf 1892455) (lf 1892455)) (node (lf 2056415) (lf 101164197052424) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 1135017070347386952) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 1008905279020466228) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091627) (lf 1004413778584485924) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408159) (lf 945853783786012684) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 9003074038853966594068) (lf 11208351879)) (node (lf 1433647) (lf 9150548910053085855760) (lf 1433647) (lf 1433647)) (node (lf 6510288983) (lf 1008926169741606976) (lf 6510288983) (lf 6510288983)) (node (lf 16443662517) (lf 122609640030268) (lf 16443662517) (lf 16443662517))) (node (node (lf 1187977) (lf 878301992559493136) (lf 1062940778773020710) (lf 1187977)) (node (lf 65424633258023) (lf 8855446047466539712540) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695256) (lf 860277697908342792) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16846315707) (lf 747672307484426248) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 1135014320159031342) (lf 1062960569982206012) (lf 12550627467)) (node (lf 1630403) (lf 1117015860944044072) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 120952655151116) (lf 15503777959) (lf 15503777959)) (node (lf 8657969249) (lf 8707754990291166740488) (lf 8657969249) (lf 8657969249))) (node (node (lf 123156108116112) (lf 1080983770423492698) (lf 123156108116112) (lf 123156108116112)) (node (lf 1495254456089526284) (lf 9150548929844295155764) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175194343) (lf 122606687060006) (lf 16175194343) (lf 16175194343)) (node (lf 3424553) (lf 127550328635404) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79174032212100) (lf 3228003) (lf 101166076330020) (lf 79174032212100)) (node (lf 16107552912) (lf 1134992876326158364) (lf 16107552912) (lf 16107552912)) (node (lf 121510733439179) (lf 8265105225299742343240) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147447) (lf 1062972120894373958) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 878301993364799516) (lf 909824986230259762) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 927840484519739432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 1004413776705437704) (lf 1990885) (lf 1990885)) (node (lf 139105067245789) (lf 666607515668217864) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 102258876825635) (lf 8707854103567829532742) (lf 85837127663781805736280076)) (node (lf 118210990497927) (lf 981880382318706734) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 105015709696020) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293443) (lf 9003074032256896827400) (lf 3293443) (lf 3293443))) (node (node (lf 15369412773) (lf 9150287701274697891856) (lf 15369412773) (lf 15369412773)) (node (lf 16174932113) (lf 1080963973643763766) (lf 16174932113) (lf 16174932113)) (node (lf 132507192107241) (lf 1099000915765919782) (lf 132507192107241) (lf 132507192107241)) (node (lf 3424567) (lf 127550328864780) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 1099008059235991564) (lf 286725)) (node (lf 25841275035655) (lf 927820693310341136) (lf 25841275035655) (lf 25841275035655)) (node (lf 131956429406408) (lf 8265123229802647207990) (lf 131956429406408) (lf 131956429406408)) (node (lf 16175177961) (lf 122606955495466) (lf 16175177961) (lf 16175177961))) (node (node (lf 1812045835) (lf 3211625) (lf 909817289648865316) (lf 1812045835)) (node (lf 92487031301390908245950482) (lf 6862999529118679597084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139035) (lf 8855419050058031251528) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130791) (lf 111057050468426) (lf 16712130791) (lf 16712130791))) (node (node (lf 3557007381) (lf 927848736091652124) (lf 1098976173398392882) (lf 3557007381)) (node (lf 136351858475188) (lf 100059853537320) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892547) (lf 990896930509520904) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 8707529810309797806088) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084564) (lf 963877535123947578) (lf 9002956974950468698186) (lf 990879889489084564)) (node (lf 7896134315035445444742) (lf 7600959373956556062766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 909808494965243924) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211529) (lf 891794094777597964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3162439) (lf 801722101559345172) (lf 1597587)) (node (lf 57727112241189) (lf 8855247882485865283600) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206034056095482002) (lf 9298122885732774887482) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 1044940128856637490) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 3375481) (lf 945846087607533604) (lf 1171471)) (node (lf 33538661834789) (lf 9150422815860589019164) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605853) (lf 8855419057754612645974) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710125199448) (lf 1062964968028889170) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 5838921751) (lf 109955994943523) (lf 120958627840060) (lf 5838921751)) (node (lf 1126004372998078618) (lf 119852807749672) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 91265840758796) (lf 7315693605) (lf 7315693605)) (node (lf 974911) (lf 9002758780282980319240) (lf 974911) (lf 974911))) (node (node (lf 1319063) (lf 131954482479168) (lf 9003074085033454960744) (lf 1319063)) (node (lf 15638012103) (lf 837768491032854580) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 1004393987374891044) (lf 16040943819) (lf 16040943819)) (node (lf 3424537) (lf 1062939679260966924) (lf 3424537) (lf 3424537)))) (node (node (node (lf 90169886703749) (lf 3293523) (lf 7453376399873705295892) (lf 90169886703749)) (node (lf 12550758539) (lf 1134986279256588304) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215052822) (lf 963883575726948416) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681444) (lf 127556168122472) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 3383707) (lf 1044936279760633894) (lf 13892706439)) (node (lf 134702322573461) (lf 9298059818845317169180) (lf 134702322573461) (lf 134702322573461)) (node (lf 1135030266232520860) (lf 9298276037806919712880) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615723) (lf 1062970465587028060) (lf 8389615723) (lf 8389615723))) (node (node (lf 1261056276323008520) (lf 927848737299611694) (lf 1044956072177893468) (lf 1261056276323008520)) (node (lf 516155) (lf 1135020364117164072) (lf 516155) (lf 516155)) (node (lf 7449927751) (lf 122608834625548) (lf 7449927751) (lf 7449927751)) (node (lf 1958111) (lf 1044936277747367944) (lf 1958111) (lf 1958111))) (node (node (lf 4362346525) (lf 1117005970372755534) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173196812426) (lf 8265042163909842763828) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980517101) (lf 990882084351082532) (lf 16980517101) (lf 16980517101)) (node (lf 3178789) (lf 115461069619212) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 8117315080136474017828) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 810733698323644444) (lf 11745452199) (lf 11745452199)) (node (lf 6510288969) (lf 1117015860944044096) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205941) (lf 129757338239036) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 101166478753834) (lf 5570207763)) (node (lf 101717107957911) (lf 9298275991627431346204) (lf 101717107957911) (lf 101717107957911)) (node (lf 17248821469) (lf 860285394489851912) (lf 17248821469) (lf 17248821469)) (node (lf 2072701) (lf 891787497707765768) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 1008905279020367907) (lf 134148203937852) (lf 15944730714125)) (node (lf 1630279) (lf 810743594733699118) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 129749620613132) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249050849) (lf 945830694444744712) (lf 17249050849) (lf 17249050849))) (node (node (lf 417827) (lf 1117015865977405536) (lf 417827) (lf 417827)) (node (lf 13893198023) (lf 9298140896832749518900) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 945860936248999974) (lf 16040911023) (lf 16040911023)) (node (lf 3326251) (lf 1062958370958917644) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 738671706776043540) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1080943082922639376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131956429357200) (lf 981886979388473402) (lf 131956429357200) (lf 131956429357200)) (node (lf 1974509) (lf 1044928579018416170) (lf 1974509) (lf 1974509))) (node (node (lf 5033287691) (lf 3375473) (lf 1062939679261163556) (lf 5033287691)) (node (lf 133602945179827) (lf 7896017197248293535772) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407790235) (lf 9298167929425630068808) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577880247) (lf 1044946171204460618) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147925139) (lf 1008895937198424092) (lf 8560199075189475590194) (lf 12147925139)) (node (lf 1531963) (lf 1135007169977434152) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 1062954524547579912) (lf 1925283) (lf 1925283)) (node (lf 1153060609606910172) (lf 7305649318299359805448) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 120957017759892) (lf 1008913531397734458) (lf 1098989367538155594) (lf 120957017759892)) (node (lf 1646665) (lf 9150485876150976970798) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 105013293285396) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375377) (lf 1062930883167813644) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 9002812830075578630164) (lf 1409359877)) (node (lf 1333122667058085896) (lf 837748699823554576) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16443482261) (lf 9150593969139103825978) (lf 16443482261) (lf 16443482261)) (node (lf 16577880275) (lf 12819300412) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 3473785) (lf 1098968476817227812) (lf 5301739535)) (node (lf 64324987412517) (lf 963856087936139292) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369885) (lf 9298167937122211463254) (lf 8389369885) (lf 8389369885)) (node (lf 141303956283625) (lf 120959097602136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 119857706909736) (lf 108863999901766) (lf 14429642887)) (node (lf 35738222026781) (lf 138546787123240) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906709733) (lf 122606955347980) (lf 15906709733) (lf 15906709733)) (node (lf 2105595) (lf 8707628889501600137224) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 963880284506996808) (lf 1269911) (lf 1269911)) (node (lf 127556839325832) (lf 8855274923874838855732) (lf 127556839325832) (lf 127556839325832)) (node (lf 15772246187) (lf 101166076387364) (lf 15772246187) (lf 15772246187)) (node (lf 3375389) (lf 909818389160312844) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3473751) (lf 8560199058696801173524) (lf 2617368583)) (node (lf 129205167055019) (lf 8265042144118633463824) (lf 129205167055019) (lf 129205167055019)) (node (lf 1108007568553951430) (lf 1117005965339246656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13724936101522781798452) (lf 134153237889140) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9346855575561) (lf 3539327) (lf 945847186716327974) (lf 9346855575561)) (node (lf 134702322458773) (lf 9298086840443081441308) (lf 134702322458773) (lf 134702322458773)) (node (lf 778327) (lf 122609103093823) (lf 778327) (lf 778327)) (node (lf 8255266907) (lf 1062977070374420584) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107389979) (lf 981891932828155950) (lf 1099005864776204392) (lf 6107389979)) (node (lf 1564855) (lf 1117010363385823272) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 115461539381260) (lf 16577798375) (lf 16577798375)) (node (lf 8658067577) (lf 74772696760328) (lf 8658067577) (lf 8658067577))) (node (node (lf 794657) (lf 1080981571400237142) (lf 794657) (lf 794657)) (node (lf 614413) (lf 8265069185507607035956) (lf 614413) (lf 614413)) (node (lf 7584211051) (lf 1099000915631702052) (lf 7584211051) (lf 7584211051)) (node (lf 3309861) (lf 129754720993292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133315338247) (lf 3440993) (lf 828760198977306660) (lf 40133315338247)) (node (lf 16040452263) (lf 900805692213231644) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1135043453861691456) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 1004418178912763974) (lf 16980549813) (lf 16980549813))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 8560181056392919564330) (lf 10134659219)) (node (lf 135802102669463) (lf 1008901980485435432) (lf 135802102669463) (lf 135802102669463)) (node (lf 942181) (lf 122607895642120) (lf 942181) (lf 942181)) (node (lf 68727329235005) (lf 990866690986311688) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 107214598045750) (lf 1062977062656868412) (lf 33537050976269)) (node (lf 12027736546106405347334) (lf 8264952088618760306734) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129453998121) (lf 134155384815628) (lf 62129453998121) (lf 62129453998121)) (node (lf 1157563659344281824) (lf 1062924286098604040) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1466531) (lf 702640709391581200) (lf 1466531) (lf 1466531)) (node (lf 13893165199) (lf 9150666023434607001652) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186217) (lf 122606687289382) (lf 70926084186217) (lf 70926084186217)) (node (lf 3522863) (lf 990902974870536204) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 8707601874500905631764) (lf 1597573)) (node (lf 127005338427527) (lf 7379481334988652527632) (lf 127005338427527) (lf 127005338427527)) (node (lf 1522279351986053138) (lf 1135009369000771642) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 2105585) (lf 122607895986226) (lf 2105585) (lf 2105585))) (node (node (lf 11476885643) (lf 3482023) (lf 8117459195324550135844) (lf 11476885643)) (node (lf 133603213631667) (lf 9150395794262824747036) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 8043744299713359953998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9150697582724241866934) (lf 1062972121162809418) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12147925125) (lf 1116999920441557020) (lf 1062947375842787378) (lf 12147925125)) (node (lf 94905178124558541550600218) (lf 981886979388424232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 1099000913752653832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056887) (lf 8560027915313891016712) (lf 1056887) (lf 1056887))) (node (node (lf 778273) (lf 113262784528448) (lf 1062964968028831826) (lf 778273)) (node (lf 57730333745223) (lf 9298086850338686091310) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742795) (lf 1044940126843371540) (lf 7315742795) (lf 7315742795)) (node (lf 3490065) (lf 101166075904012) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 1044936278552674324) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 9297996761853464100880) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16376283284) (lf 9298276008120105762874) (lf 16376283284) (lf 16376283284)) (node (lf 16309182643) (lf 122608835559494) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723143) (lf 3219847) (lf 9003056033251550101540) (lf 5301723143)) (node (lf 64325524299797) (lf 1116978477548437532) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709890977949) (lf 8855446081551400173658) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284712) (lf 127550328922200) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5972959253) (lf 131954482479144) (lf 111063023157322) (lf 5972959253)) (node (lf 68723570860061) (lf 1008916274136809512) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676901) (lf 12819300364) (lf 15906676901) (lf 15906676901)) (node (lf 2105535) (lf 8560090965708674318344) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 1080973869248479267) (lf 1237135) (lf 1237135)) (node (lf 7181393995) (lf 927840484519837748) (lf 7181393995) (lf 7181393995)) (node (lf 68727060930661) (lf 891817740586237988) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490077) (lf 93464394285068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 1098959680724205588) (lf 10134560903)) (node (lf 1941675) (lf 7896134284241535614992) (lf 1941675) (lf 1941675)) (node (lf 9076798001593970114710) (lf 1080981565829988416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320629) (lf 122608834625596) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224996691971784712) (lf 107212047712272) (lf 1062940778772791334) (lf 1224996691971784712)) (node (lf 1098977826827436180) (lf 8265123215508996046876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827031) (lf 122604673400840) (lf 1827031) (lf 1827031)) (node (lf 16980599003) (lf 1099008066416705644) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 1116988376039227438) (lf 945866977925742652) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 1117012562409111592) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 6376062988) (lf 16040911015) (lf 16040911015)) (node (lf 8658034801) (lf 1098953083654209544) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813393) (lf 1008926174237950042) (lf 10805813393) (lf 10805813393)) (node (lf 761869) (lf 8043744285419708792884) (lf 761869) (lf 761869)) (node (lf 7449960527) (lf 105015709843494) (lf 7449960527) (lf 7449960527)) (node (lf 3227943) (lf 115454224334860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 9002812838871671652388) (lf 40134926016521)) (node (lf 1974447) (lf 1008892084880736284) (lf 1974447) (lf 1974447)) (node (lf 104575551798932480008470554) (lf 9150512912042392404040) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121147507) (lf 1044943978019749958) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013723795) (lf 1135014318145765392) (lf 990893085037396018) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 837768490630152232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13060808272824844976162) (lf 891787499385962504) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 114852675792889672658288700) (lf 6051198663690790535176) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85835946946058649289785356) (lf 1080971125167358006) (lf 1044943972181147718) (lf 85835946946058649289785356)) (node (lf 127007486189767) (lf 900815587818078254) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807456308923179341512744) (lf 1004393986301149204) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3219847) (lf 9003001974662858768392) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414891845003001860) (lf 7379400270195359711248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893181585) (lf 900819985864589366) (lf 13893181585) (lf 13893181585)) (node (lf 1657395039200723052) (lf 1062954526560845862) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391797) (lf 1062964968028782604) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 8707610881700160389140) (lf 1597575)) (node (lf 1035923583015338118) (lf 7379508356586416799760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 8265069188806141919290) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 1004413779524010034) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140957195) (lf 3277173) (lf 8117477209723059650596) (lf 1140957195)) (node (lf 8929043885775664726162) (lf 837755296893321244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725987057755) (lf 8855446074954330406990) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259515496) (lf 115455096979538) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 450583) (lf 102265520603176) (lf 108863999754300) (lf 450583)) (node (lf 138001260109979) (lf 1135009369000722472) (lf 138001260109979) (lf 138001260109979)) (node (lf 860261) (lf 105014366601228) (lf 860261) (lf 860261)) (node (lf 1007735) (lf 747672308961034248) (lf 1007735) (lf 1007735))) (node (node (lf 778263) (lf 119859854393408) (lf 1062977062656868440) (lf 778263)) (node (lf 5973286921) (lf 8855446057362144362542) (lf 5973286921) (lf 5973286921)) (node (lf 16040960235) (lf 1062972117538930708) (lf 16040960235) (lf 16040960235)) (node (lf 3277077) (lf 945846087204503564) (lf 3277077) (lf 3277077)))) (node (node (node (lf 303109) (lf 3539279) (lf 81369766526996) (lf 303109)) (node (lf 90068884532267569981440010) (lf 981863889644290064) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106587159) (lf 1008916274136809536) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329415221) (lf 122609640865874) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892722831) (lf 3473789) (lf 801731999043043366) (lf 13892722831)) (node (lf 101716973740181) (lf 8043681221830785957916) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980386013) (lf 9298276025712291807322) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410315186360) (lf 134153237332056) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10330573015638220111880) (lf 837765199141748782) (lf 120958627840088) (lf 10330573015638220111880)) (node (lf 68723570810909) (lf 981897974504865832) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449944167) (lf 6375833612) (lf 7449944167) (lf 7449944167)) (node (lf 2056383) (lf 891813890416492552) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 963883583041880142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509461643) (lf 1080962874132135988) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175177963) (lf 945860936114782244) (lf 16175177963) (lf 16175177963)) (node (lf 3440927) (lf 97862440861708) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 828753601907441700) (lf 13355835527)) (node (lf 25841409253391) (lf 8265123208911926280208) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526426882121) (lf 1080983764853276736) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104933028069) (lf 12818513980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319057) (lf 837759150552727568) (lf 8560280133385698639910) (lf 1319057)) (node (lf 11437260579116744491030) (lf 9150593952646429409308) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12986944728738600517664) (lf 1004392885984198664) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16846250203) (lf 765686706262343688) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 98960341893155) (lf 1098989367538040892) (lf 14698111115)) (node (lf 1663171) (lf 1135030259721961512) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 122610311200780) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8657969217) (lf 9002902895471056437256) (lf 8657969217) (lf 8657969217))) (node (node (lf 1335331) (lf 1117012567442522202) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 9298122882434240004148) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 891817740720455718) (lf 16175194319) (lf 16175194319)) (node (lf 3457321) (lf 129749620326412) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900799099506311300) (lf 3260771) (lf 990893084097871908) (lf 900799099506311300)) (node (lf 1466419) (lf 783712101364776988) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 8855401035659521736776) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986896951) (lf 1098987173548294214) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 89620667170844) (lf 97862440943666) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1008905279020367912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 945830694914506760) (lf 1876163) (lf 1876163)) (node (lf 139105067180253) (lf 7305577260705321746440) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736230924) (lf 102265520652346) (lf 9003002008747719229510) (lf 85837127663781805736230924)) (node (lf 127007083520135) (lf 1008901980485582894) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915977) (lf 122607895740436) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 765693303332175884) (lf 3318163) (lf 3318163))) (node (node (lf 15369281669) (lf 9297861653864642740240) (lf 15369281669) (lf 15369281669)) (node (lf 16175079625) (lf 1135007169977516086) (lf 16175079625) (lf 16175079625)) (node (lf 16175194349) (lf 105015709876266) (lf 16175194349) (lf 16175194349)) (node (lf 3473719) (lf 129749620555788) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 6125057704176870785044) (lf 155655)) (node (lf 30239724199943) (lf 963849490866176016) (lf 30239724199943) (lf 30239724199943)) (node (lf 123159128375440) (lf 8855446061760190873654) (lf 123159128375440) (lf 123159128375440)) (node (lf 16175177961) (lf 891817740988891178) (lf 16175177961) (lf 16175177961))) (node (node (lf 2885787659) (lf 3309929) (lf 90165859549220) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 810733699129049116) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407855819) (lf 9298140907827865796680) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130775) (lf 990902975072010314) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931262867980292) (lf 963877533110681628) (lf 891810588660383794) (lf 10182836931262867980292)) (node (lf 136351858475188) (lf 1008906378532012072) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892515) (lf 1004423672310235144) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131228) (lf 6567779555349635563528) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990879889489084564) (lf 981886984287633466) (lf 990902974870650954) (lf 990879889489084564)) (node (lf 8486430125394151096454) (lf 7896107279136445759534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 1004413777510744084) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293449) (lf 909808493555515404) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7453286327881157722132) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 9150395787665754980368) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443482323) (lf 8265123232001670463546) (lf 16443482323) (lf 16443482323)) (node (lf 16846332147) (lf 1062972119552196658) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 3408249) (lf 990882084149723172) (lf 1140973579)) (node (lf 33538661834773) (lf 9297996768450533867548) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389402717) (lf 9150566962934502342742) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554793) (lf 1062972121699680338) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 109964249595944) (lf 127555697705020) (lf 12282159251)) (node (lf 1126004372998013082) (lf 123151745286184) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 958565) (lf 122606686879756) (lf 958565) (lf 958565)) (node (lf 909407) (lf 828755799051681800) (lf 909407) (lf 909407))) (node (node (lf 1319055) (lf 136352529055808) (lf 1319055) (lf 1319055)) (node (lf 13490512009) (lf 7379535397975390371892) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 860285396368900132) (lf 16040943787) (lf 16040943787)) (node (lf 3473689) (lf 1098968476816801804) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1105927) (lf 3342675) (lf 8560181044298291658772) (lf 1105927)) (node (lf 15772115115) (lf 7600959357463881646096) (lf 15772115115) (lf 15772115115)) (node (lf 135804116164807) (lf 981897974504865856) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389300) (lf 127555697705055) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892968591) (lf 3408255) (lf 1062950678270148646) (lf 13892968591)) (node (lf 101716973625493) (lf 7896134290838605381660) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 122604673818632) (lf 1826911) (lf 1826911)) (node (lf 8389615707) (lf 1062972122370768988) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 963865988708352046) (lf 1062970470687408220) (lf 1269787)) (node (lf 516151) (lf 981902372551442472) (lf 516151) (lf 516151)) (node (lf 7449927719) (lf 111063492804620) (lf 7449927719) (lf 7449927719)) (node (lf 1958079) (lf 1062950676256882696) (lf 1958079) (lf 1958079))) (node (node (lf 6509830173) (lf 1135020368882270286) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 8855337974269622157364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484325) (lf 1044940127917113380) (lf 16980484325) (lf 16980484325)) (node (lf 3195173) (lf 12348751884) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3318163) (lf 8707610890496253411364) (lf 1122313)) (node (lf 11745452175) (lf 819740897712603164) (lf 11745452175) (lf 11745452175)) (node (lf 8120967257) (lf 1135030259721961536) (lf 8120967257) (lf 8120967257)) (node (lf 16712114357) (lf 134155384815676) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570256915) (lf 927848735286345744) (lf 101166478983210) (lf 5570256915)) (node (lf 135802102669491) (lf 95661806960680) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101304993) (lf 1004400582565707784) (lf 15101304993) (lf 15101304993)) (node (lf 70926889558077) (lf 909801896485683208) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 33537051025421) (lf 1008913530995081268) (lf 1044956066809086012) (lf 33537051025421)) (node (lf 47834058006599) (lf 7379508373079091216430) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227497) (lf 129757338238988) (lf 62129454227497) (lf 62129454227497)) (node (lf 17249018097) (lf 8707809033486695284744) (lf 17249018097) (lf 17249018097))) (node (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 16040714443) (lf 8855446060660679245876) (lf 16040714443) (lf 16040714443)) (node (lf 16040714415) (lf 1004418176765280294) (lf 16040714415) (lf 16040714415)) (node (lf 3359023) (lf 1098987168514752524) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 7453223277486374420500) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1116971880478474256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 1008908577555349562) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 1062972119015325738) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033517067) (lf 3408241) (lf 1098968476816998436) (lf 5033517067)) (node (lf 102816485367955) (lf 8043591149838238384156) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029675210) (lf 9150666034429723279432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 1044957722653294666) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 1008913529384468508) (lf 9002920932959310135346) (lf 99516339626117)) (node (lf 33539064487979) (lf 102258876825640) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 1062924286098661384) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703836) (lf 7453223270889304653832) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270363) (lf 1080966176089964602) (lf 8707854105766852788298) (lf 270363)) (node (lf 5973286983) (lf 9298059828740921819182) (lf 5973286983) (lf 5973286983)) (node (lf 1117024664621465800) (lf 81370236518420) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3408145) (lf 1098959680723648524) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 101165002358804) (lf 2483101701)) (node (lf 1333122667058069512) (lf 7379535378184181071888) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 16376365266) (lf 9298167921729048674362) (lf 16376365266) (lf 16376365266)) (node (lf 16577880243) (lf 12348809276) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 3506553) (lf 8560280132286187012132) (lf 3154239499)) (node (lf 64324987412501) (lf 981870486714056732) (lf 64324987412501) (lf 64324987412501)) (node (lf 12839492374438441861148) (lf 9150666042126304673878) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283577) (lf 120952655151192) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429905047) (lf 123151745089571) (lf 990900782021443654) (lf 14429905047)) (node (lf 68723839311931) (lf 927851479636181032) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 105015306240012) (lf 16443580645) (lf 16443580645)) (node (lf 2105591) (lf 9002776794681489833992) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 981894683016511560) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 9150422829054728552500) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 122607895871524) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391773) (lf 1044926379994693644) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 8707773011286746021908) (lf 4764852231)) (node (lf 129204361715851) (lf 8855337954478412857360) (lf 129204361715851) (lf 129204361715851)) (node (lf 999917328870719638) (lf 1135020364117164096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13724936103172250566708) (lf 134152767570015) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10035172900632860393480) (lf 734172510832263184) (lf 91265371176998) (lf 10035172900632860393480)) (node (lf 828761849185206420) (lf 8265105201110486532124) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 778319) (lf 14965997631) (lf 778319) (lf 778319)) (node (lf 8255135803) (lf 1099005865245966440) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 1008901984982138926) (lf 1099008063799459948) (lf 10537361555)) (node (lf 1564847) (lf 1135024762163740712) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 115455096930316) (lf 15638257863) (lf 15638257863)) (node (lf 8658067569) (lf 990866690986704904) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346513) (lf 1117010363385823267) (lf 4362346513) (lf 4362346513)) (node (lf 6241738765) (lf 8855364995867386429492) (lf 6241738765) (lf 6241738765)) (node (lf 7584211047) (lf 860280998456541222) (lf 7584211047) (lf 7584211047)) (node (lf 3326245) (lf 134152767569932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1140924421) (lf 3473761) (lf 801730897652367396) (lf 1140924421)) (node (lf 16040452239) (lf 927827290380107804) (lf 16040452239) (lf 16040452239)) (node (lf 51133398278219) (lf 7896134315027861192776) (lf 51133398278219) (lf 51133398278219)) (node (lf 16443547829) (lf 108858027212870) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094675) (lf 1080953530431176720) (lf 1044928579018358826) (lf 10403094675)) (node (lf 100617327796375) (lf 1080959575597105192) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 105012487749640) (lf 876647) (lf 876647)) (node (lf 68726792364093) (lf 1044909887320064008) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 900827140072210486) (lf 1099005860212703292) (lf 51129237020685)) (node (lf 12027736550504451858438) (lf 9150395804158429397038) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500509225) (lf 860277698713649172) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162371) (lf 1098953083654438920) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 6641530507245635469328) (lf 1351717) (lf 1351717)) (node (lf 8781650092016033906830) (lf 9298239976024551850036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 990896932522786854) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162419) (lf 1044946171204288524) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 9002749779680795328532) (lf 1138823)) (node (lf 127005875298439) (lf 8264925050528321617936) (lf 127005875298439) (lf 127005875298439)) (node (lf 1522279352254488594) (lf 8855337977568157040698) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 1990771) (lf 122607492366386) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 3506545) (lf 8560181053094384680996) (lf 13624369291)) (node (lf 133603213598867) (lf 9297969746852769595420) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 8265105228598277226574) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 1098989372571549770) (lf 2039929) (lf 2039929))) (node (node (lf 810733704834072708) (lf 1135014318951071772) (lf 1098976173398622258) (lf 810733704834072708)) (node (lf 94905178124557991190806554) (lf 1008908577555300392) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 105013292728332) (lf 1876069) (lf 1876069)) (node (lf 1056879) (lf 8707601867903835865096) (lf 1056879) (lf 1056879))) (node (node (lf 221207) (lf 117653516058659) (lf 1044956066809086040) (lf 221207)) (node (lf 48933166964745) (lf 8265105211006091182126) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742763) (lf 1062930883168165908) (lf 7315742763) (lf 7315742763)) (node (lf 3522833) (lf 90163980304396) (lf 3522833) (lf 3522833)))) (node (node (node (lf 106501) (lf 3408207) (lf 1062950677062189076) (lf 106501)) (node (lf 10994736881380318601250) (lf 900799095143661584) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16376365204) (lf 927851479636181056) (lf 16376365204) (lf 16376365204)) (node (lf 9224480056519836713138) (lf 111063493705802) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 3375485) (lf 9003074047650059616292) (lf 5301985295)) (node (lf 64324987297813) (lf 1134992876326354972) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353243) (lf 9150593986731289870426) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360888) (lf 129755190755416) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5972860937) (lf 136350381572136) (lf 990902981044699210) (lf 5972860937)) (node (lf 35738221977629) (lf 1080973869248479272) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547813) (lf 12348809228) (lf 16443547813) (lf 16443547813)) (node (lf 2056439) (lf 8707664918298619166728) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 1080973874818842696) (lf 1564823) (lf 1564823)) (node (lf 12175328519692063694858) (lf 963869282075672628) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8389533805) (lf 1004411579561197604) (lf 8389533805) (lf 8389533805)) (node (lf 3522845) (lf 101167015542796) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 8707854076080038838292) (lf 11208302727)) (node (lf 1941669) (lf 8265069165716397735952) (lf 1941669) (lf 1941669)) (node (lf 53332287348809) (lf 1117010363385823296) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549875) (lf 111057050353724) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971768328) (lf 783715955024183312) (lf 1098969576328626214) (lf 1224996691971768328)) (node (lf 1098979476296204436) (lf 8855419025868775440412) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827023) (lf 860268901815189512) (lf 1827023) (lf 1827023)) (node (lf 16980598971) (lf 666607512983797768) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 1116999921649516590) (lf 111056580591676) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 1135026961187029032) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 14965997580) (lf 16577781959) (lf 16577781959)) (node (lf 8658034785) (lf 891787498916200456) (lf 8658034785) (lf 8658034785))) (node (node (lf 15100813469) (lf 1008926176385433690) (lf 15100813469) (lf 15100813469)) (node (lf 892941) (lf 8265105214304626065460) (lf 892941) (lf 892941)) (node (lf 7449731119) (lf 122607895887910) (lf 7449731119) (lf 7449731119)) (node (lf 3309863) (lf 5906071564) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899282953) (lf 3162467) (lf 101166076100644) (lf 4899282953)) (node (lf 16174669969) (lf 1080949679992406044) (lf 16174669969) (lf 16174669969)) (node (lf 104576584825608357357961242) (lf 9298086864632337252424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147495) (lf 1044943972181205062) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 89620666974236) (lf 1062950679075455026) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 98960341893160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 1004411577682149384) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672121417788) (lf 6124985639985762959368) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127537679366701088780) (lf 1116999922186387510) (lf 1062958370959065158) (lf 85837127537679366701088780)) (node (lf 113812943986823) (lf 927837185984954414) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751456828358694338600) (lf 860285395295158292) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260675) (lf 8707908112678497615880) (lf 3260675) (lf 3260675))) (node (node (lf 10773348927598900822020) (lf 7895909104260166680592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16175079631) (lf 981884780365217846) (lf 16175079631) (lf 16175079631)) (node (lf 1657395039200723048) (lf 1062972118746890278) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3359031) (lf 1098993765584617484) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 828755799856988180) (lf 1204363)) (node (lf 1035927981061849222) (lf 7600869285471334072336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16309248211) (lf 9150512904345811009594) (lf 16309248211) (lf 16309248211)) (node (lf 8255332435) (lf 1004418177570586674) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140957189) (lf 3309941) (lf 8560199067492894195748) (lf 1140957189)) (node (lf 8929061900174174208146) (lf 7379535384781250838556) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555816989) (lf 9150593980134220103758) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259515480) (lf 122609640079442) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 712727) (lf 4295295011) (lf 111063023042620) (lf 712727)) (node (lf 138001260044443) (lf 109955995140136) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 90166329114636) (lf 7047258149) (lf 7047258149)) (node (lf 1007727) (lf 747672310840082440) (lf 1007727) (lf 1007727))) (node (node (lf 778255) (lf 123156241842240) (lf 1099005860212703320) (lf 778255)) (node (lf 7047028745) (lf 9150593962542034059310) (lf 7047028745) (lf 7047028745)) (node (lf 16846266603) (lf 1098983322371915796) (lf 16846266603) (lf 16846266603)) (node (lf 3293461) (lf 90165859352588) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 1044916484390223892) (lf 10000343173)) (node (lf 12550791339) (lf 1008885487811166224) (lf 12550791339) (lf 12550791339)) (node (lf 103367511432038939215151174) (lf 1080973869248479296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867109) (lf 12819300440) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222795) (lf 3506557) (lf 101166210318374) (lf 11745222795)) (node (lf 134702591025331) (lf 8265042150715703230492) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101304989) (lf 9150666047623862812768) (lf 15101304989) (lf 15101304989)) (node (lf 1153058410180968632) (lf 134155384815704) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1261056276323024916) (lf 95668450885678) (lf 127555697705048) (lf 1261056276323024916)) (node (lf 11658900736126696718364) (lf 1008919572671741992) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7986815079) (lf 14965768204) (lf 7986815079) (lf 7986815079)) (node (lf 2023663) (lf 909828288926007304) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 981897981551394894) (lf 1318945) (lf 1318945)) (node (lf 1053962173398212802) (lf 1116991671687970868) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980484331) (lf 1004418176631062564) (lf 16980484331) (lf 16980484331)) (node (lf 3473695) (lf 1098976173398310924) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 747687702123823140) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 9150593946049359642640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5973401673) (lf 1117012562409111616) (lf 5973401673) (lf 5973401673)) (node (lf 16980582645) (lf 14965997628) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 89619861864464) (lf 8707908129171172032550) (lf 1204243)) (node (lf 11437512784544503578646) (lf 9298167905236374257692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 106390194929471084095537184) (lf 860278797419986952) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846250171) (lf 801715503818178568) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 107214463828020) (lf 1044950569250865212) (lf 14698373275)) (node (lf 1728707) (lf 1117024657037197352) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 127550328922124) (lf 1908841) (lf 1908841)) (node (lf 8657838145) (lf 909801897425715208) (lf 8657838145) (lf 8657838145))) (node (node (lf 303139) (lf 1135026965952036954) (lf 303139) (lf 303139)) (node (lf 12322848423038629232654) (lf 8265123228703135580212) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943823) (lf 1004411579695415334) (lf 16040943823) (lf 16040943823)) (node (lf 3162411) (lf 134148203708428) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109960827576454) (lf 3309923) (lf 1044936279626416164) (lf 109960827576454)) (node (lf 32439284441139) (lf 7600842270470639566876) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439131) (lf 9150548940839411433544) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986798679) (lf 1099000917913403462) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 107212853215260) (lf 990889780730888242) (lf 1220629)) (node (lf 136901614297269) (lf 1080962874132037672) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876131) (lf 1004418174752014344) (lf 1876131) (lf 1876131)) (node (lf 141304224719085) (lf 7748299118475156291592) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230805) (lf 107214866481210) (lf 8707908146763358076998) (lf 121506572230805)) (node (lf 127008023109831) (lf 1080959575597252654) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 122605479100436) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326211) (lf 801722100888010764) (lf 3326211) (lf 3326211))) (node (node (lf 1026919682161262724) (lf 810727101253877776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15101141137) (lf 7896107283534492270646) (lf 15101141137) (lf 15101141137)) (node (lf 16175194349) (lf 101166479040554) (lf 16175194349) (lf 16175194349)) (node (lf 3506487) (lf 134148203937804) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p39669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46aa969c1c5065a05240bc52d182ba02e40de52cf8a5a1632966c1c710ea05e43dbc8190f6d4ace0e992b2a5931b5c191424d849a0c8a271c4c909c517662ed85d90a293c0643688a9915622a276bd2c91e0205c40b98ed69e033c040b68eeca59715442c452c99df63b8c0b78f4ea58f015c962c03f00f53fce1e583d71fe54b0e39787370e0d4b068e48362a57f0d7c21a52bd82a2060a95dc7630b8a1c2295cc4d50d1e0de422952b780e2294295ac3ad07ca0e2a959c4c90ebe137c91c8356a563269c1968990a55f0d742d68514a55b141400e821e864b0d2c19252ab8082015c03d47e590161f92954c015003a01ea953d29f25414a9600c807a84970a84013824b2547056c19352a180ae087a94fc5590aaa1d2294ec23f06450a160f28284a5371b5c19252318ec648c23c3c88710ce1e1a417c1e90aa2086a3f3c82f0fcd4a660558262864f0d2c193529786961b5c193529582a60622949c74d0c821bd2948c5e50bc21452947c1e3010e08ea946c3ad07d60e2a8bac39f072645d2945c46918f5439e230845b08be322a800cfc7026e3e027f6cfed21ce0f2c80050e787923fb280fc39f1fe314741b14fed9fe20f4c7f64f279e4e407c09b90e6a513010c08b52878e6e1cb435e52858696189c3158322a507078c047823aa50318a4218482190ce208293fc5370ce11e7e433879ea4fb18443008748a393208c3d0c80b0f4121ee28085030dc51f862ad91c88fab14b42a892508f271cf439c873704260bf40da8270824307443ad84c90ba60d24055830d10d221bc46288950f721f9c4618793112649ec13180d301aa17d42fb82310a860124043802b0b2e146411d87e30fc2219c451877b10f61f5400584f5041a048433e81a10e56051c3608326a4f7174c1a480ab04c149e62fa88b91176223a1aac75306a949de264875b09c149ae0f382cd24d549d63f7879aa4e749443b08748a4e30d6c26b84d5071549be35586b30e911fbe45987eea4db079c163926b808607fa934c5150ca21722933c0fd08490b7e1a382de8f0b1e1440e5237868648da932c35b00ba031c1c5421d83d2018c136821ca4c70b8c8e4526182aa05441e0525f901a497646287e6a4b71324270817724b321ac3d7c8bb0f5d495e3ad84c90ba20f8c92ac5f724a720bc41a52518da61b4428a524f83d208728e4c1e9239149362d483c3077e008436c8514a49714bc32f8588a49314bc3588588a48f066406952458daa12ec3865243829611e2920c5d30bed48fe2e9820304c548f636c841f092548ee26481d3246e138491cc81510e321cc438523783a60d6291ac6cf029a0c4a919c34b0dbe48c62ec8748a45f134425f84e8a45b134c1a586e10e9148ae2be86b4a453197c385418d8c6a03f414e418b8316068c0c65227855e038c08352258a3e07d2911c54900a20dba910c223243f46bc90ec0790f8e1e1645a878483e707cc89f852d2419486e1e68fc68efb1f343be882106c5486640d83628d7f1b5c3a446bb8d7e1cbc35d52178ec61c1a90ac849118a1e8a0f9c1f31e82145c7e3802b073e0d8c0f98f411f8e00ac28b88210efa1f3490591410a6a41ec907c229235d480e3b8881a83e7482c8a0853520f6480c90791430a2e448c0f9921283e3077c0f8521183be00d40fb41f38f9a1df4410921120f600f40f9851709fa13dc1b1838d072244b41c383e51f8e0f3489a521383be0acc0fb52038a6a00f483d41f383e600dc7e341f3a40607cc83d92118a6a48320f9c0572182078428b822503e5480e02c912d0f9a1df4410851707220d8a3efd2030fbd483e299920da282482e1eb8fc6a413012c1b652078d2604bc17c520581b601f2901c8b3103548062f58408a3ff00dc0f1852b03e547f631986e1053d47ee0728106a3f314a415b81f6a3ef1a4c0978450a3eb186407284168f3b041c3e5888b0f3947ce35386ad0e9147c608f867902861a8c8f7c7a910e622ba8f6c347023a19ec17086a30fee231445240818daa124a03fc081001a01fa8f2c35d23c947ae2a882e900be087a8f4c0ef022d47962d6809907851f6636f8322800b001400187d881df03bc07681bc8fa315dc8f287d08e23135c2f383ee8e1f1c3c3968710a3cf018401351c383da0b148e147d98c360a123c0c7810fb120ae433882a905f23144464825916620ba3b8c77110494796459888290672254419484391661f7a3bcc779108522162a0836c8eeb1dd444248278eea209a8f1c3a50b151f4e45a87d2a3c3184c2c551df8eaa1a7a8eec8b30fa11fc63f888a30fc1476e2a18576a3b30734264807109c2475e06b91d590de474e44a8792a3a304a40968026a39f04ac0938026a39b1b540aa8492a39702ac06a51c980c6087a1abc34306ad471e1e885f4a38b0af4078829ca38703c4315829ca38306940d68188a37f0f541e69136a37b05440aa83c4a3771ccc398835b06ba0fba8dcc3cd07ae44e28dbc35d079a0f5c8ad51b58e6a1ccc0bf8181037946ce0d381af031146c68a482b320f93f667ec8fdd07aa45a27ecc3d707a63f627abc391073e0e6c7ab51af83be07ca8d6c1e90a060a541104fb99f723e5c1568fdea3571cd43968245064d41b68d591ad05520acc83651ada1060a9487c51aba0ee43cc156912aa353016c02f81bca34f469c7fe83d52331469e1eb83d31ff1) (q (ReplayFast.packedGroup 6 0xb829c1c5c30a294e06340812508894d162e89344a6ff02b41f183990bed4df61ab935101a54dee9ab9379a67217d29adc5b70e9e12b40a586c707621bdc9ad8478a6ef1bdc3dbc7b711814dd60a686cf06294dce03a8bc8a6e312ac9a3536f829a11e29b6c057249d4dae98884e0a48f491c0bd53698aa2493a9b3c11f02854d960aa8494a6c717441f053618ab60e229afc14b094a4d763638478a6b7202c45f535982be1b8424a47178e7e114a2fcc7ab10c517ce2fc87170be54d5e0e293558eba0d5a9a9c71f0be94d463ca8814a69f135420c91cca69b1d7c1ab534b808207fa92cd25902f54d2643887eaa68f1d7c9835345815a0f829a1d1d301a94d0644985f6a67f05ec92c84e0a67b1d7c466533b8daa1252984c3f12612034a99cc81711314cde3b7881aa66b0764274533380824bba998c1d911914cbe99184e2a65b075c27447a98f5220521d1c36707454cae05080d6a653100c1fc8bed17a215b4993c5d10bed4c96270932390e2225a990c8350f194c7e06d807ea63b15b4920531b84ea2dba98cc5d704c54c5e06a92990bed1ece0bd80d723a61eca98ac779103d4c4e3638476a6231bdc987c89d10d54c36980930ba3aa0352984c0ad17a14c1e1ab9305902a4c0e43884e08fcb1f943e052f780864bbe29881fea5ab05545f152d180a601540de52b58ef61efa953c52d0b11475e8eb9300a53b034c2fa92998f2e2262934c01700f5496e29392e689eb222c27a524d8a5a4b2a921c37308a548ee36388b4a46302b406a522b912617d2914c0fd0c6a0a7a090c34b0241092e0f6824aa44f149c90c522586ba4ad2910c53324d1484e0f492f6a3f307a495351f1838e496a8e5c02f2441407e23091f0919b0d0c91d48cb86964bba464c4d125a9231e26992d0849b0d3c12648c58062407a461c6d3246122ee1a4929891730d3c94e47d583d21f521aac34306a922d62659242916700e48fc48ab8a52484a451c1df244922561ae924c90e700ec91348678d0a48aa430c76124510d661a1835884c30d24130423783c608da11dc1e3047508f60f1823c8473078c11c4819839e472a270c4c909c10b861a382e0841b0784106420b83c2082a107c1e1041d098e1a4826285bb0d1c16e425f8692097a0fac1df03e908d60f1823483ef077c0fb428783ca0a1a141c1e505050d4e1a1835286a30d0c1a84475899611d223cc4cb08f10f8626783e088e7132c23947b990321ee240bc819102d201e40c88068fdb20643f647ab90321eaa3cbc8190f2d068643981a08f6b21cc3da483b90e620ea405c87310c11e5643987948f5321cc3d4400b9016002a3e7c80b0f9d1dee433877a908b219c4224893912a224a41cc89510711fa644a87e88fbb22543ee484b9156212a416c8ab105903ae45d80ea913b22ec45c485b9176216a418c8bb1061200e45d88028feb22ec3fa4879918a21e23bfc8c50efd21664628858909323144244835918a20d2400c8c510011fde46287f69117222c44e48579116215a404c88b10111e2e451878a90ab22d442a47c391661f0a3b7c8b30edd20fe459883e8e5723343954881918e1caa43fc8cb0e5521f6464872a90f3230c39544f590fa13d243bc87909e91f0e43b84f48f83220427a47bf90fe13d20d0c7c103411ef63df81a08f731f0c0d047998f7a06823bfc7b9034103ae3cc80ea80171dfc005477b8ef6002a3bbc77700151dce3b9800a8edf1dbc0054317868a0c5a189c34506250c561a2831488ef132c23b443f899a10fa221c4cd088511062668440888b133422243df899e0f7a1f1c4cf07c5137e26484de89b7132426d44dd89921372970c4d325c14b5e0e992d6a5930d2c964408189a60202950c1e925414abe0f592aea5370d2c94d52638ab6498a980c1d124ed48de3af9236a507166c941526186ba4982933c63524cd4b762929210a45f075c91751fd83da47f291ac345246948f6269923c8fb30d2c3ec51cd89764732138c34f04e107fe0f381fe87df135c1f7448f89a6123a1e3c35d078d0f061ae83c0877f0d741df51c583da471217bc34d05ed0bee1a682fa85fb0d3417e432986960ca2191c34b06450c861a58320843f07a410f421b83d2086a110c1e904410a660f68298853b07b414e442586be109210cc1e904310e261ad838888ab135422a445389aa114a228c4d508a10bd61a682f485f30d3417c42a183da0a8214dc1ed05350a7e0f6829e84a307ac128438b86b60e2a1c3c35b070d0e0e1ad8382870b0d6c1c243c386ba0f0a1e2c35d0789113626a844c889f135422744e989a213a224bc4d3092d124e26984928923134c248449589a612528dec35d23794ab61ad92dc8a27144c956526b8a6e49aa8fbc4d523ed06360f6818ca40f0d3490351eb83d247aa97fc03f254a045a97ec52f0ce14bee09f92f990da1e9645587a4a5ef1f8410f8551075908762ad821c8f771eec0d04bdb88b62f6a97ac03b06c54bce01d80e525834b0408352f18a5e162428186708fb722ac3ed484f90e6213a3fdc8ab0ff54bbe11f8320a5db054c0c152eb8432086c00684f703fd4ba601d92e78c960d8c972c821113d4b8e3cf889ea5c3057404052df80ae018c1d652dd80c6156c1c552db83da1b5c36882a0a5b3030c05f8026803b141400e924ea5af13243af84dea5ab12f427451ab82b6) (ReplayFast.packedGroup 6 0x304c216897b02da119c1eb905292f751f454e833d12f630522ccd47d153a520c60984270c7202849d58c110b3225ee25b947f1819166654e81c709321d5c270886f112621ac44e883109b225ec60a84c50b6e1bc41ed86c10e3e166436183af0bde125c2b485650ac2051c3e191f110364bd29d5d47d153a02849d554838cbe199c60a833d17494eaea3e8a9d038e51fc60684b7182a4eac43791d3038e520606980ab290151fe26c8a9d093211b40a584c50cda197c5d28c13020a1d5c8f8547d893218e425f84c30972303c60a8c0d0ea21b1ca3e81bf03aa28b4a34886910d621bc42c889d23a61bc42db8c11181a0f5ca3f548184ea2dcaa3ec4c3182a12e460686c7097e303c3a8842d093218e40e6947d145a51a4434886b10de216444e91d30de216dc608947f07a2060c0a38478a8ff0734a3f8c0929020fcc6055481815a033c0388b0ea8ff073403980cf0796066423c547d8d8e1d440c1814728d221a44358859113a11e437883b10b6e302c1fd8c10a8330744056941909c5479e0de80f723cd51ee0e6813f0f4a21b4271547982be1b8424954778ec2197c35c530f8ea24c3aa3ac7690d7151ce05c80bb004d51c625f946f8ed24cb2a36c1490d920c4aa35c69105f951a63a8849d09c1519e0e884e2a8cb047c33c8442a6ef12b49bb54638a560d8a9bbc33526ed5186436886f1152224ca2fc6a30e4617ba659c46708b632caa2ec5d10be9516e33d869ca8b33d1c09b9036a4b3071c0a5849f24b2137aa2bc11d0cf60b82a2ad14b0d36453a945c56916b1439e873928b195531fe2328c7ea8a715a45b153278ad64c9aa28c12f08a94e760e6939ca89f1b1c9b5544d839a050a63fc45b08ce31faa25c6790d3d512608e943ca31f053c0c140fb9fda0f341eb918e81ef03ec07b81bca88f462c1e68ffc95b3129c254849b15b1511620c844ca8870fbc20254418226060aa1fc3ab0b1d50f63ab81cd08ce4e72a1dc1cb28730ce41aa54378696054c0de53d982a60c9a5b7c07316dd46b68d693d8a5cb4b9432254358546505483654339006203a9a6c1d3269950c6367936ea7ab054c94d522b895a16dc3a781c7275648ac9b54bbf83861d3c0508bbe8b2321e49ea458f8b1e13dc2c8524783861e543da9246a85f4754069542d82a62fa2a15c23f064d20ce419885ea853049434081a10ffe0b7a5f8cbf101a504ce0e884c901aa1e348e9877f10de04cc271542788321142a12c5330ce10836024820ca84701cc0a15421820a07040bc541f838e4eaaa0ec6c70ded20164028178a837129c2568adca8330f84a0bc83910dd50560788298a82704bc229530f89be4c3c37a536b8ea24daaa08c35f06ba1242a07c019022d50363dc883ca8174c8406a54098f6e05ea402c7b510094dde0a486c926ee05ea915c86f0e3e48aaa03c0490a864ad2a02c77510ed500e3cf87e2a80310648fb53ff8ef61f8a9fec6df048e0c9a9e3c34b278d4fee968807aa7f30c9c9fbc0b704624f0a9fac7a510220d629f9c40f08694fc67a990d5044642329f7c4bf25294fb60aa84b503114fae3b29330a7d3212c43653e7912617ca9f2c85b10d54f8e13582faa7c307249dcc07101a94ece1ab932982f62fb63da8814979302b40694bbf8b6e4ee2580c04303fd2a56424886909c5289e513827927662fb45df875d144e2a541ff8bc916024ca49efc89927bb205c1ac53b383962efa5f4c23f252d2f462e9923f0fce17d254acbed17d21d6c5138bbf27662a540ea8bd111992f6e0a78151004d2f4624c849b17a12dbe08e8142944f2dbc5ed8a27175f18549174a27944e2ebc0e78bbea7b30bbc14e53d1837a0bbc1384bafa7b22eba5f8d1d30f792ebe5ed8b6f03ae2fb45df9295175e4f445f8876509d14f6e42d8836a7b32f6c25f8b6ea7af20d49eac88d0be94f3e9cc80d4a763054c94b4bdb97b62fa45b78bbf0ebe4f3c46651cd829e042c0c34be389c64be40a24bdb97d22fb43ad8a2703a22dbc9d88bf1177e102c26b8359119a205424d887117c6138c8e6841917b54ec65f48bed0eb6129c9d853d38eca1b5c38653d18eba16dc364832f274a12642508bd0a79f129c24d8bf117c61d8c2e29244a79b1a2c3a453cb87624f262eb83e0a78f1b6c19293c58c5e1d229e1c5d704c14f062bb93bf8eea1f1a9ded1bd07dd4c6e40a930990e2138a96ac6df064d2f4696a818896df289c54a8b6f2612185430683f717a24c6c0e180a1015a034c8e988130f1a20d42eb83e107622f8c5df93b517e24dce36a84b30e194c265f68b6f144e2a540508bbf0eba070c58093092657474c4098358a613070c995930926e54eee25e870c91931d9446453b98156174c94e53b782920cb40bd53b586760d525b7ca27152a02840e18be909524ecc5f68bbf0ebe1384437827516dd4ece254875b276323345df4b6f96de474c9d7c0ab01a54eb639f8270a75712ac3a884e0a75321bc44991d310d2497405585d3248222ec11380d4a6e30cec9b8431582921b2418a53a78ea64e961ab86f72747227440753a180e603529a3c1d3268d4e7e99785f4a73b138c97c8142a7371d6c9889300a6f71d749bd53998f4a1e429cbc19926f94e563e78822a727475427153918d9e4e3e1d88478a71b090c2d7538ba39e0bea9c4c0b707c54dc60e29370a70f1b8424b53858402))) (q (ReplayFast.packedGroup 6 0x37d46d594991bea0a8c73e8da7295e35bc1538db0a9671dbc3c480a2a95f37045f98db5290a336c02580311b8e0e442a094b3103610ac3b88dbd08760dba6fac2a3295e37e41528e191be952ce5f98363073a45d26fac03d17e6398c729839106c637d4a428cee9c3352141a68e190602391270cc22919dd37e673e8bf31c3238946fc8229290a33926fcc03d1bf152be1518e7d0c720ab47099499869a52622b9d3bf0ae5525e01e8391045237d41b15405807a50129e0c34b069a0d3c9e08218a91700f41c894058efa07d29e0c0190542140c10d4e7d86960d341a7829b0532140c00c82209c330d2c1a68e19295a39f2984cbf307220e7c9004df9872237e2900d48519e547b601e8df98efa46ba6fac02f272937ce1a5834f1bdf16b404c82509bd350142bb4de58b2e1f0a6f0c2a30601377698487fe8353146c15781a89bb31de44144dd58a3e4f044514dd18ebe126c4664dcf88c2119c52c4a5f94b6116c52f4d238e6a0d343a18d229b47133c05b81a09ae7209c3b94d2386120c0433386b499bf0f7406592008353186c0d44ccb826e38825f9c34d069e2a662ad80630441202671f8e450d363932374c34d069e20ba29ec5850d6902be0578def07aa348a057d4af1b46522c151852b007a07dc3e68821015e3774a578da3007a14ac6f4838f06c502be057853d1be6153c1d286e88fdb184c20246e9a95e368ca4582a3036e1d0c6f484510dd20e2402c8cde8dd300bc295839d06211b9e1f291e48a7b52bc6d1948b054637a419fc51f007a0e6c188c77d03ed02be05784291ae502ce2a08368815f2fcc18887cb1116522c15194af1b4600e43e6879f020e525c05780b31bf102be057948b054647b4326833b1bb102cea578da300722fcca4582a3016637bc18887cd0f3e041c3e287ef015e375415f8dd91ba20cb41438623084e3792188d4af1b4600e4a4582a30a5607da12fc6b1061102cea578da30072522c151852b01661f340fb40b3a95e368c5f9803929160a8c3cf80b2815f02bc6ec40b38166041a0d4c69b0c9502be37380ff069606a40d887ed1ba2348c0c1816d153a0c3c6e782550fda374437380ff035206c40c1834b1a4605b454e830f06220d3454c8281295e368c0578df30a3e522c151803903ee1f2c404833f069e29f43e281df19960d046fa8de10dd21f0c29e853f04bd52c60b681068fdb1fb46fc948b057e37523f6d4af1b4602bc6f9851f29160a8c373803903ee1f343cf80ff0c720b54a5c8de523f605b469146e7815e522c6b98dd5059637cc3738df923da52bc6d1851f0546348c01a88a08dcf522c1658df90d3637a2057d4af1b4614ac05740b382e23762057d4af1b461fb401c948b054607dc3e686e71bf252c43cf948b054652bc6d1803917e6041c0e081df19960d2c1a0834d069e199c3368c6d182a2ff45c19457029204743ff81a1016602bc3bd54b18dce37e4a578da329160a8c3f6803903ee1f343cf8bf30696041c6ec833502e216646f751ed8c3652c46e84bf381ca038c6f294b91ba11b9ea578da329160a8c3f6803903ee1f2c44594b30dce374430d948b05460d34325869706111b9ea578da329160a8c3f6803903ee1f2c44587cd0f3e1f1441f855f06960d34a5894b91bb237948fd80e50c9a192c20a86e7066a11848f68bf2a9730d2c1a694b781fa18d415054b58b421722a59d4af291618e43f680ff05ad52c61a5834d0c2e186415080fd1bc91fb66b9948b0fda374415e8dd49bc3165c6f08dce8fdb524469187ed29620f5c6fa54b1869e0d2c5b9855f0b62181c60885d3296228b445d87e70be552c61a7834b16e60d345f98cdf06822c3c2f9888d24ba48fc05b8c0b07ea01dc60447ed9bb20c3c6e783d704aa37d212fc25f0fda1caaa57d4af1ae6348ca45873d06961cd40d481b104ae094c6fa8dd90306373c0b68dd505920aec6fc87091ba21bac1878aa6a95f522c1638dd4a95b18ac14d4bb1865a2ec26f0c34b069e164c2ca8251013237823e4c30f0b2e4a3a3c5c78b0f9152ae1ce8362950b2a1c542832f152d52a61cc854100960dbaa53c03d28c552962a78388a947188c0748414a943222c325549f91161f2aa4ec34b069a0a6c14c84fb293700440ff5499a91a0c0aa4bd4970a46095c6fa54978a56368aa4ac61b0c95524e294861b1143192c45087cf03ed52461a780db0c2609eaa47c34d0601523639a87430d69522e1a683011ba9522602094878a6e07faa42c34d069e520e02b8218a903174c2fa546588c25192a3fc3450d9221e2a3ed47d17660cbc5d3547d86660ce460453c98fee20329bec75d039e4df29cad395235d4f162118454862f1b3c0a68316a6a718cc9e246f78d921bda981c0a1038605ea606c6570cd24a422ccc639093251f454e94831826166460784bd09623054606874d0d8e4c0c5168403182216dc37888bf101622d41d883f918154c0e25e8c15096230343638499260630449e488b526a6217a9e4c3b107ee302a9a9d1d30142070ca405303897a30542588c0d0d8e1d3424c85b70de222fc45e880b112622d41d88c0b07e230242b485f292f74c0c43f4599a8fa2a74a418c130eae071c24c86390b3228b44bd8ba50cda3054270886b10de22744498279182216dc9a986f08b47168c2e453ab816e4f224bdd47d153a0cf460a87052906) (q (ReplayFast.packedGroup 6 0x147439987411ada1ad434d949d054652bc973803d1a4234a469f54af89aa134c30b86191aa2528607984249a53335428e8d291a7152765138d3f0566348429ac5351601526668d8d610076335428e836310461f3c69f82571a420ac45fe549785c60c02a45c46117ad514607892889a530a8c16382c90576346c6b68d330076186c07183631036208c40f87ef0f4234a29eec35f24cd4f0629a934aa7670b6414253a59a8a4ab4693539789a6135c9b0c5a1077d335626a84d7071a0e7c1c88cd51a8a4c2602c8384a5d70f2494ec3d51a9549d63b284c12659482625680a103861d3c19d93972765481633c811f0eb20d6440887a5109622a40a1844507321a8a900c6e102be0c9a44fc4eb06c50016293889b113e1fbc410800506c547ee3a986c7274947be19582af24693b3e31086c9050d3b2623384a70d3e3c0426f4ec180c64d82759c7670d791afe3b186be9b9f49d41434a5f9b9e297a422c84508c21052754c5511bf93a86132924e9d17153c1c347f3908a1fca73ac2e3053139a620a8e63800e0dba729c6d5091d3936281821e8f3b0ac40b6879d03ed38de2d083c29c6719142db85709c5316b41e24e25a77e46ba073c0e7010a1dba70cc541073248226fec2e3043d08362a1820c9bf315041cc85769b3f0fe41c347d38fa61dca6bbc2e30539356639b872f1a9b19ac3844d3b8d265142697c4f909ee0f941c38d17802e0f0a3e0c24502b60c823cfc0e9054a0a1c3e081f684131f4c3e340839a3a023401e852b041234bc68b8d3b0556038c0fb87c50f9a1f3c3f7879f020e05c40418d59050e109c3118d4c9ac711942348adc84130824295803d1a5e345c69d8d6901c607dc30d87c50f9a1f2c3f7879f1a53222c1438873066a1932672c52b17fb00f40fb4209841235dc15b8e288f831fbc3e244178796358a140c1c52765082615682ab1b3d081e0748623082d020e1878ce51a52038c1a6834f02e20cd41968d590796358c3828bfd17060a0405781e106960d3c10482070f821dbc2c9808304a137d600482869b4f205c4584c29985230bc24f8aa699931d6434f93dd1161022e3ac8358809b0784045804d00151e063c08822811b02346648d1c99971dbc3cd4cc9a93a0aec69a408d8a560232457c50309f616322fcc363262a10521a0c0df199502366d385f91a2e02bc01e94b903c233246a68d35068235a415b808d11650d061a5834d0c560afc14d408d8c32039405781e106821f143e687cb107e1e7c4458415082e47ec325864d08c219e408f86c7094a052c0e0874d0d46407c4578049101606843b7808d08f1371e13c858a9b4f0d341a58da69b7b16dc94e45f986960d342fc8da7a82a0af469a45f99a2e00f40578543044a52e40f08da711461f143e687cb0f3e20844458dbd118a0d8c1cd8e9b107e039430c91fb0f86105420b864d0382047c1da86c7094622d42fc81429b7b00f4057822511461f34410834b069a35a431588c506c60a84668838d002200649024da786960d3415182b7053618ac6b44d95869e09ea6bdc031006e3342672cd291be6351a181c5410ae902be05786e90605335e2848250999703941a5834d29720a843158ea88fcb369ca5c8dbc8f0b00c41b1878500f10c0e05783031bea3654a428bf303d20d341a7821904364bac9e08047002e13dc280853b0fca33a46728df924da371c66b8d13007637f23f2c34f069a086c2808219002e14ec02381e925d637d46ca948517e637e40188ccb0fca38646bd81371c7d38661a687350e86371c35a83089bfb1f94151834d0c3637f4184869725cd37f631c82d28fcb07941a5834f04a20b1c9358e331bfa3934716861b061e1f9471b83c307ba384e4428e0b8ee248623f2c59b0fca4a0a665c34f069a086c27b93c11c2649b46658d769bf30e441cf8cf29beb37d412b8ec89beb36541298e0b03c62fcc73a94851a120e4c025834d069e165c10c821b2782005c280853b1c4a0f2c74583c3078a0f741b6882710ee188c1e98ea108f63b026cac51d0a4e3b3c6ca8dc783d20d341a782c925d5365628e8e4486070c0c28e852b1b8d0c0e0578df506063654a428df89c0f1fec3cc4df997e639d46848393009600f41a6834f0432086c9e080170a0214ec712834b069e094470581f71cc61f1418788430ee24a0c1b68e8b07ba0f0a6dac5010b91213641c884c9b2b02bc98480af060637d4188c03d062135be1a5834d1a8303c41504ce3823e512c5e1d1ef027d0c0e1818df517860d341848daa97872fcc6da8dc707221a5ca428cdb278200c46d3866706c6372c40f861b29410c0e1818df517865214a578cdb1ade04dc6e04bc39b8e372ca468a270d363702181cdf517860c0c671834d060a3912671c7350e86526435b43038e6a1d0c67186b5069a0c0a671c03d290a36546744bc3978600e46fa8bf319c639d46a08d95845207d43e68821118935065f9920099c7338ca42948f19d1338ea4b81371d652f0e6fa8bf319c6019c6a08393292e36540db874308a60eb47598bc3087610ac7504d4180ce18e46fc8df517e639d41cf8d411c0e2fcc729834b061e0eb45d34d419be635041e68e6899c72fcc70c8ce324013866a428d0899c718e46fc8bf306960d341a783912916386410c821b290a005c2808251075a338c1878ba69cfb14243384df58546) (ReplayFast.packedGroup 6 0xf42778da48bdb17b46f34cd581b6102a2f6cce1087614742af8d271bc60e5419f83cb1bee335440d8363007617b2693d3971bee0f5c6934e639bf61a6c6f64d1184ca0c9a415c82b0f9933866888ce10abe398c73684ef026e53aa736c4d509ae53e2731cd1119c2361e01788c51b0e208a6efc02f241d361e3e7920e9a2330a472a8c291b0e36dc6888e629b0f30a46ef8d2981b64aaa688cd290a06157c28f8d111b0e39ae01c879c9b0f135426980df01ca10947364c29874e30a2694d4d91cc60f341eb8e6b272e39ea275c2c929110cfe2af853b0a8615042758ce129b24e942a1854109d6338419f82a30a76377c6c38d292696522427d94e9055e375c9388eba9b0f0aac75d91dd1bad13ae2af8d8709d608a4694813709dd4ba695683ac89d7361c09b84eaa4e3377c8ebc2e3053a00646fe44eb8abe13bc694802f118a13ac9ca4ebb89aa135c75d433f8a82150c19f94ea83eb08a40fa4d758032087a19fc5410a86157c19f94e91aea475c2778d28a3bb015c6fe51d78d3613ac27891d69aeb1a6c27584f107364ba219fc5410a8613ac278853b09aa134c19f8e6d06be499c21586291aea109401d839b01be00641b19271103604dc6ef8cf71c361fbc9d992a0867f477427584f10736522c2168d7501ca00ec1b1881b104620fc3d08415020e11840b194a105920cfc69454a189a2134c513865f0989522e20785410a86157c21880ff274b164c73151dd8a8615046eb51d7807a53da75dce1b255a374a736c4d509ae379c9568e6c9d4f14dc161934a99c3135426b8cf7255a33826ebc4d509ae38d49568dd69cc7135426b93a48f0747743c14e3384aa09c2694c4d509ae53ea66ad4dd0ee2398a614c4d509ae4c22466c467291517b62c98d288b2b362c9ee8d7889df30a424c85931ac21ccc26884d50e82346c2148d511a52359c28c85951a8a33546b694af0d6a355c34d843b09de32ac2f688cd18ad3356a648d388b2b34a46b38d6109ae13549568d270a8614642168d571ada335434d94af0b2a220c44d8e328b2b150c0f085190f8637942ca8d2d29a6352a4e7c1d123ad13be2a084291aa213546ab8cd5087615c44e788830ee220fc27787c29bcb078c28c8de498531cec39982570e1a095c2c98c291aba359c3778d3e985333ec2c980430e7613440d581b309a6094c6ae83271a5a062469f8c29061e34cc707c0f105820a7c27d81fe9b9304fc3d48356997732ec5714cfb8b26346a65ec49b1979164e67d939707ae164a6c3c5430a8253aa2c9cd610a3a358467d8d9d1a22372475d8ea729a6383ca668d8709a6135c1df8593006e48640f19504a5cf18643254ebb80865334a50842b1d76185c27d851d006e3b5434d92e724230a8c0ff4d1199f63584a7e950307ae36746c38d1129ae3a9a6c3c4d509ae150c2a08d869a23344428f81df09a6135ca828593077d344604380350a3e134c26b87890f8a46bc908920f044a0a8c6888df7007e4b1c06580a302c60f04a83c01f022d541642187c3251e188c30c830d1c4e3b3476a54cd871a533473d83951d75472e02491ca997732ec24f8cc0aa0733eca7e94d307ae383aa7fc057293953f69cb8cfaa9c303c408b4e95a9c2207267dccfb07ae3a52a6fc5430092089c105520f8a3e483a6c3ce7b255a37da67dd4df1b0e33ec1e682571b7533ee2168cfb1ceb0f3474c4cfb806a358428f8e7519f6208c3e7921129cb0acca724e759ac21cec0d980f1085a095c12a832729fa147c01a8e750f9a208467dccfb1ac139d601a851f235e4844a7f82250546394473a8dfa99f7134426b83cd06c633ec1c6950181b6101aa7fc0350a3e46bc908822505460acc14c8e3105c6376aa7ec3cd1b7553ee2a1854129f336949568db6a9ef0e6c9734cfb918a33ea96bc1d30ebe0d6491c92d6a9eb036c1d64d87879a361a6c1c183098935d626a84d70a8615046ba92ad1b0553ce3b988271c315036728869b1c8139a6a0683e089df13cc2778e68a9e314741cf82290aed53be05681d127260352a76c04b0722147426884d7080e032c3c254eb89aa135c6f692ad1ce153a626a84d71bf64ab473f54a189aa134ca5054e781e20a7a322c51d09aa134c1af926701e6109430b84fb0c8a192c37682a3160236cca72c2ad1c2d538e99185f4a423147c90854e18eea15c2a6fc3d5079a3a22766c62b01e20b1414f4e95879a3a52747d315040d35866b083cd1ac23a3c9cb8ecca9bb1dc441f8415082613c41d883689d9f1c142624c9980a215241b6485d88ce32623bbc7790eed201e0e6875709be0c5678086a2809b186c3d08527055e21cc071864d0c9607040a58ecf050e0a142528477066a047442e88630ff6201c3dc9457009a0c5297dc11f039a116c3a892fb09bd536e1d39308a9b3016493854d789aa134c26b83c1077e007ca6ac5090849534e26984d7013216b41e354d18c560a7aa67c4d509a64f72a66c4d509a6135c1c183850a02005c1e354cb8cbe0c2aa64c53724d9531e17e8306a98b19b438552e3a5c619329e1c0b72785530e0e394c1a97a138242ac85510394ad6072861925693b361eb8ecca97f1d742e881cf26834d041ac54bda64617daa4cc75d06a54d069a08812a5d74e8c37a4d29a93234a49cb92eb085a3572a5dc057007e527606d807a9a5352646ab8d6119aa)))) (q (q (ReplayFast.packedGroup 6 0x1edc0bc4ec98e9a129c23381cd261e1c7476453058ebe072c2539305287555ce25d9364aae31d5c271556f803e0064064556d8512481aab5c12f05f904960928442aad31cc439f86b499c7338c50352cda59a1382ab3c75716bd559622d8b4ca9d715a4a75556385120b52ab0c1a309254e3e0a5938eaa4f549c6448469197d557e261870aaabb12f421b554d839a5532aadc289253606b417e53b3823a4eca983c4a9260d37763ab8ddcaab319e422248a7913a229a6eec1cd1bb9555e3ad84e2aaab1d6c26d555389ea19328bac4b309293776a2b84671bb93d5e8ba8f56aaa30c640de554f88ca119c620554d8eb653a4271554b8cde14e2aa4d1b91f9a0f2c7e14549879a45c21b8c54906e1551e0178ddf0732012c90e5545825e0bea801d00307223f92aa1c46528cd55067bb839322fd54fe8c8953d879a400aa9dc85b101d50260a59409283935366a68f6d071e3d6a6a6c393073a45da0a2c7390e6235320a0c14503220502a9cc42908a154de65f845b195d54d602f821ea14348a417e4fa59f4a0f34850553395f20414536553196be11845a5552f82be0ca2a96c063249d546e02f951aaa570d5c6d386a29eaf3d5c7b555299eba0e447bc552788ca119c6475523839a119c33d811d0eae548aa82cb592a0a2ca2a92d35b1441548e271886d0f4a1fec45493b3027e0abc34f4d2788ce349aa90c74d0c821a7aa8fc05700aa0bf2a8ec757039a119c271551b85d2087aa8cc3cb1e1d5446a88839d071e3c32a8bc3d107c154562309366aa27074ca8255119e220e4c84954eb8eaa53aaa85c1cb2a15543e40b8356aa1b0d9c222550b88ce5412a84c0f1053954163af931b2699540e3c38078a9ff12fc20554fd81ee109218ac31509c553ee1d480591d1553e61d5807ea9ef3c0427154ed82a60c92a75c67b0bde1a8c4548890a9d321bc44985eea9bb0f348c854d987963f4aa69c3d707963e6a7eec3cd1fb9464e6658106a00b464c1e690048f0700c41cf804929be1e0c03c54cd83aa060aa64c61b24b5521602c83868bf3038c2fc479f8c461e7a671c46119c550a6266942897c707345f1544d8d165132933c46524cd481622e9204a89f1274a2751ad80be46b25b7c1c916dd47e6a4291f89d77152c75d4d0783a2341a263c459098d52c601a91ae83eb14740fa46bf86961afa6d1c3491b454f2e05b93caa72305349c853af839e4eba91fc349247d0836113820ca78b1a2c9e2546d866a51b29f6c1c5276922ce0eb93ec849b1b7c12641df83be22caa57c0ff09dd08e604385970471528629394aaa91711ec1e2544d8a22143c8e8802706f6114aa09c69328254ede2a5854d0e913a862a88ea0a6ff12e49bf53b38cf60b7a9d2c23f24014e56270941707c54dfe20c927182aa124a933c0772899496628284fd0b0d483e0308384a3bb06b40d28184a2b316941e34ebb8b3a14b428a4eb180ba06f21efc0ad07bd39ee73d9029054a404273dc2b1054e41ca736c2ff0435398e05782251c8937de9a9829e9be3135c05e81bc9bdb072c09f461d88b218726abc3d3079645626a5c32b065a2a4215cc27f057134e62e880ad102a204c3ca883b11264dfc06a4d2d8bbe1452683c0ab285e4c0267fc0ad0ba20f8a673c09709060f1266ac7310e721c1a663c7610d692a5624d930092f7199c35d479d838e05e230fc1c5276d18763ab944a8bf3186c14244c78eae073454a9464882b0adc1578da883eb0e4497a404f8abe013c2c98d5703ea157c0278cfb085613bc2c9851d19c20e446998d511a42188c074843b007a17e21b7c43b294507d62af804f19f6164c2f691c305c634e209ac6290849013e2f681f509aa134c0278629084a0044a7f404f83ea147401d804f1d3e039472084eb1b86355c3ce8e5e809f07d467083910a3a00ec1b1881d0eea0cfc02784610ae217ac26884d719a9013e20a85ed03ea015c67083910a3a00ec1b1881f10ae206c3b8833f09a2135426984d706d20dbc003804f194631ec235813519521004955807b0762003c1e08d4b1b761e7472c413589a213542b58b48809f0e4428e803b06c620743ba813510361dc419f836906de013c00384670ae217443ad84e110d220d41f0883f0762104c1e68d50882b03fc24c843083eb33841c8851d00760d8c41187cf0f4203fc20a849908621354269835f24ce18a42128011098e340c7118e411ba6370c15581f4898f134c31484d5084a037c008835f24ce04dc6768ce71ba63374155810702e233c220ac415084e3ac409b8d06882b33841b2855f075a0e4428e803b06c620743ba88230f42206c41f877109a21354263813719fe10ec072841518f5131e6708d031d3e3904a7685ed0452370c6e982c9002234b43158d76882b073419f84c708ce04dc22d857119fe331c1b484150ba21d6c30e861f12f5379631586709a5b039401d8d2d1a4236cc32294b09a5b1fbc19f825704a634b470b8e651c0a188c6f24d2d81ca00ec6f68623054e0a1c083830f02da34b26f6cd3307ae389a6f3c62b053e378e1298326914b21244524dd38a6e0b240ff4d278eae4962322c6451b520ac470b464585560a9c6d945ed9bda33841ca84d509a6157c6938de30a3a17b41af92671ba6379c1b1881f1116191467d81a91bf6109c1e48df08c8b10a42158df11bf6398c3224de78076) (q (ReplayFast.packedGroup 6 0x5abe2989594a1bf42047a38223218d419e7b58f1f044a3c42791cf2321be42cc1118f769e47419c78b82251e45419e1149066ad5b0fac20256ab84ae3c6ab54c55307d617a2af7cb35166e5a0c9cf55ebabde57aab53d6a126a95a7e03b8142aa0b5a7ca8256a59dca0e4477756a3873e0e4c8c0520583964812b50d3392cc942161e69084a5c34b8471b569fad3e597453a569facba4dec5934f219e423c4c1128f709f5f3e8c1118faea193088c8644edb9db60894777569d9f46089c7c850afa15e089c832477d99ca14ac01e877ca16b149c85a569ba13e089c8305067a0ce089c85954c980625322b17c3ad07ea58bab4cc2d705c60b5278dd0c51e123c6c7a250c5a18a4174113907ea18b08a411190c4ad2f148c28e90b2ad2b15549274f1b844a3c6ab49c03124b505162e381448f07089c3c156918c32193278ed6911ea23c2c1128f1cad235a44845822720bd5a46111822921a55a3e2a5968d8a5a162ab45cb19065a29dab44cf4120f6088c8605671865a59c2b43cb2714ea0cb458b54c18eb65302b42cc3f267a3222b41cb3908ce2cd2b40c46508d22d6ab3fc661198d59f6398873f2ca159ee01d925a8c8f186432356798cd614e2b3bc5a70bd157660e595d8aceb1d6ca5e5673a82e4eaab38c14905014e7e3ad81cd273d59be0e59668abb30734aec4da78eb2369c1ac566daaae15a4a5e566b8ad217da3cec14b093e1e72440c9711382243c4c689d70cf6128c44056698eba0d62b33c46118a559963ae85f4aabf1ce4398955eacc75554991d3230be54c6e98d9236acc30e4c7f1565f82260b5ab2ec75b273d596e2338469187959663ae85f0acaf04dc81756558e621cfcb29c6610d6d594633086b8ac9f119c55f564d86b60eb2b25d64b065e0cec550564b985e0cb456f564981fa10d2b23c23f27b1591611f82912591590e363814b094a11da61ac32b186910860ac8420954b590c197833b1549590e572832d186959062998de4a9ef129c270461d8eae1164a7b861cac7f58d4522563d8b4a0f9c1df55e98e8e1d142d382512bd202440de533f896e1c1a8c6c1d1267d3fb67ff83d1231903ee7f683d501f558ee3208da728754cfe05084a9267d369e6d386a096df11a45b75639948a0cf450d561d86725872b1bc1130315562e230958aac6b27c44f98335145958ce2db86f6ac6312f4385562f8aa617a2b16c33106662ada9b2c4b526c9583e19c8333182554863ac960ea89702b40558b9082fb04140be49f1865e0cec4f854398c821d340e794391b4e512a949d2932a4158ae39c8731097a5312b14c1cb038227cab13c59d0b91589624e8aaeac4740bc87982ab20ed58860e984e2ac3f0c8c5d6561d86663042b0dc5c70a29586644e86f0a60f1d7c98343158eae19e422c8314ab8b0a24ae2832486e301441b85617ac2e0ce419d89eeac2f27f419b8a28ac2b0e040325179872645e25ccc45b17312e5e2338461172d584e079842eac2304240c1560f8e9a319ab06d12d072244fab05c331182558261988c08ac0f0a243e05605848a026ab01d14b07ae3f2ab00d4d12bf748a421a55e9812a57a265eccbd2bf557fe3ac8356abfb2ac4607833518cd30861968c20abf7506c6614cbda83632f28abcfd7079a455a16ec11d05b957e61978a9eaa6f54dc23384611951513e2db944e8843108424b55f78b6e4daaafac62b0539574eae98bbd18220cc455955f38eae1d64631552b8eb254aaaf8c0bb00c9487e025802f243d57be1cd839d1ea157b619e8c6cabd745841cf8f4cabd3169c12855e7a82631faaf2c5530705578e05d812b00c9575e27b95d6abc30a9c87c55df98d62acc19a8c10abbb44ac81782af21e5439e55b849f18c131fe63f90e697ff047c08e8bfeabb7196495d4715ab121c524afc95f134e19044d44aa786560cdc19c8aa686ab56bc1aa55d983822ac2ac5c11f2b15570631595c0ab571d643ae8c8ea51b4a342a983ac82fb0cdcad58bed02f9575e27c85e8abab0cdc19c8ae4aba7574c549832d1759574e19b832b1545574619b833915c5573e2d283c2ab9b18ac93f55cbaa1e2142ae4d5c9195e115c64755c988c6116463e55c785124a6cae2c1ad05f1570e1af842eab83561c21a55bf825e561c17e55bd873e3baaaddc6c7184d56e64278814978719e408f8bc30d45516e25c945aab6f19b438455b583da0bf2ad9c4c310c156c69e595af90762052ad6c54b0b1556ae0e2833706ad56a628185090bd1220626793910d9e220290ad21528c9569e25b923caabf19b4aaf55a585f20bdc095924eab47106c22855a1835a0202acfc40f28c956761b9844cab370a24192559983d207b417b55979e021a82440c85b110156562a58588900b51b419a814910094876017921d1bbd34b62f18d2cab2703fcac8c6390869563e14883249fbb3f748ad545b883e49c2453c8a728b5562e0e5958aab1b1ce439f841b0cb618daac5c105066e3722ac4c35f06b61132ac3c1ed06be18d428a5585851a0be2ac1d1f7060156068fb8308aaff0e2cabec06105f94056367814d08ed403e1c99096a00f04dc8034715a3a2114a352d00f07964052350c6a50e2a1a82abdc41b23ed55e63a89578a60f074c19b9306aaf3129c26d52938e3a4a4aabbd417279555d69c8930fa7b64f2a933c11d24cd1ede363814b0dea) (ReplayFast.packedGroup 6 0xa62763d61b0e113a260f180870edd3576bc18e891d8e3572bc1c3cd1ab93b1e9cb83d71d8d37e628f82291bbe4efc6fc578189161214218577f94ee041457f45f18de61c7c2f85239a8ce48e4b34418782aa075c25a8186aefb1a1c226577b8c261af2bbcc6630ca61452bbbc1d503115dd62a7838282bb12cc040415982ba0562a87d50f0de55dce36c975709295dc623485691d695dbe55f810517895db629985c8aed71b6428a83b909295da60af86e10649543ea8788c0aecf1a1c921575786ba14ccbab4625ae5a18a431281b708a105660ac8026aecb1774ad6576397da0d5ab85d70b0a295d860d78496aebf1b5424b538782be4e1a36cc6d90dba1452ba4c5272e915d76132952caeb709cca9657598b3e168424757578b421452baac2571a3d22ae01a88aa811f133c265808f0b360edaba9c4cf099613342648ca306e6326aba8c7672e355d3e3b4971a90ab0d8c42a846aae9b10a46a7574b88523a7298ad31506c55d261b193152e8f186426584cd082102ce26784cd01654fa626584cd01ca104a142c2a30ef901e63118284805700ac03c4445aaae4fa422247eb816e1faaba2c34d0d121d229c1c5bd27055cfe0e48071203d38a604c8e28ae7b11246f8457f80c65cfa2bcc57f0af214528d4c6870d6d08868d48220a01f5cf41cf900eae8701cc4ff574180e22872b9fc55b070d5cf678a83911e195cee3478452ae734d4c14d48a18a522282799cf33071e3cc2b9bc07114d95cd625684a1151d5cce318862d0e915cc634587490c621152b97c551043d5cb631386250e915cae3ae9716a633042c08892d89c8302dc98c4e3f9c8238fc0de57238ebe5c8ab94c7230d455c9e2968586ae4b1d74b91c1d326355c8634286830a295c7e1ac819b10221e94a11561b8b7e586a995c1cf26555c7633c84610d455c6e34386b4ae33126499e5717839e01c4995d32b01a9556608f84612ab15c569979240a8470724a1147a98f5259a2b88c57d2e21519e3ad9466ae270eec1f757118b064942b87c7610e0d5c3639185f6ae1700841e257098ca2331ab83c34d0612398e7318daaae0b11240308388ae071a1c22957018a4e21cc30d92e2adff0e0caf296fd8aae1d22b7dc0b70fcd5be69db8586add751f4b7556f78ba2174c5c25179a2f23dbab7ac76909d15bce2b48afeade307a413856ef839e5a9a9d6d3ad05f904d621b813508615bb60e78356add7310c1958c1a8fcf174c2fa87e704c559ae3aa966a8fd7175c9d587eb04c55ba699580d2adcf1744b5356e58ba24de2b71c56b297d5b8619c875325d650eab6fc5a9077d5b7639687370d715b6e32f858189861c3a2bdc57b0b024942b36c7552cd94286097941323ee54b485056d98cda1c3ab6bc30b240d5b5632f8cc6ada715fc2bc9250ada34f0c9d587eb90761faab67c04f1ac14de63ae937906a50ea62a783a90b155b3629685010b3e49bc2c454c38eb6530ab65c3b10ba21d3c2db84a10d8e17bc44b880b107611e4b64c19907c15b1e1978a68ad8b2c44536832d163d5b0e5558c0b066a313ab25ca6b165a0cd45874ae3865e2b8aafed64b2bf95b063ad875118d55afe65a8cc1094a2b6ab4bcc8d187a0cec55f54ab8ada17ca951c02d295546b607a91ac848b0914951564d8a565a5aa90c7572a4158a60e49628ab471a2cad155cd85865732af9c7552be551461609450a2eb1b548ba55db8da2576a9c4c5d72711528601894a0a8b71b64a2d55738daa55caaa2c6932a8954b62ad952ca78b04a49e251e786b6479a734c4cf1cd12116072884497a30d245e853d1869e4f42946d64d251959d6b3a9556ad1f17ecb4756ad8eae137ab4ac4b7077d5a167fc83cd230d5a0e23f8160ad0308b4b3fc7db102159162d283beab7f56fc8fb55b7812a0c6407c8160ab0b5914948555b96b611845a455558a9617a2a4fc3732825155606d855483e307c4a4f864eaa0b06b42494489812e12240b05085a10a3e5a8b7d16f21ae089484754e3ad025a0a2aac2792c56155286ec1c52cf942be3ad94e32aa93c8679090af0452088c86e45558e721cc4adb955b2a0a5a3cb3f84050bce155400e96aa8aab171cb5585e70e7e07a4b4a85551a5a017cac2567f8e7e556cb47967f061216c439c87310b9619b438584992d5a5a14a098c7f1ead5a16b4296bd2abe30f2b5ec1cd26495a8612b82d6aab7556c39c87312b6d48fe05b923e8aab155410d566788b63152aadc2732ab6167439f967f0a965af2b2ad0cf1e9a088c843562fa17e3cec1119076aab71674aad55efacce3192992c75b264a17d2a82c7390e6256dca82962f2d1e59542d885cb2d5a57bcb408f56aacb119cab2567dad4259a2b17c59d2a0a59f4aadc5c72b2a09ccb1755058e721cc4adb955b0e7e5a3cb3f9504aabf59949efc75d03964f7aa82d55b04aa16c42e583092d72557ca8256b985124b22a82d5d92bde5a04a8296b92d0e12a4b2e8a76aab71ce4398955b0a964924384859d04e65af61fa85e8ad77045402254e98eb653a4270555b8e721cc4adb873f2cfe09cc2ce87470e721d1439883f52d5217a494f955f0cda16c439c87310e1612642e5873f06125764aad94132d7254c4b5d8b2714ea5a1c9bd56bba67a119c59556b9aa0a5a1cb2e92d716515adeb458b28ad6b152cb59c5310b155ac658f933d1669))) (q (ReplayFast.packedGroup 6 0x25fc6a983d10ded603ec0289a1038e1d4425681630dca0d741af88e101f61384262886b270e1ebcc00897ea2f760144d081c70ea212b40b186e5124625041ad835d06be174c5df85b724ee2384a74886b07ea22744c986f712fe4e1c262839122f56016491894106ba0d7cc02833512fe4e1cc07899507ee26945df83f911c1603e4ce84ad124625041d8930f24756016c0789a507ee26541ae840311c2028407d9805076212c44ce580f924625045df88e1301e0fe44ca580f924625045df88e10b6e174c3a784ad06ba0d7c9ad899d270e25fcb1988bf117a20ec44993890bde0ffc1c88992b00f601cc078916924709cc491581f86ba03ea703ce071be54c5e3aa9316b03b474c43784e0a62f02b42e8856b262d606e175821eb0330744992581788ce116c4e297f113794e7608f845b27395a761ae835f13024e1c4d74fafad3a08a47d7581586b60d7c08e811f12e234ec4e55813b02627943ad89e8b0271d543ab89e2acdb143c27e835f086259b4217580fb01e279ac08c025002a0d7c218842f0cce045ac07c49f13bd60363aa856b2e7d602e1ae835f1ca560262e8965c8f6f275c4c683350f6d601ec0384a50956275ac03c90f093a24229edd36327b622d2c02c35b06ba3f841fe8993071e3faac01c76b265960060508d5292db0d6c1af867b0cf225b469d8998afff12dc4d457fd8c1a03ea491c27512455feea08899caff30a2416857f78a1e13f4a38966d822619c2ae1c9a708c659b2491d5c312455fc63439588ab875fcc4ca88e12552570cbf889a513521d3c1ae978d0b6e3d8ca2e83cd112e1e5406846f7866a1bdaae1d7f306ba0d7cae1899d0daa123c259840aab872384bf889a52fe626542e880ad2b8626843b283b126c620f43cb80d5038648bc47f55c383a21d6c06a91d30f2a21bc44b93010bee12642b589a70cbe570a4e7c0a1139d5fce2f397f2afeb25fc363938713395fce1ad835d018e0fbabf8c8e100e2248abf7c1a704e15fb61ad835d0bba0fbaa08c15528211c460638710afd70a24bc3556d856641caa69c5b726493e96a698fa4a0eb0cec1884bb186222a9c5d8501785fe55b2804d009056637ca804d075202e0aa48045075854e0ad483a57e9975a2ef45f7832f268d5f9e38186fd0e915f96234846717895f8e1f28e36afc30a24185560582b65812befc32f0ded3a461eb83cd1d214dae25581c726d5505e573941716415f7601e80371f355f6e57393891641505ea0b9388afb30c04a6882fcafaf14cc35a57d58b3a167c3a451ed8a5647b2adfc6932b7d5f4e5958b1b065e2d8aaa8c2ef2aa1577e165830a98671cb431b4ae38d1251da332c6650a712a8eaef8ae315460cec6194ae3865a2b8a73ec4f91cf9599eb338c62afa304a4ab557cf8122024c2d757cd8e7e1cc435e465d8ca2197428a57cb867a3052be4ca7508ce29e2ab2c41d0869556eab2955aaf8f155c343838aaf8b131423d84348843108426257c386b60de4abd8514af83010403d442386b60de4094845108461452bdfd07f0d36420abc5c12f071537d61878df5047550162959404ae2b1c14a5a55718e0a5db2ab5c68708a120260a58808aa8f071c24f84e0a9d712a4992540983e6162489f53e5aef25c6a9a8c56d0eb61194b8a528183a255c2882c6932ad5410e16482c3240d40b6bc592aca04b14c49364ebd84a609c2203c40704f2101275bc5a909020f12756c3e50afd3a6e1928dee9d07024c1f483c09cd71204b6f4e5d8c26163a710c619114138261f283869c0f0ab415982b7204937ce6f982ab056244126f9d043054a40b26e0d35101a1363608e8e07276535be23494ea9aa7052419a817a950b1294a044809838e127c93b93e508ed1e7e114954686834a043384311950a2a9cb168a9c81075efc75b82570105023629686050b91020e6e080831aa60234710803d0a5639741e683d51d063ab46f98e09061e1e7c2148e9a810737040468e210a56363404180e31cd502361a5834d011a3af418882a3056e50546c64311a97202341a5834d0622505421a4311a9723a6c0468ebd0c3200f429597bf1d6e1cd43a183411ade0af428186b9062222841c692cf10110d06a5c8435011b0234295834b0c723b346c683411cd739ac72e57bf87ae354a908c53124215ef613f90f2a79b13549e657bba6a60a82bdcc74f1b79561627d85c8828b0514ac257b7886e522c21a40d784d6493a068c0d10326035ab86c7551022204c45488932e1a1a8abdac347023a1ee231fc63f0b6a1bc2bd9c1ad06490a063a9814b094a0a02bd8c0ad26f95ebe24d83b12f59502e056940b19fd5eb627093e508f15eae11386a2ab1f1b6cac756338e9e58cabd4c0490a3a0e7c3c25323a6464c02929d25327950a0e30d830f05051d1639c87450e624edc92457a78cc21aeabd2c6890d795e8e2e994bd8eb652f4a3357a18a02142414f95a4af3f0af4185422d8ad608b2bcec14127eb072c9fa407981d201e2bcdd5d72c4d5e662d083c488ab1cdc22a579783d6079c12c51a58a46147429391a4a16b147485a478b806a07dc3c580a2af2b14b42e497938a0213e42c457918a0e13fc2c4578f8a1a13fc2e4578d8a1613f42e456f183d65bc2bc5d1f70fc15e26a09952d2a895e1e34482f88fa72f6c0c1420b8fa6082abc2c3e529f55e0e1a5834d057a) (q (ReplayFast.packedGroup 6 0xff42e989c292df271c9e589de92b7022c491493b92b625144a688fb876248ea46dc35b06be562439797f11a7625dc234846712de25c41fe83ff245e12f44ba88db11f625e49048bbf124624ea857c871101645ea83ac35b06be113c0da835d2b121cfc1f781ad0e6e125c69d8467121e25c44eb89c10382052c1a384cb1b1a02b405b88ed04e625427f5c35d06be4b4c0bc8985270e27220bcc1c5029605e27b2c6c70ea61bd278fc8c1102e4fb2775c9c913a608ee36396e0811302242cd823a9763070c40249a98d1251d24d3d43328d926961c7877c934306cc3a4499d8d120bda3f8c0e9061e0a1c3f892829333094c878499582a60c824c0c9e70942275a4bfc60d0b9125b683a8bb088e311c4a2345058a0a5a12498c42d2eed249e19683fa88e30f2c238401d924e036c00e4927a5520072282c3c907aa3faa238c3d71fd5007623884fd0a0a0d6c00e91e11ead144e14482f705ea1cdcbd9401d803a11c427e85051262144c4c091e112fe249c86c822312da42a24bfc9270452089c860897f20c526062388927132a3c7c7b582251e2225fc7a04931930224c24cac47109fa14148f0498188e20d6c1af8d3b135a00744c0899505fe0fec4dc81cb023e1d6433c835910221e944548ded2b261a7a4cac471124e13f4282907b0452478489f498184ae48344bfc4fd24da0b2495f496d89fa0d7c89f926d059210d24b0d1890796467200ec01d126a25b200ec471126225844bf801d054a249c114898122c125fe238893112fe47b41148223130244fc17190d8930313f42828dc700e2238a00ec4fd0a0a47b41148223222642f42c58275003925fe2878025053a25fc49382230a2642f24bfc961054a0aac81e8961054a0ab48b2896f12c209fc4c0969d0556143c27e897f137619c4bf889ad13265fdc4d9849d25f5264e0128015022d25fe2878025053a00549ea8116926b13f400a81fe925314ac8d748d58ec25942238c3fb126a11c41ff83f106b60eb42af88d5125201c449849298eba239c2e881cb2681235649494bf11a925b61ae8941a1360f347cf493588e20ffc1ad83ad0c2623c44988071126924c61ae8f5f079a3baa238c3fb06b60eb430984712e46278a47fc875102e48da238c35b075a157c47f847104e60fec4a8871b8eba4f7c920447191fe0d741af88ed0392250438c871b0eba1d3c49189e712a224c405593e100e260548e98f651ebe1ef40a384712aee275a4a0c8ff11da2504476835b075a184c13d89312fe627044afc0ad2e5525061ad83ad0abe248c4a885d3015624c42fb88970f2a4f8247fc75b11fe58841fd48ff8eb60d6c1d6855f0c2621bc8e988930bee17cc2e585d30ba223fc1fa8273128923fe1ad835d08165fcc1f788d9014a07441eb80d291c31cdc38443fb933226844b688ff038e264c2328923128212a426e8869106a25fc4ce93cb132a257c1ad88e1017a0d741f785cb07f626944cc89a112da23fc0e395c31325257e4af89a911c20d6c4cc89a1132611944b688ff038e12a426e8869106a248c4a0897f133a4f2c4ca80bd06ba0fbc1fd89a50e72172c8dd865f0e1216c4857497f92be4ec44d4496d924625041a4835b11c25fb44ca83fb134a174c4cc89a10eb60d744af89a92ae6267424d899308ca136c43484c9017a0fbcbfa897f0d9e21e44b689a70e7256cabf6c95f13522384bf6897f2feb130c8db57ed924625041ae895f135255cc4ce899913425b4624d9574a36f054cbbb499391c2264c1fa895f135246dc4ce93b1896e602a8dbc999132a26844af89a91246250424d83b1279655d441b883512fe216c434917b11fe4ec411896d0a2f722d43899546933323844af93eb13512386491827b12be26a4491894111c202ac4cc849922f626840e891b7132a0fcc4c9846509ba21bc8e984c311fe5d7e05080d2aaef0d741af975ea36f23848bd89a103a2266424c895f13521d8c49189410b8a46dc4ce93cb2aea20d44bf88690dae138438487570cbe269a8dbc95f2ffd45ee4cc895f097a26a24ccc60d303d257e8bd88ff133212e44af4fed83a2034a4afc95f1fda55dc4ca83fb236d55de4af91b7133a248cabb89409fdb2674bf6982113421d44491894111c207442708869106a3fb49e589949fdb3fb44af91b78b6e26927f6c95f2fda3fb437585b1304226841f9899308ca46dc7eb57edb04226848bd88ff09321274bfd4fed92be45ec47f89231282266425c899d0b6e26947f688e107f62654abbd57730513fb64af917b11fe26642db89a509722674c1089a10ea2248c4a0835d03a21384434883527962654bf681af034e0fcc4c98465030610b47f6499992be16c4c0f495f8dca60844d084a7304a26943a8917b11fe5fd4c14886b304e227407f81130de226644af5829b042268425387512af2138423281d1132610044705827b042268425387512fea0d7c435889d2b221bc2a17c1d1285e1382c12d8211342609424c892312825af62e996bc93334becbf88998b04b60844d081cd304226848bd88ff2822267424e89231282608e2e99324b04345ec47f84bf22f623fc372980fb0065e34c0f57f586ba0d7c36497f4a2f71b948bd98058c1a5e328bdd805301e60848bd83fb134960864d081c70ea212b4491894106ba0d7c4ca84e110d221ac41a87af113a4f2c9d5899d270e) (ReplayFast.packedGroup 6 0x2d625e8479031e02c4ac4835b06be113c0d6835d0e6e125c08c88db2fe2126413b80b513be211c4ed83ff11d623665df92091246253213bc35b2b121cfc1ae835f089e06d41f789c3138e09dc1ff883991ce2efc9048923128902d60e0834706ba0ec405a97dd07fe002c42f88631072205c9d588d908d2256c4a148d993d6255c4f4935b0676248a058c47906b60d7c22780b107fa100c0c7897911b60d1c08c97f10932070413b80b5108f0d6c1af844f035a0d74ac48737092e5fc44ee8469135d02d61ae83b12fba02d213bc35b2b121cfc1ae835f089e06d41f797f1135611a44e240b58296132c005885f10c620e440b87b9275602b446c895b11e502c60c7847912f20d6cac4873f06ba0d7c22781b507de06b439b849711b60d1c08c97f10932070405889e513ba27141d897dd0016217c42c883910d24eac27089570ebe248a058c11906ba119c4eb89c107625f740a584cb03820d1c005885f10c620e43dc93ab015a254413b88ec8017052c0f288b508ea1c7c07494a31cd2211c05880b5001525e648087fd86b60d7c22781ad2b121cdc46d827d0ffa119c487894912ce09fc192898c929306940d694408ffb0d6cac4873f06ba0d7c22781b507de06b439b84972fe212644f2891513ba27143fe886910b24e44192899092775fc4232846913c92406bf883fd116e11a4474c4bf122922de25f890088f311e447489d288f324ec491894908f227444c2890708d2119c4d689cb07fa0ffc45b4975879a457249dc47913a2261448388e913a605ee19d81c50eb2126423389cb27da12c440a880f13921ed4405889d029605ec91d83d1283923a623c89d1097a25e223cc985120e12641ad835d0d2e0fec49d89d3097a12dc4e589c908f21d7c4de8975268e23a419b80bd12c615541f7493b867624ec4b1810528763e165f68fea92770cec1af8667086a03fc7f58bed27d921f619d942117da50ea22bc499097a12dc4e589c908f221f20c7c18f08ae24ec4838985897e272c4c2846713a1261625f89cb0986274c7c48963260a0fea49dc457130a24ec6838f8508c2116c4f289e71f12259c19c83fa9f13044c33392be9f0b115c4c284c31a0f116c48749bf8ea61bc2402c35b06ba0d7c402498586b60d741af84bf097a12c4484891708be24041fe83f112265e3448285b7076220168c1843b22e1115e22b8461100910f60a5843c900b115c0c7880512f3119c4e54975896e27240a5849906ba463405091f101fe4afc336870512c60ac47d24805900a12f44e948058d2e0d6c1ae86e5100a23a420189cd2f1a16dc1ff89ad24b215a4a6e9002900b20144e68bbf2412248c4a44805906e02841ad8fd107fa0e3c4d64457831e0d7422b8805097a12c44e989c9106e25bc4de83b126b63f4c4e680a1080623a24b7d7f307f20fdc4a488b791d22efc4e6483786760fea402c93b08ae12f41fd833b066e117c4dd897907fe028447a47e9a7920b7a22bc18f09320d741af883708ae272c4e481c7270e12dc4c289d30d9251b43a88335100a200407f88b7257e18e437a4457906e0d6c1af897508ae1fa44b78979137e10ec7cc82b305623f9c2168f84937f3e7415982b11fee10b47c4497986be25e421d877d1f3925e61ad877d1f311fa622b87e902da0f344bc877d06b60d741af9091087642624bcc35d06be25e421d909920960acc216918492f30d6c1ae9091208a0acc21691728fd30f343f4497586ba0d7c4eb9387096e26344f3833512771fa41e6896e906f063c265814b106e24ec4e589c112e35fcc4a88349023e117c0e089b307ea23b4055877f0f1a5d7a49dc837031e12640e3893b08b627444de97f312924d1c19d832d13a6261432f87610dae4aec38489cd0b62608a4b7c35b06be3f4421d8fd49277126422d887d924625244de8465135a0fd447483f3139a216e0508d06906f052c2368163031e1264262847913ca272c32f8803124625440e0843c90070ec43f4814b06860714196898d0dae4aec08f89e30ba210f47348951015a09cc47647e986b60d741af91510876455221ec3b106924f2c2eb80b7106e39a442d843d08e911e61af845b13a2197c21a80ff07f60ec40e3814b0ebe13848f88869014220d447493ab04e625220c7c49906b60d741af9589089e5fc433987370e7e04640d681b5092e0fbc46d82df0ffe1fdc40687e913ba27140c789150382052c6d1895712464fb44f584bd13ca0ec4857418fafe20d6c1af844f036a0d74ac4873f07de27140d68737092e2774339811911b60b7c3fb880d0ffe20ec405887109321ff44f284bd13d64f2c36383b112ae11e4491818f0ea60d623fec1cd098651a44f547e988ce1fa4ac4867306b60d7c69d844f034a046446d82df0fee20343ff81b506ba1cfc1f781ad0e6e125c4eb89c10ffa243c0e0814b12b6368c4a847fd8a1e00941ae8183288210b414e89670762443c87d82b320e11fa6ac4867306b60d7c227811911b60b7c3fd8347036a0d7439f83ef035a1cdc24b84bd0fd212fc4848905122e11a426586c70e9a240443e83fd0ba2244a3f4d58906b60d7c22786730232236c16f87f7101a1ff43f487f910061ffc41d880b0ff60d1c0da873f035a1cdc24c835b06ba0fbc1af849708d207044ad893b12de1d34a368971137e4fe44c4497189964f2c36389ab10fa))))) (q (q (q (ReplayFast.packedGroup 6 0x24f436484ad029924d62528f64924f50ec49f492383da07ac4ca491789524d1a48ac27b122a079c0f485071232036c9258f1c922b24fc0f681eb259224f4195866d1271244e0f684ff0a0e440488186070b11243e0e48071027524260f681e7120f044c16a490583da079c6f9908e9203435c84782231ea9211e0af884691eb07b40f592c891e7178413848f18eb24caa424c53d0d761a2418045f18c8215ac2f84145801605121b3c367106a21241f187232a1923b626196368c97179cae740058c36001432548eb8016197c39b9711198d23a6113822920c52296b8e88a52ab117f62fe86092e59239e6468abf094a320a471c5430a3e08942bb48db8d0a157246ccbc5267a2eca1a9c75325d60d4a468c4c5026922de00586db0dbe15e2440c335178121de0e381c5038628fa423c1ed03d61b84194483983ce07ac41bc60d04b120163ae9340900714b42e447ff87260e447a847fd9a7259a23fcc52706c514f63b3853c8feb3cf41c88f448fe30e4c1cf91308f6f1d84998479d8ba6494cb3246c58ec2594a361c7390e15143e1cf90ec8a171a2417d44fd8d8a1b0c43b448f8dae4aea22bd1bf1f91100639b870a87f73fcc802435f9aae456c1e4916886bb04143ce435b91365a4215cd2f92d590a060e8930a829b4bac9f640259076202c1d896c926b900763c680ce802b5864435400b803a009400a835b06ba0d7c00582812b12113c3978737034a13a4247893b085e10c407f814d022e0a8c33682cd0596601c13bc77d20f905361af800b050210c4bf881132cda0a041ad835f1a76002c2878025053a10bc9ea863907f60d6c1af8281089e069400595890e5e13a439f835d036a0fbc13b8737091e046433997f11a7610044bb89dd144e26440e6814d04fe0b7c3ff87f91b461fd44ab82b90656248a200c46707f70d6c1af8281089e069400595890e5e13a40128015085e10c41fd89e70cda470408b43fb80160d7c140835b089e0694ac4872f09d25fc44f2842f1a7610c48e180ff0c720d7439b848f035a1b943a6966d300e243c0e083250f6d0a0600582810802272c1fd9275301d0fee005828108020fec012801506ba0d7c483842f0862045c33682cb13a60cec88f83c922491006005840130221004005835f1006115c21784310cda264a22bc3fb08c2117c4dc89eb122a0ff41ff89e9241223ca200c00b0802200c93a966c88030fec005941106be10bca388f890c72197c4eb896713ce1b1c4c096e08503116c005835f085e18e423389d13022197c333941113a6258c4e4849d1dd60fea13bd817138105ee19d8280816b188c3f8400b816a119c0bd80b50016116c4e8400b816a116c005418f86764d1a005c0b509b205ec0c78f8904ee199c005835f086a0b1c35d80ff093211944d68585139a10044e9933d08ad10060e383fb06763e149aa42779a0e241a0c7c935001505ee05a84990a1e00941ad835d06be34ecac4844f2fe2236c33987370e7e04640d681b5092e0fbc233981713ba05ec14e8a27064a264413f82df0ffe202c9c8417bab121cdc1ae835f06b6113c0d684972fe202d423389dd0e7e06d41f79817034a13640059441122a0ec4262866d086a0b1c160911f064a4ac205ec405081a02f41f740b5816a05ec4e5800b04ae063a0bdc0b500160d6c1ae835f2b12113cbf887370e7e06b40da89e5092e0fbc4eb89c102f60ec44f384c3121e41d413e89350cda4a6c21a898d058e249c88f417b8dca02d41ad95890e7e0d741af844f036a0fbc4e08737035a125c4eb97f113ca34ec287802509fa13141d8816312921ff44b3829d0ce2190488740b5816a12c425e84bf0016143c012801506ba05ec08b92bf24fe5fc448389d31392258c4b78837020a26f41d8903a82f7002c1af817b086a0b1c1ae82572a9105ee25e800b09fa142c1ae86390cce5734164817b13d611a4aa489bb07fa17220bdc3fb016a12c425e84bf093213f4285835b06ba0d7c3a9817b2b12113c39b81ad064a55242d885c910723c7c480417b920e05ec4e8400b908e002c13b8401100711844f244019102211c00582770932100426184b713ae243c0a584cd12e2270440183fa88032014005818f06b65e342c283ad08024aa2440c00b031e1c14c02818e90ff1d4c9954805908e002c13b8804908f116c00548398de21b243638988900b117c4d9447986ce4e22201c75d0bed063e0c7835b06be20141e68ff508763f9213bc0b50015063e1eb83cb031d02d622f80b507fa12c420183f7135e22dc4d588e3076202840c740b5816a12f4258978d08be26bc4dd89b7116e16dc40283b113565fcc1fc8943177e238a05ac3ff07e212fc25e84b12f1a02d448289c31072271a05ac0b511d623c447a83b10b6e201205ac0b5076220140c780a1122616dc48b418f86b60d741af8fe108763fa205ac90913be23644ed40b18ba253a2005c35b08f2562439f835d06be113c0da83ef035a1cdc24b88db068e0464bf88d3b031e126405880b530261ff40e0827713ca27744e29547076221a4bee8859001509de0b1835d06be125c13e84671382278c2e88325110102d60588479016a12f4ac4872f06b60d7c227873f06ba06d41f781ad0e6e125c46d83470ce65fc44748469116e0ffc9178909120a244c48b88d109960ec43a785d10d8e02b443f883b26c5) (q (ReplayFast.packedGroup 6 0x72c0be4205845248720eec4652a99064e1a3942881470cacb16407d829e5842011cf73026e415a010c839123a008447e807d00260d240f681e703d207ac16d84bb04b255cc2d88023124224cc48d892d0ba61d74882859109961b3c49584c1126d008e03e88fd123a12ecab982db019600844a18163002614440f6802303ce07a40f581dd217242ec82f8fab219608cc01a80a30f121fbc0c991050b221094bc890cd00f20f3c15582ad21a24064216916e832724740ee81e703d609642d882db002625ac4b9875d0fce064c49c41dd923a12ec4a181e7210a004c10288fd123a079c0f582590b6201f425d957305b6032c010894302c614440f6802303ba07a4112879d220a164421297911226457c8758fdb01d208cc01a94b28f3b004c4b589730ba623ba2c8c8fd00fa07b40f4868905fa130c8e042db8042004c16d8233123a032c4a188fd02c601f40f681e703d2141c2c882032176417c7d5827f0f16147c29490d32496435a2c8c1e703d609642d889548a1b174c9bc42db923a00844a188fd00fa004c1a481ed03d207ac85c90e31c06080c16d89211266526425d85d30eba2034ab988790d9e24b2260c6790b2100860f681eb00fa4b2401088dd1286004c0f382590b6217144c785d32dde25f2010c01303da07ac03e92c904f2263c4be894311fa0084286894d131613041fc83c3130655cc6ab879d130d253600981ed03d601f49648279131e25f42e988fd03aa250c28681d3268e5a9c24c85b1031246f407d4943929a23f40f681eb00fa4b2413c8959129e12ecab98939131e268c4ec832b12d2250c6e889e0928701f447e84c12c6d24e647e80db00fa12ecab981e703d609642d8801303d2174c4ad84c112863c841ea893892b759f44cf899b09364c9225dc00b00fa23f428884ff0a1a141c8de970b09765dda4a7c8fd00fa49d44a74959929a079c0f582590b6209e44aac013126624844a5c5d32abd23f6009825b129601f49f588fc923b004c12d827a92231d949b948fd91fa25644cf48fd9072256c0f681eb00fa4b2400981e7123a23f412c85b112aa24444b8c5d32cf92556009832d12aa263a4b7c8150f2a4eba4adc95b12de256603e97970b6217144ac495b92de079c0f5825900fa16c42e2891712b523f60e981c711f925be486807d0026079c0f582590b6217144f085d326f6267a4b3c6892da9256e0e9895b0025258e33694ca92b724442e996a692b3004c47e89a3038e25524abc2ad292525562e994ea92a712a499e495186565ef24a7c1cb039a267a4a6c01304b6252e41c827a928709e427f85071285251e0559716928b044c185494387fe162a03ec1eb03ce096427f850d12fd004e03e8273002524fe2b585f690fb197c35d4013802601f443e840b04ea01f249ec149231924ee056932a923b2434196898a9207431c8a58225210123beb2c9339293123962b688df839620123fec1cf0eba1ff2469c1cf2cd1233e3338300915b4f9c456401b8ad62012009c07d04ea09cc43e81ed09fe14340f597970b62172496492750026006c46988cf122223f40e785d12cf9234e05088ef11be23742e8832d26f5006e47280a11205004e2d881ed03d613fc28685c92592234c3b281e90a0e2474009801b1272492438584e90e725fba49cc1e703d224d67d78edb1db1006e27f850d097a1722009c01b002601ea48ec01b002601ec0f381e911f33ea47ca82231dc1234e49988d3124223dc48e832d11f1249e0da8270924751c418549198d9212841d8936e922b073cb7348f9839e4df405296a70b965bc246bc32f2dd921f606385e72de105361d893da80fb235c47c893f122a256419d887d129e053400d81e703d2004c13c89192f2e181c78e83fd00f924560a681e703d6245243ec14d03ce07ac43e8959122b171412c487d927e235c47c81c503da07ac19d84ab10fa24f419186c1274e16c4bcb4907820a01c40a048d7829a241c4a788d712131264c01490791ae12640a684a7093625644a589058ec6171436a870c91af248c49e887d829a24fc13c88d7039e053449f97970b6217144ac832f0be31b249d3414d83da079c0a685f111ea24f443e88f9120a24244838938921324fc195890909824d1c4a7490983da079c8b59089055a43fa482c5f110fa23e44829275129d24162f8887d11f212644a9893f03a6126c4a586d502aa4d3c4309777128e255446b8459247121f62f888f5127a053449f89530eba07b40f381c5120a0cb416a80ff10f9241649c81050be223d449e893f12720cdc0e289530eba21f61ab88150f6a4b4c24c85f1029a24fc48b84a3129e252c3b288478daa1c2a2f8c14d127e25642f888f90676245449c8927102a20343da880110fa252c423893d28da242407f82af120921f649f814b094a21f248ac959127e17c447c833b038a05340f681e7276a20543da82d501fe242449e8847129612940bc4909927e12b496945f1922a204c449880f113a254c4ac8909127224fc491893d065e1d7448c85b72c6617c4253895528e2253a48ac959127e248c49e832f2932254a484c909029b24fc48a8959029a0cec19788f9124624f20a6c953122a256431c893f0eba053447c8923127a16dc36488c18de6230440b9498829b24544ac8639127e05344a58f1f1269053649f8953122a256431c875d108e) (ReplayFast.packedGroup 6 0x378c26b8d2129f6395469f8035071e518c40d87711b16376c696c0571d5134862cd81e31b6633c41ce86451c2e378c69682e31a4134b66f08de29a433aec8f64d1183c636cc15b85931a7d166e0f182b3056a40ec0f182b30c8a36a46f18dc31a42206c3b88d111b4a154417192a10b35348629384d729423374a7d8db7071e348468dc03706c534460f182b31b86105426b859b29f636dc1c78d8a8b370acc0f18cdd082a0ad46b886451b52378c151873b036634b4a50881b0ee2166c6d28cc785c620bc68894148b3733741ce8e80882b078c1e38dbf1d560acc72d43c7981a35742078427085210520f1c645181a35742cd81e3084e533c71541e383c6191469984d309ae0f5c7139361079a38720f1c59b05461cec0d984d309ae094c19381e30a6207fc0078011053e53442848d6d078e39d20f1c73b0366094c193859b1af213bc0198d9d1ac2346c7558e111a2a03940f18087198e4cdc4624d9d9bc60a8c27593c107ae3b526bcc73b0366094c193859b1ada346e15185371f11166e6f18f5109aa134c6bc93dd1a3613bc15a8d3f09a613546f18f511af24f7468d84ef056a396c07286191ac2146c19f82a30066094c70281e3010e166c3df877b198e33c49e083d71cc9166e26984d70b2e166c73293611cb135e63228e17056a35e268dc2a30a62378c0ff800d1fd24ccc7a88ff71a360ad472d8cf11a7e395476380e50a4e012c1b1881b1d12094c7024d1b9bc63d4468d83d704ae36726f1c2a31bc6394471882b3056a36bc6be92f709dd1f7e3ef83629bc7191470a81b90e824064b67820105f6470c7f986451c2a18ac151874103724064b67820105f6378c14d5019a0323fcc3228e15054642d46f1c73b0366378a85ac52f1f13526ca6846458546191415482a7054a3e2485a8d7d24d636ba7c4cda11b9a3e24a5750b5a15e37266068d5d1aff10b467d464584fa35fc1578e310c8a399c2758dc8a15f1ac41855075872e3762831c3951bb135fe13e8d7ea0970034a074f899ca240946e64d7f9c6235fc8258f891b664094277504ba03235fa822d1ed071a0e3c76d8e7ea077164c6905019981a10b46ae5005a5be087a801cc7f1c7d3fde01d803119b13fce6d78d7d056238c27f4c4d509ae3fa27f5c83f06dd3fa62a7838a9fc3036ca7c4dd98876362c6ec94a29fab09e403f4fd38c0e163a7e8c03f022d3e26a728e67054a38aa7c2c5510b153d566ac8c8c9ea34094a574f1f8c0e4a9a775c6b11cb93b6e26a84d72ee93b1e67883931ca93aee6ed822319e13a066c58e811b6d362e21d922299ab00d4450441589a6135420a93dd19aa362a758cd5919593a0626a84d70a9e3a02701c6190c36380c6df4e81874a0e0a734c4d509a638749ee8e809c07533c6d44df5855e5c026f9c01f0849372667881371cbd368e2b4856d14f11a063408ac49acf399ca4a8e169ab3116c2328c809a7304dc67649d183962742696ce5f1b860acc75f4d07823e51ea66aceab056e36fa20ac4151b4235c41568d78882b105471582ab1b9930361e4929d272e3032663c04900963382606c3d307aa359a5efc34b09a21d9436b8552803b072400e4bdb894e4cf2340d5f915510496340812493d7003c93449e98ea612b4050817c93cf56fc4f2d52d2825217622d885c93c7186c29086eb0b2e193444d88430fde37d24d1d201054104a64d18129089d278629786b11bc9277e25384a117bd27763a9967093b7174c49649d9894e4d1a4ebc74f0b6e52024e9c6870d71274608f8dc8939b16dcb3e49b3894a26ca4e5c1c3095a600242dc4a910b5272698788fa900b174c402406180c23ac24e3c5830afa14524e2c0a1248d23063a786411181270e0af86e12b35107e32b841f085d2706253927690930a7c83645858b0a21224ded08f055e41ba4ddc8eb10c126e64cd82471ab214524dbc419284e12dcad049af935e51da4d9c14b262654ec9f649afadaa197c937897319a926b60a581c72f5926ae0e8930c93471134a09868b0539268628385510a9e0194013402589421744012401d815a047c03983670039267e25884e9034a509a496c4a729a519762a881e91259154e2a996fc8017002c32e499b8016586a4c9c00b27c926460059778931f002cbb9498d80163b1a4c5c00b2e152626005976a8db3002c36c4159801605623e9c00b0fa5261e0059318930b002c5ed498380165c424c0c00b2da525fe005972092fb002c9c5457b801615ea2bcc00b0af125e6005938292ef002c696497380163aea4b5c00b181925a6005947292b7002c94845d980161762125c00b04951f5600587d492b3002c9394955801648824a7c00b24a1253600591ce9287002c8e840278016009a28ac00b0a2922fe25085d10b6e1d3c3638025117e1bc249cc689214124de4668a26926718c423e8424925b002c8f985ab2ef124ae2b5970c92535cf474549218b0a1a1c759491d9f5208947e5491b83622682119c4fb0465244e0e7835891af1d4c46b48fb894223ea3a3c7532fbd100e2e9840285070aa414147458e8e1d1247ec1cd26a1189626a862491df1b5499f48dd83a648e241cc7592b151f9e01e89288f3b0bfcbf547898ebe5882367c52b21691646341970889831d7cb6044bb81e25e0a1a4c00b04b6004c96c404d8996013216dc1c7259908ce28195c082fb))) (q (ReplayFast.packedGroup 6 0x39c41c881a8809b013c01781bb037206ac0d980df075635840268e9f03c60cfcb6787331b8613ac71f41e389de35e46e1404d81be00bc02783ab1ac20e9c7388ccf00ce078c6068d5d09a21354269840f084e10a4a678ebf1b22388c01d81f50c36206c411881f2cf61fbc3d0888b009a17e44399449023a0704651921502850cfe07f93f283533f846b040dfa63e00ba027c02f1fc21654027843b181a357406f8cfb0b2610a46a840df8b2a0e3c027843b01be06a46b081e30bda373434d833e8bdb16541c78d78835335846068d5d084e5b3c3998dbe81bf35842ca804f08760e3c0178c0d1aba13bc0fa8823103e1e8444581a901be109c2758e3c81bf13bc01d94af1ac214740f180df1d56533c71580e3020e11842f640df8a3a078c34d967b0c2e10d401d81e309aa134ca67842501be041c2f6c16d1acd06a66068d5d1aa2109ca678d6d035234ca2cac5951a8a30a401745958b2a00bc6148d610736338439985ed1b6d1cce0f18225280917b66b0839b0a3a00dc1b18e35103e222c2c9802f03c61ccc3a084eb0d6a39fc34d81a9144e0aec70d459589ae00bc1d584d12a01013e01784d109aa0e3c3f6873b009e31ec1d584d1071e135439987411ac21654a6b85ed0d6a10d465580ff0d3634422f6cd61181a17b46ae45959ac20e3c6068d5d0b2a17b6b6792230ee2206c0fa8d7e8b2b358439984d109aa1d0435a8e990d3632aa027c38f0fda1cec01784d109aa1f1c2ca8d61114a556c5ea8dbb044a00f4a3185ed009e207c06d92c7086a3a644458cfb081e06a47344bd5999a358401781e309aa134c27794af007607d440d8823103e119c3f7888b144e329c71d84eb057610d474c8e1d081e0132452c4d709a60f0400b800f293a00ba2cac4d509a21f1c2ca8c7e8f8f078c26a87c7176e303499e47ed981a134426a84d7192e4cf4622473b871e1cea3e3c02f0e661d043338fe10d691cee26a84d307960ec463c873b194e135426984d11946078c5ea8c0d0e661d040e686670d6a14f42af80b119491cee26a84d309a2119c65146998a0613ec2c546239802080c5c44595875600ba19fce032cf500be19f802e86df1f1c3ba8302805f0dbc6818cd91b8600bc2ca87cd1042518a2cac1e319c90dbe6818595073e358219fc33f06dd16561c687ec86df0dbc1c78cc686df33646bc8cdc850f188c143433f9a720cfc69f8d150b2a33640f1813706de078c3be8d7086df0b2c1b7459583c6134426a893686df1df46e6433f9a7234540f184d109aa24dc69c8daf057a03fc2ca8d3f19b2078c19f8da11b5200c4a50925b10361a6c34c883f06de2294a51433f9a7e078c017873b1ac20cfc34d82291ba91cee6d78d1502260af42688639181a357439d81b90e661d04269830905fa154478f8d209b67099412c4dafab2218e466c8c0d1aba10a4a6782d49b4b13ec2c445958c3618646d2813709aa134c2ca4da5981a357421482bd1c3d36866068d5d1b7e10a46b84d9d805e228268ac6971a7e34543588d791a7e33640f18dcd1c065a4a68ac7330e82345435a4d7d88b630e23f6c4d109ae1fb269fc4d109ae0e341d087ed1ac134e669f8d39036606ec0dc81ab1c7d35e60f1877c9a7f35f46068d5d19b236bc0f1842d1b3a33b61c6877c99b333b466c8c0d1aba06ec0dc81ab036610a469f4ced99b233b46bc81e3037606e439984d109aa06ac0d987410d7238fcaad8db3144e36946eb8e35044e36846b04da58e8233643998d790d72078c5138ced1b3a0e346d24db399b235e426a84d1036606ec0dc81ab1c7e33b46ce838d03c650344668d611b4238d46d2c1b3037606e40d58e3f1c7a394421a80310ff20b0440d8feb1c29368629887410e661ae472881e30a9e162421a86070582094c7258e151c62278c7004d9d837606e439984d109aa06ac0d987410d72400a6c1c613259535e66068d5d085a33640dd81b9035606cc69fce3f1a7235f266cc2570372336439d873303661d0469f86b505925b3c6e98201002235e419297d89af31cec0d98de69a7f06e466c873b03661d0469f82c92d9e374c18382010022379c17e4d3f9ea230346ae873b0e6613440d581b309a61c246c14d2da5960bf24f8ca3713e2294a66cccd905923d446068d5d0e761ccc26881ab0366134c0c182571a4133662988f51181a357439d873309a206ac0d984d303fe0034008825704a6060c1938cd90d62348638484c499b3336467bd36904ea4b2a66cc1b909aa1d042698cd9060e0bf4678d3dd086933660dc874129a2531a663c38d0736358476d839d19ed1056712857683c730346ae8415198e078c66c82b11afd336620a8cc72d9e35840f182251cbe0f1e1cd91ec83c7105466c8cc71ac25b3c0f183c709aa135c6df8dc91b8600ec1cd851d06c6206c3b88d8b29b636da66cc41503c630346ae8d2119e23374158842d19b1348620a81e3181a35746638d21085a397c6e182b119f5348666384151a2b30346ae842d026e33ea663c4151bc61ac4322c2a30615166e1ce91ec882b166c0f18dcd1cce348475f86451c5610546f184d7007a41146638d1529f639fc1c7946310361dc46c58d2d1bf5331e2cd81e31b9a399c69082b11b4219147158de305461cec0d98223198e37ea690c2b11a23164c6b6459b8b36397c2cd8d110c8a385c0f18db3082a) (q (ReplayFast.packedGroup 6 0x459e8b39076a56302bc67782231b614aa683d913f04523d0294fc201043613be05784eea523483c948529daa5a153cabe8388a52354b4a35838293cb279488246f38ea61bcc9d1943a9ae3380496748e791ce35c4562849f190d4a0e59d8b35095629b28b3d0bf044a449a7a7d0891e9e08a48b3527d835a026c4a65273893612a4539526faab22c8a919c4a7246549a619381571b7e0c8a930c34d129a009c0dc80f905f9496618482a1059d494e16a92ed054149467a19249a28a08a483e48a3a4ba48fa2b9c573114544068808b26a48f2d3c22d8b5c9c0f1654703523f8406390291dcb2716b62c5c53a87592ce148e65a884a314e948ce2568a74981b3034b9d8514a4431a3c2ae521d8a2a3ac63478eb0923b24747ca5215869606e28fcc02100161c228f9c65f2e1d47a617d82fd05760c2a8f3c0ef01ee10d28edc5010715474617d97e105f9473e4a683089e1f5a6c78751c986f6009a403c467100d46ee1a685151cce1d04ad249e7869a1a4c4f385ab037546be58f9723166946a61eb94d8a2d31d9c35a874322d140ee1a583192075462e59a845b166146165ae9513165945ee70a91a9114945a63b386b52ea245a28b8c693025e45c28b9d261299945c617d82bb2209435686a8f53044e45b28b7d12907ae3f028b5c3b10fd545a639b88a49f5f3ebc76c515f9e36398c277821aa2bb24cc21a4c9f8ec61c22098c687026130b665b8c9f185a55d45cf515b99424eac5d05155acb6319216dc14905b5454e4f6807314d9454650780731671447e73382fca21f16a41f751038b5e1452211d44d08464f12880c45b164543fe36f86db138d43b65cb8b9ea1d71d5435150b78eae1d346604eab8a4e14ac29190b686530ca436d8eaaa1c7230c4ac843499770f248c54ad7997612ac24e8ad6a1a71cfc39886b8a1a3153cb9d4ed5869606ec0f18ed4a19b1d0c0db8452a197043401350458e6e411285ecf47072644ca85cc97f0d6942d62559624a08f117c65450458b5e399a81dc1b901ea36fa80cc6e12a5d400e65386e2a003157428a4ffb918650927fbc8c324fd3fce01783889fd7340c10c4fe983aa0612110c4ef0441333e66780fa9fcf04dc7a34f879cce06ea7b0d6a5073e59827adcb1f2a262cd27a8cf6d073e4672362c68905fe1b127a5c7610f8d3cae277821e9e53071c0e18a0a9e3f0bac0dd4efd83b60c2417481b8825306340944ee58e6e5f5c76d4ebb9d76319a76dc59f1dab1b6c28a4ec7a79a1a3c28a4ebf879a427a75dc45b18b13ac61bc855c9d571b7c28a4e9f869e154c9324e999fce0e4c7794e81a0023b8273fcfc70d363f2a73ac3cd209d39c67c683cb1f0d0e1e2a983869cd339a47818393208d39a61cf83911df9399e348868d0a29056636c81590929399612d80130bca17844c895689cbf16a40dd4e5b8d521abc0dd4e5987420e547724e558e8247126becd7d18793946010894f1c35392e1f292609c7f4b8c0834e3daa820e7c1c88f5a8a1f38f42878f289c7b0e441c98f2a9c0b25fc35b47ff8ffe381271dd5bd1ff538d689591270d36448a718ce1b0e6e1b12715c0971c6d389e2ac981a9c473cecb2b91229c3f0804057874105e2329c28a4e1d85fe1aea70dc6611c2f1d843844e158e6e1cb435b4459965611645914e11851e009a125c63501fa092a703c131037138168a9839f1e95380e89582b7205d0a5e14b85149c0325fc2694dfb8dfe230a38ed08b073e3c2a220ceb30d7614cc4bf443f90da21a44258859087e110438e819708ed161ea68829b024e161a6fbc94f0e0d379ebf28a269bc715542694ddb8136009a6ebc2470b5d375628082508b0f142c17d854d0b0d3736151829c9b93215c2354ad193220592540c45f15022b4419d8eb095a32c8c5bc8c5511fa314a540ca71159e2a0447e8ad09b870c6412c4dbf8e820a726ddc7350e861ae26dbcb7d189248fc5fc4daf88be32b26d4c6012b593686b4083589b230c44afe896d09562f026bfc17306210c7e18f8250916f0d2c45b81ba9af309e42c74d718956127455e4d6d82b6359e0ab80269ac3025c1e24d5d8a5a52d26a8d673283d3516232972291ff23fca8e49bd9c0e26f48064d3f87721b74bb083ee8753181429683a89a731cbc2744d338eca12cc2744d2192b634561a482709a230f949564d0380be016c0dc4cfb8a36476a670d46b024e109266ec87323921fe2311c34f069a188c0574cd9812a06e2667c3c3078216a42494ccd837226140de40618d0e1af2017c02f00c1331e01793fa8cbb00bc32e4553805e154a4d7c02f135d17f601785fc995700bcb9c4ca7805e5f52652c02f2fcd31160179550985300bcbdd4c0d805e5cc2600c02f1bed2f5601796f892b300bcb9948c3805e5cb2452c02f2dfd088601782208fdb00bcb6647c7805e5d123d0c02f276d1d26017927c8d7f00bc35f4741805e4d4a39dc02f23cd1cce017943681ef00bc07b45f9805e4f422f6c02f278d165601792d08b2700bc46144ef805e4a7a26bc02f23f11356017926e89a700bc4ac44d1805e47ca0f1c02f246506f601791e881df00bc07741bb805e1d220dcc02f037906ce0e2832d2ec64b4a0d5cf6107aa3b9a0d4c02f2e6653f20b2c97f0d71037e0178061070d013e01a8033201501360708165020d00be027804d071a135c26a802f2612) (ReplayFast.packedGroup 6 0x12247035685989a2e0462f957518255a0635a8959138d4a8628092a111e559ee0b9878a98435b0c5528c2108c22b1a610c33b184129fe2e985d114fd59ce15e8232a013186c66a49bda01226f2b38caa5156959b643d8552accb1bfc37c8f86acc35db4b2dc76d194d4f260d693c888ff10dc23f8434acb310647035657839a276ab29d57304a159463338436ac970ac467256498e7e4112b16c29f2b5230029e6c0b726c54b0601d92c081eb03d49e656259d62253ab10d13d07a64502666c1e905d23332b0dc7692f49586618583010ed2540634486b48e6b2a3c54b8a8b2d962a4a35bc7430e6a1ada8dfc1552c313f0eab9899088af46fc22b83c91f8551cea399500ac3312e47f4560da2625832738ce711ceb0f5c73a561197ce116c5ec560b8426236a20ac51f082957e6a6a9492aa7b3e841e5953cabdb329cac455cd9cbe0efaae1caf72e462bf2ae0cbc52e462ecaa6ac435086e5edc23d94d4ab7f57d4315921581f203d490a829aab7b289cade8af90ad62f1aadec56f2de511fe23f8424ab43397c1e2559ba4624a64a2e5593aae21c1473e51b5886e12f49528f9ca21f00fc03d805300aa42a47e892c700420c0469186892a3e46d4331865312ee4b448878e5aa36b5c0c29c95690d6a236c1f791b5085e18d421283b92b0d16a69238339220116962d285a909aa5e4aac8c7610d6d562e4aa86baab13197cbb64e5f8b4a397a976ce7d2ed938960ea92ec91c7238c28f8e249e973d2c1804f2b8f8e3caaac2c0f31fa155f60789648aaef1e9448755738b56169c72d5551aad21da435d94cf0f8e0c02aa6cd231cb5551e261842ea8c30d343448ca69b6b13dc6da4c0d8d5e518238bc7171819392669a83d71c9144c61cd838f2261550625f96369c0b171c702552f8cca42e2a86d4d7100551ce2b7947318d15406a398b28a3130f348c453a78e3e4e9aa7ecc8f2abe3102a7dc7690d6953e63b0870a9f0f0d347c354eb8efa5efa2c8c59113355396ae783c307821b7472d54dd8ed2102aa6dc5bf1cce53662aa8ca499af0c6466b82a0a8c7090ca3154d78a0213e42c554d3987e5c8c64454cf8e6e1cb435a54c79c525da46f754b3a40632626d2c5031b4952be1978b16a007457426a41b183aa062c0c181b1194a400aa4dc2bd086d526619d8c08a5a3008403d92d10a295256010975729271c4420552f98ec24be29cfc5d3273d368e6d18ae10ade29daa40c5d12d8551ce2b685691655518e1098514a54b1424ac250a980224a927cec437086a12c42124f8b8ea624ea74ace951f420f347d18fdb05623e2a7c9c51d209a0d8c1e6881b1f263e7441f820692831df44a0509d8efa42a27d0d09f1f421df274ac51d1d29413684c90710a3a3a3c1b14fa1a13e4434155904c9d2b3a541b14f9b9f360f241e68fa09f373e6c1ea909ca8c31aa46538990a89b10d416a80fd13461092a23c0e3041541e683c83cd1f2951061448322a86f27ac01f807b12fa5e7ca8f53c9834a060a56bc4d915ad22de3b388b69a0f116c68349ad893e26b24f1c2a913c542de08989228fa700843e944d78e5e135a66ec03b19b90136019804c883f12dc20f414591ea0512119c5090465383e0218e0e8db71b6c9e44d3f8eaa42da2efc5df1a7d278615f89e08b8317042dd943380421452277c20109dd082e0f0820aa8531d54a30532781b623a26c6c3471b1942863aa9326988b0d34622463f8eaa18fa3f6c693214116762ce87eca3d30c244f5802100824aac8e791e8852f0ac4159903882af055c14b5421a4024f72a0ed4b7048e561a2ecc0210bb15056a5b8434a7f310d421b84b908494fce0a494208fe74fcc9fc833906762a4203cc2070fe601e25bccb79062a2e02a08cc09066a310a90cc76f2431503e0828aa8a81b57b455a53fb877e0f042808017249d4fe65dd833d15614fce56f8c67066e2faa9f3c4c508fe10d29f2ccb919422e84aba8c2ea7bf0bd417d81ed1ccd25f6acc897ca7b72d945d28bb917765b445da53d5a09610d29e8d1ed20f5002e700800b1b7544de1e59136852f008414b8326a79b03e40dc5283a5062cd49a38b1ea7930a4419153c7804225a29e2ca6d16760cec58f53c187ae3d1a6a5d3c527812a865508d4b17760cc46074d4b9a960cdc5d54aa19562352c55053c5ac960cec1968b1ca78329ecb638a6aa76f0ce419b8ade83570f3c0d553b59cf640f484382ab21f9188e3118b34a763117c62953a388be2b3a9cbc4c508521b6431b538bac16289a14bc247052e0c929c1c485098922064408ba48147028cbe55379978223ec5dc5373928611429b7c32d18354d4e0ea9103897206222ecc5d922054c36253930c97eb260435892ba84072c7c5ba820317e94d467b18ee707963bc27b1c3d7079a3d8a9a0c09504a14cfe21880f7026945768ae8436a66f2a245d9833b17954c6623e84349da33434a508ed0a6235c8c987c4a709522ada986c751262255e200ac751002a1382985c27d28d93b1e76381baa61325fcb6a52fb8ec61c3226bc1e90e6e399c26b52f992fe42e437c81baa5d7025c1e052e39a06493a801c15520054b660e28358a5a754b478d4c9f8dae327a86cc2e705a9419e084810f004d23a683388e921b2088c85452d180ae236a801c1b11236054c80152cd823e050c1b387a2a57f449c83b82291e75)))) (q (q (ReplayFast.packedGroup 6 0xb4c20e84471daa30a29cbd7630c26180cbb98eb1075a0dec30a802105ae043408a8113004e5dd434595a32bb64e5c0db8740aeeb14541248258aec710b4bb157738c265dae90696ff2ab55d8e309838d0bd62076b0196ff0aeb5544aa78363103a1dd42ba85432e635cc47d4573984b25ce4aa4576196721184598575f848e14526a0c2d11a820b5aba2c41b0869064e0558192ae7b4e8c55f573984ea00846f792af1daa1a2caad920c954b57f42338571954a15c2b29c0192ca55cce20c84472b995cc61eb90c6ae5b16ac371572b96764d6c599569d843e09c22bfc57f2d395c8625e870eae234a34b3683acae1f1744496570b8e6e1a0c2ec570986f601927e5cfcb1dc1093e12782709f973f2c1148f94ae0306ec3d085e8adff580ca9793c107ae5bc611390c6addf4ab474f88f2ad831e8428a56a59cce0beab4ed5450706483c2ab82faa30f179cb4e50938796461a788cf110732424ab4ec0c704e15a0e96a8514ace3084c70f518ba316119422f8b48acdb06ec2a98694acb3005c00c9683005d594e00b81611a05582e73382f6abf3569441755518a3a148c8a5554f806200ec77c554d8a5e1622a9ec9c70b4e16ac2685535a82645527e7cfcb1f9e3b847db869b299154be7e58ee1044e3ea2a8fc1af04e1534607a82a0a92b0584017543786320582895d12b1e7638d4a6490f28c9f51547a3864f229d4c4603881c9262d372640f869b1b9132b6661846119594b4611190bea1ef452c7a382292101193eb49861b21ed192632784ed0c91432e08a90ca9cff39fc7e752c587ae23e2955c11928f54a86513846715f943268649082a3d3340c9b45171a6d20064bd051558fc254d4b8151439d8215668fb87e1089a113c2ac95349e7b0e741c78f3ca21f1a247595099af120864a96821b025a5cea848c5d32cb941c62a7858aa0c703e41934e039c0641da830d07b22460acc8a1504581ea0a7a7d0d54f22a93e4e1f28f5684cf36fc0c680f10865014e09a84eb04ce036c0294e959a962a8cb60856b0ae138ce98895fc9acf10d423d8436998f59a41ac95f3197d3096617845b184919965d5832f17d518de87f83228ae359c4609833518d90326b038d67064101eeb368c43067a2aa2029c13504a613ac12b81e72556014c184830b23d245c416381fb0e7e411485489eb29a9014e09a804100f6014c955807f04a613ac7f09569299e09c413d86150b0a0ff43e382c7019104d609a834d06020c24333813504cf0d3418480db0e860d3c03f853d04f509368ae8636826b036c03f83a700423f8409a8309061615c432d866f0cca0ff413d82670cca04d4185857101b60c24337807f07fa550413d83f10cda0afcaef82a3074e504c1c690a913d63f84a5a85c9049a1df44a08f9b084e139c27284b1194e05841758cc700523a541e68e3318423e5a74acfa1213241848389063212138ce1e683b11f263e8a332c135061615c4336866f0cb60a8c06d807f074e0c241c688db1c660fcc3324e65871a381a719c0db00fe0e9c0108fe104f65a7420548db8c1a36d4a4a827a8ae304d418582a301b601fc1c68571286e0fcc306866584b247947034571826a0c2c06d807f074e0c24a0990a90ae23e7411982d48ae3036c03f83a7026a0c24a0990a922ba0c2c4f585710c06185431bd0d9037515c6afc827a826b036c03f83a700423f8409a876907fa09ec73285710d52199caf683012c163f0c12c457181b601fc1fe827b0ed242a40108fe12aa25c6c35a86831f3a5bbc12a82432a5d04d606d807f074e42a47f086370d521abc33386530cc60c0409a803f258a5a94a8f827b29a2180c0f192d0826b18dc33383011fc2036c03f89eb21520e9ca09813504f6180caa683f329ca18342f586630ca61a5c1c6802104b23f0cab996530a764b4418d80291d2a59347d285712a7904d633383010cc6008413a8e652c165bc4aa686d9026918de06d807f074e42a44f58fe12ad218dc1808585282609ec20595f9018e4b1c719910e8c6f3f8406d807f2ad20e9c1c682a305fe032496292c70226015446d81db2e0618dc13d860d0a7a199412c8683255e381e3be8fa48c6f036c9628053057a00fc17f8fe100fe533cab483a7004209d4b7788b90816095412187110cca25fc9688e070c6d03267f080db00fe533cab483a7215227ac950827b07e61854ba892bb21c611fc9fc81db2cb2165406452a181b609d420595f9018e1c4434394452f6e38a495056fd88e25be68f28258ad3b031cb7c8258a86f0c2c18480db1fc209eca1b969d04aa14e2133c25904ce5be61329000ade71984a678e1aade309ec205871107ce3adc72d56ef81b642a47f0803f05964b1c1a4956904e15bae13682fcadcf31042b58c3ea5174a2c5ad56d396762c7c1978b10acdb0ce419b8ac4871359b41c456d198d6127462e56cf988630f424e8c3aad9b31ec640849d18f1596621a9651098a4f9cb2c56c9981e0ccc63356c786560ce496b8c2ea8fb51f4b758bcaad83352c551856b15495ab67328270ad4b01ec02b90a906921ac4010895b1cb609c42d592d0a897512c995543784f60c2401092c7286e5a741218e66a003256c13882431cce4002b4ed0a913d6008401f92c7057a25341a493acad370d244794bfd994e200a2b8c571277e2ff2b48c03f030205fc6634e0781ee) (q (ReplayFast.packedGroup 6 0xf346b457b98a5a41c2bd9c34d04d60ba4826c18102fe06e27d7c77d209a3ebabd2c083073a0e3c67957a1875a5e0ca7e4db1a3da36c2a6dc34d0b8e536abcbc3a500c953f613d918708152e365c68c8f0ba653f2bc6c201015e5364652826d04f5376e20583ed86ee0fb41f28ddaaf071f8410e8f86a147428c7d357798f424a9abb9ca7f2cf947c605091f0aed72d9c5e3894b17655d8e01085c7129e1c2abafc63327b15ce65dd8b6d12962f9ab88c1b9063a4112b85c94d05f95bfeb86966ead93310c5c7894b1921589639c96249bf337e4b5dcf61201e4ec428780870a521e2ab51cb37163e252c57447938a5a008412a87650e161e4c3ea9335129e0c24b1c857d08115a0e19183210e5a068c2744793804209542e387650e164cd44a7879304f558e61fc9621a30e09eaadccd1504f54226adc95589e9f3d3c8f69088a8a7514c5b0536fa6de310a696ce671a5927c66a5807700e227c2b0ad44104f5576eaed8c2fad920ce41958c2ea0d741acb3451198e5e4462aedc665177552be5ae94af164d55b62b585f2aa9f15ac920552993be2faaa4bc1550921348615e9496851f0a3c690550f84f6510420551198e6e1cfc763510983164a54a734f1983a24ea26fcc7ff201e0a941599109223237e479c4f079e320aa478350a581420342839c5d12f7141ae99c85f2816b4294835909b016a41ca68dc6cf1a35427e32b86f90aa6266a826c3cd006e413484f54f18b42339a4d1c02104aa095c16a8435086e08cca5b944d24a6268c262899b252e06b495c50a3879a428a2cec59d1005309619e83311849525635495eca8b310d40c689bca15b516485682a92ad942b688b82a5215951668b290fd055a421a3a1c7370e7e1d0c7634d618b42358290ad215053951068c387e10e213e7e3be8f9f07aa429a04cc099063609428c8c3cd07ae46429e0c6df28814efe57a8a65065a2bda9d8d6a32a51125e36c8496a66f29ac0508a00a5074f1494143898712005c00c94948bdb17b4baf9336a72f253c3844091805e06e40488026a7034e045914cd98122336299bc5ed2d0549f60788c00a4b318ac4ce4e3b9c7a0f5c7b04d1787060e142808d168feb38ec1ce839b1ddd1fc63f887f49e4f3cf47938f40a42f19b490b43e987d206e2924d0bf1e76449c83b85431bbe4efca785139964e0ce45ae4e37af8e005c71b51378ea6543a895c31b2e5943de342970a916f1d9c01088b71801031609680c4a04706d493e81f92d753fde1f280fa9f9f0f2c79f4f27872644b2062c0c52c293b56b0b963913e501ee03d93369d634f047704e81894e00520fec60d03f938460da927c8127024c0dc4d7d9afa0f541eb91469afb3f34667c3d31f9132ae15482b52045308661083d3226d157639b855c9843451c1e4913893d32bdc58783331659110630385bd088125be6be87eb88ca4ec2327d6231c5a32aa122c2451c220c8a2bac24506460a3c1938027035a06bc03241fda41a184c0fe82752a5a58344f4909912de08040578c7f2ec21dac9178ccf0c060fdc2ba8c210376193c82587eb249e13dc5804c21a1321a44346924f001a00648258f9d290e1faa2bad0992a5a583463f9761040202bc2ba81bb0c9e55243f593fb090e49ac258842e8fd743dcaa48fcb27f64f041ec84b12491193eaa493fb090e12c42184575854648bca96960d21320804348868d05e2493c00b80192a9247949fd84b1138613a40d195510fd615d47e783d70c9d1faeaa483af1f3a553c336836322de206c61088430fd63c9ca2c82391d01333e63f82190436005c28083f7078655224f4c7672f9a4a1c3e3929e92df07f430983ad103b09d4a96437d8cae19a428a41fd83fa184c13a920d2dfe184c1be86bb04f220741fe8b1f140651c4333865f14da2be44f48b3a903b1d9c30986bd0d0e1aec13c918b22020eb41f9865f06ca491c5ed875314162bb459f89132b5e4e22338c4bd2db107f60fe876b245e184c1fe82752dfe483413c837d16722c7c5018ae914da02843ac896f122515d6216842b199d07f630981fd241a5bfca71437d87360e747a24341966a2c7c5368b33093e4cf20fec61304ea07f4bc4976a83fb184c1f98615075a20741a0837d09f214e40f981fd1c925bfcaad95492e660f0c1df842f086a007c25c811686fb0d0440e861307e618541d6837d1602392490684352dfe556cb99954886fb184c1d695490dce09621a0c613071a0d0429b8f1b06fa47b484083d320f90df678d838d0bd610b42ba96028683207430986150c060eb41be834106f25bfcaad9620868300843388b011d620d02338c6131e3619c476a88c28ce300843388eb1929e1c321bec81d0c260fcc30a8603075a0df412981ff1c92003c4618ff7096e1bec1e085530bb10df6216881d0c26185430183ad1e3644ac33897390df60de41be8eb12e2144ae8718ed58c4a3ac6aad8082903b184c1d683f32ee644ac40e842f0c2a3924b9980fa903b184c1c685eb1d6249ac40e4eb18cda44ac30986032ee63ac41d6837b0c2a008478d8ed5021a04541628113004e1f046a5916e9dab196c3378021086210742238ed524b144ae3099763225607ec29c512baec6184c301838d05465dcc75883ad06f61854010939703f2483472495db021a044c16080270f8244ac5528021129e4aeaaedc021086a) (ReplayFast.packedGroup 6 0x25d678e897515ee5c6457e4b79a91a0c045bc9045240213149b0824d183b47b47cd4b79a20a35a44de49759e3a3d3c5818afd095629923c9d1c3031a10c2318c43f04aa53f221fc20300a60804057843f04e654b42ce83ac887f06a4101805304aa095c13d826d04d610fa223c7e12f864ab221fc201015e00846da92a50b3a102c606951b075a4b7ca67976706ca0f949318f2b06461d2c2238631008a10dc4de84350fa6126425c840f037e18b4aed933d087e116c5db46318222042c4c283ec888f076c8f381b9028e11fc07f84470c5a1fcc76a83111b2247c2316c77d2109111e85681b1210a3ee41e68975055a43ea176c113088d06a6184830b05da06a420680d901ba09cc1018db5254e101495282a300a6008412a82570b6218b408991bf299a4af40229799130a18c415f89e518fe25043fa9189079a0e7c7af463182260d348f393f92d320312316c405098a4804a008c7f0c5a3d5caf587f507ca3a548c4462da5062e3484e856b29a50bb610181a9081a036406e82730616014c12a8257061236d495392a500420bb415f975713ca31fc28242ed869a58dc1518437085e479c15e89e518fe10949008f9f1eae57aca9693271a9509367908f1d0c5a1fcc9008ad88363309418841a98352080c176979501b203741fa8273071a014c12a8257075a0c2c18482a32a5a1264bcd9795254a36d401081b12ae210b42139757057e1f648fb89412ab654dc78e8aa5237e0934af793e5185a0cbc2b58c272d963072126d33d08ce5a120d8c34d254a1db48f3824d022643640d8424d869a0a8cbca8db50eda1314236920128020e2c12680172cb20af4bf189411f5e556a0d4c20305da5e54952827300a6095412b81a9284a5db415f96370fb20e341d6952d061218c4882955b2fae3c820d4c2ed040609cc1fa979b2f2a1db402981a88c6318c46a58f4f24664612318cf211c663c720d4c0d901ba09cc1c6825504ae0eb421784372a5a0c2c1519637057a348c184910503525f747cf9201154918b67908f1d1afe24d2176c2032f2a0bb2245d02305f9111e03e9252868334fc3a8875b19890bb602983ad0406095412b876d04f60d3c17694fd25be08743f0926304d6389cb3081bb06160b54bd993831df90bb613d834f04061db4176853306821cdcb30434184f60d3c02983ad00420954a7e92df2f06389c65342ed84f6014c1d68255085e10dc07982ed0e720d0468a811506150d0631880f304f60d3c01082550ab609aca8d840b06e6109424583ed037204440ed42ed84f60d3c101876d00a60eb412a83410e7e18b4223966d1d3e0b9c17582ed27590d0602983ad04f60d3c101876d03760fac20542038042171c2df83410cbe1d8410184bd2c6210dc36b86d121723e44a7387928b2359742e98ae684071644206840501ba03645bc82029ae30084bbb811113092de601085bf0b8e0d043b0865f0d2e1b94029825721724b94bb297b910c210dca8883ef0e7a1b54bcc800f012e06240de82a319ca1f2c44586491d320f548cd838f22f9080e1a08591080a103413980dd01b235c42df85c700a6095c1ee80210ec2197c85c97652f721a64101873d0dfa1b548f3842f084a504c18082a316f1080e3b0886109aa1f1c24c82029ae300842df85c712fe5b5410080af2eca15446b84d69a0960e2a2c8c34100421d8432f88670b2223ac43085bf0b8e25fc12a8d691af63a5ebc694fc9af70084a7e897f0dd2546c7898e0105c65baa6b4c02106821d8432f88671336185c4758861096e16441c686970b7e1b94029827307ea4d842f484d51af63a5c6b44f138dd220bc1368e00953f0cac54f4295852a4b221a0c3410cda0c2a1a0c34106151b0e39886c28683014c01082551f220d041c6840d080a09cc06c85551e26163c2008437057a0c244f2944318fe3e4a7c8c4bd0eca2324aae842f2c625d8c0d2810d0daa1b4421292b92e760dfcbdd434186821c0c37e85bf0b8e014c12a8f131f224934a7e4f91881a0084bd04f1380422176a6d83088683171c029825504ae16c42008437022a04341a0855f249a56542c78d1510ba53f25bccf9f1e260f543be8ed91f323e445bc8fa69e271df485890651e2642545bcd4b32941217621b82bd2c6e0a8c01083f52bb20c244f282fd20460ebc7cf95370be6225c44c883b102e59a4af7885d279a2de21a0c255086e0af4086811501fe100421782a30b7e014c12b8341081a102c1d683e509131df47cd4341a59258dc151802104e6037406c85550612348c4f29443091206e408c812b05d22534bee97d507ea0eec1a08c7f11d15f5620283bf2faa0eb491286d50e96154abead7d92fa95f767cf8f1d2ab55f66beb955b28f65a1abebc3d512695f56790955b1f3d510e81182fd2a5a0eb4a215421a84248a2614c0f5185148e69399238af97126c6838c50af8f5c8c5f3897116d95ef68f68f9696e7574c55097232cba174c5b28b73066229f2200c72f08015bae18096eb04f55eee204933508094b869709360a4430dfc9104aeb8ba6174457557a589de266a972c0210b8e16fc38190b912fe36a42c58ca50a9e5e92684c083073a0e6c6844fdfa7620acc80743e999ce0fa2311c74308a1080e0578623267a080a21fc4c125ae137c5db843f17713c3e1e68f0e92eb25d47ef4e978ff2149c9724d699d2e))) (q (ReplayFast.packedGroup 6 0x1d5c34f4c2794f202845074c25857a5da2606c43701e710bc0799288974f1df48434b9589ca329c2e441b38ea606ca11ac30f046902d605a9086971b47b48084b798a064f746704b73a9b21c0c3a14a81a1222ef2534cb5d165a23fc5b149a3a54a36d429997572c4e0fba4bacba717660cb454448ad865629a23fbc07115d91fd63e0970a8c63130c0c5459da8a24a2407682fc8a1f06bc0d381828a0b59040c68434861b48a4766954729c1045eabe82fc80bb0d341c19291114a483c1c2850300ba5c42002c117000a080e25f8089a16e062a002c505054609540298203022e167400295eb0fea095c95280890d2e1da433382ff2e36533ca2682bd06462a8c6a5856d00ee3de478a90091e690226101850504aa014c08b859d000a57ac2d880890c720afcbb687d90ae22a8c2b485f3112222a423486a081131414184825700a6080c08b82550b3a00143fa95eb0c6212c4151838d00420b643fb830d2782581c14495630b925e6419184290a2e408c39b91f723a23b04287900f1eae4ec401e81f70f8a210c3f7808905060e6c88647f78ae23a546a5846900ee3daa318c6310ae22a8c234856907aa465a282c25500a6080c08b859d000a57ac6848021014614142728db50616303477294fb2ad21a2493447a785ca0b9c3d1d711123606e2282c0530406045c2ce80051a1200846da92a50a0a3034a12450584aa080c02981170b3a0014af580a32d0610bc0c682e729f60c2a21fc43f0a091676a86859d07fe3652340c74d2e7d18c621b82bd2d050c46340936f12ea5262002c005022e080c188876928e218c433394950696028a318c117062251c43b480050406014c12a82570d6a5c6ca6795690ce61a0c3428689115a0a8ca2680ff021a0af408a83231546352c3d1827b1cda4cd41fc8935096218c23d1c2731a2a58a410082ed0d0227c45ff813b0f461e9c3d287f723a6204417090a52cde28aa456c7690d6a1a24ab494cf291a51c493480a28623014c18882550406045c00292ed057e55042d8976d0fb2231a34ec7550ad622b434e44f189e233524bac30d066a1a02188c1170b6209540298203000a0c44aa0897509620a8c12b862d278a268cb1c89350c634d8431849a38406001408b83112a82095c12a80530b6225d43168a7f278a36d415182012a36268c2048273171a15ac2f988910fb61df41154a7f987e324419d8ac09347080405784e707f209ec135826d037253c4b0a83ef2d320baca9c8ec08c5b12c4aa082a307e20eb49b089a30c5a29fc5958b63067629e253fc9350c631df4787462d8c5a1df4318462d8efa18b44a049a38fc240b4214969892eb10dc15e9683118f2a8c4638e950be525b62e885d32d8629fc19d8b94918f225c44c883b102e59bc46394110d01231e1f883ff075a5b0cb1f836519fd220619d8af68f035754a0646319d7e3e8a316c69b214514161598f790446438221fc2b304520894792400584ae014c21f82030b3a001221fd2b11b61001608b800500a6095c21f86a90ed214146d895ec8a0b1aa43b492b12bd910fe08b80050ed21a5c029825504ae533cab486b52e361f1c34183110546513415e877d1e16423ca64906e8623586408b400584065e54101802104ae36d49528005284a5d5c151862c800b095c1858053054610fc002831105b20c22188cf1d2f7a47b4188400586120a8c21f82d905c61df4847850520de1b3c0024505a10e1a6c847443f8efa422a188d05f1e1608343c08d1a85db0fc4974424d86660cac75d41b1844a3bda051c881062225b405141a988ca4e8a08bc24d071a080ca86825704aa014c10181a9049a0e342068273022e037495281b10cce0bfc17695eb0cce533c21f920106461314a4d443f9a9657f423288e883630c04126838d040636d412b825500a606a42068273022e036406e8021069a3034af58689069a4a946da80cb071a1a5c2d894cf2ad210fc0d8816327b2411449c82fd035a3fcc6fc41b1abb213149009401110206c45b9443f871a10149528db5085e10dc21f94b51a5e578c7ab94131ae22a0221fc38d07de5c1417e91090fe611942824117871a045c2968f84822f54b406580210ffe36d4a968f61040202bc9278c0d1cda003400c8fdf2d76058c0b681171cd1093612682032a1a09340d4820300a6095412b85b11b6a4a94206827301ba10fc33382ff1cda0bb4b6492832bb23c74b4b8bdb16ea276c61f443f881a036406e84051b6a00844ba94cf2ad2523421f863127b20c0449c947d1e3a462c7ad4631a50601ec78e443fa3ce086c927952d2826003400b8d0307de53542d091bd037909361018257049a0a8c21f852d0b3a52d43be8db9079a347221fc1a9049a0bfc02983ad0fc2199ca4694cf0546080c12a82570b6236d495294fd04e60fd406e80d923ce0bb44d195d901fe0af4191843f2bfa2a8c318930f09525dca318d33d29024c9221fd5d907ea0eb43f08365291a3c7431685a11c6e5f8c1df86b5002e231c3a59225089210bc24c843f164e2c5c0d98a74887f138499e9416849b06a41018053004210fc3188db5254a093435989c728c20c02126c3f504e6008412a8257075a09344bacd231819093606c80dd299e52348f3824d27b20c0449c829f0d1255fa126cb7912ea1fcc4409201098a2b64126933d15ed22064b688810621) (q (ReplayFast.packedGroup 6 0x250636d979504aa289c9528db5004226540a993d92a12250439c8c1f236609c46bad2c705291fce07a87f3197b22cc0eb84bf0312358422b4a8183ae4fba3f9c505144e135c18680f50b62008454097390fe6129c47f8bc08fe74cf4bf48b650fe6286a540c255144e4a946da838d0b6226540a99509128214b460f8189037e53ac5404c1f885247dc46681f28a0b03d418692a509ae41b4a7381532a1209549ec92d50e6e1ce4401827b0a0a075c2fc81b527c5141612a80f520da03c4a7e92c7022214124e7ccbf2e4631a226bc0f5031612fc186979501ea062c24c8255052e289c2d886db1c6a102ca7e89cf2bb64cf4bf484d71435273e9ec8995139e55f48ae4a81af8e2d945408bba852f380c14b9083056a402a3f9c5d330310c36002825701ea49d43f985c7071a095418686db29fa289c96392cb29d64aa2186c27b0fe603d4a16906d02220c325b5d7232f951d0e39787428fe718c407a47a383a2286a26bc56b264509de96983ac84cf102c0a2c3a507dd03d612b8267000a051413b840b20da03d43b68db505ae095413d9187069e179c26b8d751b7d135e1a7906d0eda0bc40dd84372632131213bc0f504ce00140a282d7144e5e540028e3504aa028c76a87f324022dac73f80a1197903d613d8267028a171c2df834f04aa03d420585e7230e135c652843681eb171c12a834f04ce00140a282d703b600843d1906d0816031c07a804528b208cc13b49cfa93e06342ac47a385ae1b6c3d192a925965a223d1c2d7144e0e34a7592cb29f91b6e95095c2883f12a44e74295a4a20f547e5414584f63a5c0a28267000a0a54952876d2f2a107c9d284c5085e35ecac2842503b60eb490387a32a89107ea738c1e852b095474b814504ce001401085bf0b8e399c82592ff052a266c10994fc852b0d341c68da5052a107cabd928d194a1b6c21793dd20d93a5e0a2826704aa412c97f921329f932f699e8a868db7289c2818da529d638d4a0495c30ad6574a0a2c27b071a099c0a2800505a20a2414680f10546008436d8db50eda045412a8cbd03e62a9470fc77d20ed32f64ad8e1f1a291b6e0a2800505a20a340788021022a09de2e3899b12b6084c12a8d14828b09ec133800505460e340a292a52f2a350412a93a5098a08540f994eb197a09da10ad4b52a1d051608a800505a203c401092db04aa3a5c36d8145048a266c10a8d149d2f0b446a094b70c5e3a5c2174ddba3da41da5d8d1b122492506952876d2c4e17b4a73462d9db60c9a058c0b1176905666da94b502b114160108ddb0759099e12b85051dfa099c3168005128242a413d8bb1240e46d25d8d2a5053e4e9467883a72825250677e82672f2a18b4002838d04aa2ec4133862d1dfa1414002827b2f2a4a941d6843709ca139c3d1954512811e8e1a6821d05de0bc413587a28a0b095c77e82672f2a18b4002838d04aa14145d8c9bd1762289c2e494eb03e53bf631680052d412ec63ec80a31c6a57745134acb869a27dc3498b94928312c4678462d800a099cbca862d128214d456580f129c23f4400783ad2fc6115a565c00520da095451396831df92506002826704aa095c13d82d101e225041448acb13d600fc963897d0e7e3452565d7950b620e3446392bf1c6a309cbde494184aa099c9528257000a3504900862d1e4a5e6422b462d84ce5e5400292a51b6a0e34316904b085212c44a091f725fe27de1d683f10715250629a950913ee41b4bcc8a2729d62502316c005071a0a8c31689eb09625e6412b8a338efa41e2316c49904ce5e5407f8005071a16c41f8825705a209f43168289118e4afc71a8acb14662d8c5d88a0e8c5b5e541d6838d0fc218b471a92489e4b46ac90084e9034e0fc49b096049e43384417a4f13a29244f434d914493ef41b43e089f69dfb028c71a4c1fa0da27de0518e35144d0d261a4827a8fab1d542f7426784ce00142e387650042095412b82d705a203c413d8c1f2c5658c408a8efd25b5099e00285c70eca008412a825704f60d3c3ea906d1192307c25e81a70bca09c410982668fab1d940108a271192307cb1881bf034a069c1f885e50dae4ae413887d51c6a39fcae993bf1e261d542b58a1b13ee5c341ac4f13814229945438a932dc62a2a5ccc4ad173128d61bc844c93fb58fcb1a8a35065a27f23c0c781144d3bdeb9a8ef69d7f499495682709d333afc74c8ab69e1f1d741ac97171022066cabb4f0b82a2026a77ec2131a292dae24d84a9151d252e5f08bb912962daa77bcbef17825b945e941a983525cf422d8aba9dcb352c6848a7714d6245453742178db6032410b85149367103c4d94ebf894612b46304e9fa356009a74cc4a1155d37f6b2d85c8983f1d944a796309467307c6098c31122a28ca565c9fb156a2b8448a8aca9463365418849f788c227dc51d832d146135de0088d770a0637f2734cb832756313a71bc34b053138ce37f909e9bf33ccc1c991069b7344149484db1885e35ec2124d9588d215c26c8caa9094630ea5ccc4a319712e5e8768b97173135fe37c86ff17a935eeb0984369ad3043c4a1904c9a1334244f64d1b93de28a45129525143d34265028a11141a4d6c5044497835a125a66ac71f26490a9e66a916520aa0a9c88b4ce196c62d6c2558a7899ab335415a82af21f9335681482a9207930b600781fe8d3f) (ReplayFast.packedGroup 6 0x4e5a245c48b07ae4352245c69d1fb502460058091057a122c13a8259298e045e1518e648123002c24586130a72180c30a8275086a02449e4806105aa09649ee853d2572279a048c48b00a6011430983ad103a18543018d23001614e41fe8435086e00840ed825905aa55f429e82e705ca06ec08b80912c4a4e0a29ec30910ce5072245c613001600841f986150c060b1c21a8d2300a6438c1d6881d0916359cb998df30781122e0298253057607ec245830921ee14f2245d64909151cd67bd83d31ee9107600f841d26e504a6a098128822f0d340dd915d024e045a2d4c4a70b511bce71b8dbe8d3b3b8c1138faa8cab10d425b96732afa1092327d01905ce48b2312cbdd08b62faa2ccc5992a51182e26484cd099e325a2ffc6410de517c632a89c6819f072406745a9893631822ccc9df09362f922b8c6c92b75122689c8afc88831e8c5dd4181a466060453d429397322b6456f84a115a9099ea0d8ae50952330a10ac4a7095a2a420c0c4a916b9056603889fc8017002c061c60d0009018625c96368017183403081592a82095412b800b01ea14cc33685c90b3e5e546da802104f6196c4ad85b1071a085480280bf11e606040d780c3064e432c46382cf21520a8210ac3f12a8219b4bca85330b9252d413d834f0c720a8c2d8838d00424f0410a82cf091212c42728b95108e19cc13391670ae21a7455142679a963b94bde80a11a1108560108115058a3c8490392c705d9056612a825700c2002c07a85330cda008413d865b12b65e541a78dfd042a1724a5a838d29fa0564a8793c11596307495f8aa52551085613d81130a1e0b3c10a82f104e109362df8e008017018412b866721a625ec30380210b0615f400582a3071a28ca005c5a1001652d20dfc97f0d7a15f45684181a2ce376a0acc3a711b501860c0806102b2095c30585c50bfe181ca128ffb0c4a5c1c04183fd2ab50566030818104aa0084ac992ed04f61bfc0ac84e9034e38144b5827082b301840c092ed04aa008470294fc80c3008422081810cbe09ec1a781810a66095c12a976d254a589ca5a859f09a206fc133815900c25184934864f2c2a028cb77947111b5056613381810ed205643b4872f04ce06fc0c085332c4e09ec1a7976d0b3e1344a5a92a504ae09541c680210932109ca7e88db2a1e156496f83a7008a0be4149859925524afc1268c2e8b33376c4f485a92d8d099e0c085332c4e09ec1a7976d0b3e1344a5a8255085a099c03094612c2a543cb77946f25fe0eb20dfc1810a66589c13d834f2eda167c26892a51b6a09542d880210b3206fc0c581590ed2586c1f884e924d2068c051898f1dee44920acc18b03b64a946da827b069e14cc12b82550042236c20594fd074e018c1b99265008a056499f41bf830214ccb13827b069e5db42cf94b504ae09541c681bf28c249a4b0a877d29fe028c83b41bf84f60604bb685332c4e0d3c2cf84d10b321da4397874b0302109c24c8533296a4a9413d834f0c72095c12a85b1004253f446d950f04d6156496f83a7008a0be414990450be206fc2708875102e1cd49549611264a1c7c00a966917811cd657f8af71db64d522ccc1810a6652d4216845684cf0604216976d0a66589c13d834f0b3e1344a5a92a504ae1da446d83a7052a16620c0c60d0302008413385bf0b8e1d840b2426784ce10dc0c08021254a1aec4e390d304ce36d413d82550e6a1da4a3784e928c2412c0d3969c8e6b060435d8583296a09ec1d2949284cf4a946da818104ae095401086bb2dba160c4e38d5d1a36099c9008c1f0fb213144d488cc84cf0a5c35d855f0e6a1aec869868928ea57ec13397869a371aec6ae8021254a271c2c196dd21a636d413d834f1a36480460f83270fb2131482581ad119a1da4795850a9a371aec2af94e720da3bf439ad6152a1e53fc25880a30e6a3f040508d1a9dfb434c35d86892f0e51d4133c1b504cd3b6e57a8b03065e2bda74fcab109362aba149c2931d3d2fce89e83d51f8d2b2e1d68bf325be36d4299842d15960b3c17896608b330e3460e424d849a4cf42cc4e058cae1be437f97a4975716fc3818e048be3288c0e48beb17762eacaed85f09d2f50d414b4b9989522e6266bc09519ad39fe0aa9352803b117c00e4a358eb64c72347c68f1469178e2f19220813316b404c434189b20d02127c76900c102fe05f824e9c07126407d4d7babce11c22c3c62b0b0d26e622f92cc884713ec21149299252529235bc6b722f5230619c88c091eb23d44dc498f8a66263a4c6c021131935d63b091f88de70ce43794d6196aa127c5ad4d3f8836487265ec2972a1241b260fcedb27b1249e1468e6705f6256c493429182de05cc0b88f80851f0a441474b6b801e541a4a0c1110216009a466c29d20c60a6a0b7d02f224a05bc7e0484784da59c23f9c0f12a125d7c14c42f99c220be2282c44b0371135e3b29630861b1d94259884681273584049979881eb00141868181022603d2186d6a10303001412b80f5197a0c343f99795069e09542828a2709ae4a946da80f5071a34fc36d894129ce23345b58155030235d4a7e418183025a4478d8d03043d2dae6da8b6b08ae53f4bcc8017043d2daea758c1e919b1b6c5139207119a2dac25c91c105ea4b1c9544b6ba40e03fc60f91c105ea4b1c92892bf16d6576a60fd6912551)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49ea70dd2750b8a3bf470d840c9dfb002c70dc5c5000a16fc2619777237a115a6bdd51d08ce565a6b8c0d31fda085a20ec715083a47224d0c1cb06b1238639788e08c6300846bd457b8af614b429785808af715ec261863123664704088810b1c36036c6b88017134216249258efc9c37130c70d865f0b0226a620089a928ed386e31884c32c6e4bdc0858111238246cc2bd858f0b12002c12c827b048250fc4d04983801632923b1c2532b711c0601089831c351bee38086fb11865b022bdc4c30af51c362e285808af717143b180210e1a26042bd8e5c829f06bc0a789a0a01301fc0fe4d1b9a361c42803c3cb204d400e0c481511f253fee2b496fe9feb0b2c1824f5b8ba23d6a2bcc579299d0ab686b905f055a42ea5c9c5d10ba62e4a6fdc30b2a020c02087c10f00891e9e3d392148bf713ec27b91d68b771d8c29786f90b7617ec6fd96c0812309e40484f318e663cc23c4c4650f1104c63e381309fbf0e749a84fdd8b6e55b27e8c3b126893f2e437819b268538fe30d80e31c7d3ee608f845f284533260e584610cf233224dcc0ad13713ebe08f845f2d3d3e8e3a785b728b93dd62e889cc9ebb072403984690eb25c7c9954367815a48c41b3878c9eb702b40e4966f2cfa20543ca883b2a2e034a7acd5b112253cd63ad932f21413b96772875b2acd3b965ac875516b50ae623381cd057204fa748c3a51d153826acc82f70c5614526cace5f2e0135ee4c18e169a8f434caca49a7934e4fb25f6c40326724d3220bce91082e351a5eec66d11dd0e8e22f83a29327160c4c94ad38a9e0e94704460f8d66183c2c74ad1896a4cb24cfc4b10832267c27487372ac126a62e2800492d70dfc229469d873a1a724a1c45f15a511567c88ac487df1c441f781af034e06d422a82208bc7178c36c469d871e3d62175c2eb043519560e180a102ed14f69c08b04880b089c803439596524b5c5ac43119f460e541d08f5c813726a47ad8f14812b593c561406580ca075413c827303163894a6693c90612025415d82e704b257a418f84e509861db204ac0650316130c03281d505aa07e43e9825303f60c24a6692bd2792008413982792a821db404a8f752a5a0eb46bd409582aa392cad082eb2bc5019613c802100ca0ffc184827301b2037404d82bb05120b8c17282e704b201140dc95e9012a0c7c772876d1286195204dc0dd04e6019418483f505aa094c04d870f2d720eb4a9689e5086a12dc5bc869c818b2c5c59f8aed2aea2d4204dc2d504a607e406e80d900ca0ffc0108437018a5f149f3809a818b10dc9f38f3480cb09cc18480c50576094c03289e504f231fc46d8ad122c1019613980c50576037406c825303f607e4184802107f236e4032830907f236e420281b92aba36541888d09090610da202c30907f236e401082e91c2210142aa87650a79101613c8d950622122c6b3896a818b0c24139802104f20b54b4c956304b2011414582e505ce036406e95e903720c7c04a934117ba2fb493085011f5e10143b680c50ca93ebe1fc940107052b46568919c9b2b1ffc6ca8f569f574d441148fa49f4f48145a54fa3a3020e5c7bc4f9f8ada33126dcd52d1b713d7e13c976a929709e47af97390936252a7cdc419052530ce3978c329f3307340e58bba9f2700844a04f91895a128455e410983aa0624084810f1e013dd6b2482fc9ec33fd41e6918292870dec4a14f5f84f2307413c9739267a5af45b24d9f87fe367a7adc397212d2aee561846115753ce62db96109287250caf84f35886a1cec1d64f3384f2599a798d04505f93cae3a0912b03753c961eb8f529e4311c49a881371ce13b7e76f83d71e6d3c7ea818576994b163ca6b85070a5a5a3ca86897f19493c069e3904c93cf2f2c2db8bc691b7236c4f391ae9d830e0caf28557063d25d64ba8a9f9d820cdc54f4d618afa59dc26a4b95873a2e5248dcd6114f1123678090ea812f025c246891a97571c145d54f118dae385a18fc095123616ac18f49e7a8e6236c4f34f0d9b4629b4561856b15811a862b486a08a0f141c27f858a80c707a4031802697db57c4772462d804218b20bccbed02f13c1eaeb95ac891b12341e24efd8042253ca7c4ef784da3c7a772d5b524c10e061c094129db73dec15a8f049d8358245544c1f9e0e0a941598f38842b085460f4b959e6654445ca82ad071e45e274fd0ab0796426a65dc3d319753996a8c8f169c6f2cd456c8c8a8907120c9754dfd91d6385a6f9c0a31e3936fe00b91da9a4734241fd82b31f49346e7608271230e5792684d1a91fb9195633682d50caa10da64bc6b12005307e54b84a917d52e565ca8f0c983b2ef499e8be697cb2cfcb728b5897bb0254a1b4b9989aa163a5cacf31055a3d7246dc8db2e46273a572c5692e19273ea3996e691b72b6446d89ce95b315bc2b58c8895a343bc8cf89e322252b2e8b08f4d044e433a519c0212b1e4a5c9fe8db50a29279eb91928a93bf2cdc2db8b3a93533c441d083951e19263e2db8b2c92d72cbc59b972b14d911766448ca908ba32fa46dc56d1915233626c84a91d3d085e0e581c9147d019619081af035a1f640fd80c9042e0192463cb590b6e2d72423d69125fd1e8e25c818a8d3b59641c54585a45a0b9cbb440918122161418546118c22397a30aca3d147e1274522455da16a439a29ec7090aba) (q (ReplayFast.packedGroup 6 0x4dc7ff47358e6a0f5c3e44873844e33ea3e4c2c704ae01443cdc13722c51cd602882c7026e3f5a163c79b058e014c326c3d71dc50b1e3cd80510576014c16482c70f920a8c29086eb13c638fc76e42c78f36014c12b82c9058e193439a8ed71e5d19363cd8053059219341eb8ef28c9b1e6c15d82a30c361484375887311361932439c79b00a6014441f83d707963b9c7148fbd08da47d4774479b8576014c12b805105923dec7a9906f1e5a41646fa88730dda1e6c7b9883f26a238a47de846d23ea3d9a837c2c904ae014c7bd805105763d4c15181071de1019613c858f00c941660b68ef09e5f1bac15d8df500a138fe019816d1c7d1f2602882bb05463bcc3e48f2ea09f184cb594fbd88f638a215dc2bb04ae014c76f8051026e0aec12b911507ae3ef2797c2531e5d3dbea298b3a9edb14c42a791e29e9b3d347b786eb1ed93af675e827a9b9f071404540479d12011c06d97c0820f05b401980e30c360c3c6e781068f93038c019816d0f92500c0834f7f80820164a4e4f7dae6e27d20f2c253204101460288f7d05920b1c71682bb0546095c829902b20b2186c34d839b24b600dc7c6405184ae3df416482c71c5a0aec15190532056186c0288f7f0d2e079498f8f049eff014472e43b38a6241ba0f2c39d2d2501461648091071a0b241638e2d1efa0aec815861b0546014434b80532d263c12028c2c71efa01447f08f0480a33df41638531259640742c4854f0a765e4c16482bb20560a8c824838d20820144716861b03ca414c29394a120ea206c40f90510ee21f0c445836d076619341ee904f0dda0efc23d90569efb0f5c16382c91c5a43bc15d8f7f13c6094c7be50ef858e3e0e1eb8f829fd70ba47f550ed8cbe37f2873cfab1ca942d601084c511d6197c0db8e169bbb547443688a908ce1d5c6ee867b2f565122808c465273d098e2e98262927f1d5449f450b85fe142a72ac3cb1ca93fbebe891f7053939567f785b1232121163e5888b0f9a0adc30c884525cd108e2848422897712ec72a485d8b4e21720dbc705036d346e0638d1a9c0b07a4702473d8e7a439a66bc73f2169035e1d3901080b7016c06b40c181825c4a10bc1cd042d333607c8cd68b87170c00240bf8bc202fa2bac0210ae9249e1a68ccc83db07b44934cc7a46e331a800c021200143ae8b8882e8b0f14bc2c3428f83da0a3a17cd59905f1111e0f48446835712640d547f580421fd24d1d78f134517b601085ec848b008412250cd869649a238bd0cd0e2d108e2888422925300bc49450e78c665c42871d7630e1d18de0108636a1c307aca3150d98a665992239c6c7093a11ca86bc3ff001542fe36b95b2a1770bfcbc450b983b2425625896f4882b10547d243e1815a052c1d886550f5a20d442c83e10e3e22d27e5cfcb2879417663584ab15650a464408b2d16060cdc53d416f852205bc7e4816d2065416e2bf94129997198c2c186ba809b0384665804c9f1f3e3c3ab875918793e3e645875f188135c60e893931ae138b67c78e2ca07314c47c2501187ca52127c7cf8f000a40e24c4d23d13113ece63e85b719013e3e3068e2d9c5a416a308c6110b4938b61eb8f8e9ae7012c6b994a89bf70dfcbbe45e38bc63b1a56bcad72d7d36ee95682f69aff17848084ce98ece1ae2655d12321e63cec85f912120ea44723e8c0db0fa249ac03f8be5801609623e8c255085a35f22ddc2531f65083611387d1041915c629985bb1afd0d4e2b883529297126c2508b5c90fb2c7c57c8b3b067234223f9c1530fe60c8242ec2692aa91e0e8f68f0920fe5ea482e45058a0a06ea29ac2790a6a544c5f2453584f242ea0dbd0950e0614d429681b7004209e42df81bf259514d601086fd0e0606dc277899b0b8e16fc3c1827907ea09cc277929f2b5246ea0dbc7030b8e00842df9095037e14d425b86fd097a036c13c825704e6095442e82d7021a0454a6d82d10aea06dc6d282a090bb16c413c94f52ef236941a68cbd12951e0e2e385bf00421c0c6fd90b910b914d684a802101b636ec43e85352d4206de2aa870300421bf425e80cb085216fc2e381b72d56556c7a0913f2f5243020dbc623036e3b1a29ad095004236ec43e8703098612f424c80db071a1e0c07f84290a6a3c6c2df85c727a2376caad92a12f92188c19b8119164e0ae45954783a12a00846dd887d0986036c13c80cb086a1e0c1a580af1c8a33a471694b9044e32ac9df47838b8e16fc21a80210e061bf425e85531336561c8719745204e5aa449b825b1e8244fc3c190c09b7709e4296854f1a8e4a9c6dd824c937700844dd47a78e821e9a867d7cd25f142ee5948b2716420734c0442eb8e6e1cbc27782eaa16b1cbc17386f29c63002c71850b188d23daa855c273001538c633086311c611c0638096f2a14701dc0e5875d0ada368284fc02111d542761188258a13744642265097854648a284ac2790009424e2cf84d0a117181cbdc508587ba10227dfc00b2d190e6687c80c31f7d0dbe28f82291bbe0e641b7506f8a9e47827dfd11b07ae3efa832d0631ef20e6c7b75063873a0e7c8cf4881a0c60cf4440506394ca0ce4535505f8d920cd49b55055871a10326e0cdc111a540f670d84c31af940a670d8580a04f5774655ccab2bc240e2811c3e5075940665d2943117714046369938ca01f424c8cc4efda692) (ReplayFast.packedGroup 6 0x433a2b8c0830ae1361e0418f309307020c4c14d698106426a6b1c0831b29042604181088f4f020c3d343ef81060fba6b0c0831e0132960418ca49a6b020c7954d1d81063582689c0831f8534360418ef6908f020c4234d0581064b8a64bc083192d2e660418b98849b020c12640938106024a681c0831ad133ee0418e3296e7020c5b94cf981064132614c08318510fa604183e88713020c1c44cf381064112677c0832ca5337604195a099b7020cab94cd9810658b266bc0831bc533460418e5e994f020cae64c01810653925fec0832d012f560418ec695a7020c7f9438781060e1a110c0830441278e0418e5a939f020c70049af8106340a06fc08301bd00be041802e8cbb020c32e45538106154a4ccc083135d17f604185fc9253020c49449598106329a499c0831801230e0418bd4916f020c4ac48a58106230a44dc08311491e8604187a08e83020c3a0473b81061cea07bc08301ed165604185948b27020c2c944d581061352269c08309a5134604184d0837b020c0de40ef810603ba0ddc083037506e604181b890e7509c20c950483d7020c0f5953c8fcb09f431c80ff05a91f8e04195a912b11f260418cd904a11eee0e493a08f532efc9048ae6825704ac6a0461b8c32186c7dd83cd22151616b588b3b094e2cd225dc9cf28e62c7a18cc279001503c607882bd19ae5e7c3dd84bb10ba014c12a86b10d2e409418c861707ce4d447d283fb1a46367218cc0832f3e12ec07882bd19ae1eec42e86b30f52539c8e2831905ca09ec06e8df08977020c35982bd09aa49f436b8083057a03c466b84bb24fa161479547bb8106180445b47a9810608fc134927c8f374fc48f6908c8cd7196433585148f0f48bc20547498d0e509a3a2d1f30cbe1b543688db08e6b0f9468b46fb8a6607a431596410a2a1be437f84ee8bf701442fd81fe8dd3181c1e3c0830e0a14bc1e342d585aa014416946bd8726487a293c5271f06410234fd63d07ce12cc203467b8106181465245278a4e40fc12b900d0b4a361c77d45a581b6166e005807e8a4f181c002902e882f09b49b443c7aae25e54b1390928767199cb2f434f83921ea4a11414d894605321a6d7bf20f508362a1820c858f3954859415b8106028c16392010e720c9c0ad915906461cc439f802117fa096407d853125ee5ad426283ff04f608cc4ad434b87565e5a163c23f048e5552154c0a31955097e9fa8dec812b358c04a40af8cf61a7a041c25f055202bc0618e631b5639141e380828553095c12f4283809200c428e8543073e3c7a12fc34b069e0a0c12f8e48850709646f78416815f02bc14182571c9102be0578dab0507097c1418037015e0d34a47830905461a5c35881350106372c66d839d24b6186430d87e484bf0d3412f4283815e0d3468e8d3504bf014418040af84be02bca48828319a1097e1a682c704be0b1c154949103fa0f5c1e683d51a1a33e468282c98b4255c2163c2a92922020c6778d13056622ac3e6877d10420e341c783d719e6422c76842a9815e0a0e111859b010508d637491e883cb1544afc416b8f421af20b3c75d25b1048e0949420805701241d0869b00561e1c439410781ca464a075c12301d601449778011001e4094298933302d6343477882531e5a3d4c1ea8f7302ce3dec76d8527020e3cdc7b18cd71d6e18443a4948b058e4bcc7b3416782d601449998ef107aa3dcc686816682d70144857825302d608d409190250f3604dc88a82a72342041c878416b824605ac0f287c882d70144977801119ae094c091823502d60144a4780eb25de00a4007813721b643c48b181e10092021c15a9193234e11c407286112916465211ac123026e3ff20f2c051215d05ae02893330a624bbc00680eb0246079409b8ea9222a33740b58cf683cb353440e82c682d71ac48d0412384a60144977800d204a048c80e93331e0a14c47c69021010e4da412d8ea92056410411a8cf70fc61ac44109053294238b20b3c6130765048e0289333204a4bbc008800f001a14c40f28f8d0462184c1638e7507aa2b4c82b85a5209103ae02892ef0052004481285312666157c1648d991e0a3e34820816702e605ac82b86fb019a094c3099021058e414c1d98e2d0ff2206c3b88123203a012474480eb1eda4122091d02500a20b2499985311f1a184c16392ef00523664820817320ae0ecc71687f910361fbc1299021001a5cbc75482d9050640aa075d0212082366c6cb92231b1610e40919051126606843dd889701d617cc13e830f0552587a1d9c53100a2079c35883b28df7409416481e5204a0b240288f8d208205cc82b93331e0a36640b192ef0022003c00686fb203a1cd48248ad31ce91cd611883930b4b366473a8eb70c2616948298ce70786522c19383e720a213546ec8da5053e40aa37dc05125de003429881e70aa2389c9b48cf704e609b42698ed487674bc43a297930df50b26164805126660ecc0b681371de10ece1648051266604dc7a942c99ffa05b48b142c7871a162c2a78d4c8577012c1c9921880a30a8c02882bb05920ecc29082c70e6a1bac09b8e3f13c6094c7da43b385921cd402882c70576095c15181371ffa041c4cc42c980a20b1c12b82c907661f2609b91a087670b1c02982c90f920e341ce9063076645e23e4c2c900a20aec16387350546148c07192c102da))) (q (ReplayFast.packedGroup 6 0x25e41bf8d688c470c6431184b90f97000c26584c919060f341eb87939d260f9439ace79071e3ae2311c2cd000612e4ba983d71b3639e426197530992132c2668ca3071a126400086390e421c6465c842723ee5df437880b3180a229c65b4319899e132c2648c9b0972101c26784c90996326c0aa82cd0f163fa418c840a859b0b34000842d0903000c1e683d51d0d0ea600183cd07ae002c74942cd87520b343c543b7933e1cbc1db42cd8752120400085330b421bfc21587350632181c01082cd0c4635a40d283e509d2101a166c003099a13241668c7b07aa067c76142cd84f2000c26784cd07ee4cb416647358002168437f853309961334bb680052b121be49708d3b118600841f383e521b22f5439a960d18f11cd6000866d099a1324a3c8081034623245eb8c031846254462946ff8a661bfc30485c8890300048e18ecd09021cd23c5c00307ae0f5476247358002133c26584cd099210b4215947923ee328c64a83f118f1120600091c300060e34216842b23ee1cd424046498996132465b8ad50142297413c9771196916360508a5c89e714bc2d08743296a1ab44aa86f90f410f262a886052d190ede396887287231e842c6438587ca016472742cd958e028452a4207899e132c2588abd18e20fe40508a4a8013000418c971480070e1468c80010996000c6a186491a9e0e4400482cd058a347c6988e8f294d00260018d4307920e443248d4f070a346400084cf099613343c58d1f294e206c412883f040e10442098d3109e600247668793076e51e48fb8d4907ca3252001c7cb0ee2206c41487791aaa0e3c1c28d190002132c266842b1a9e104420984ed00060d8a3e5c3851a320dc47638d252976334a3c5c3851a3249ac00043919aaa0e6c1ce8d5f0722334a324c3851a3210ac00043c9870a34641d4c42d00010e161d48d490c92356c1c283d31ac90e163c583a91a9216841e4881b107e4fa46a78d55073602cc6a1813707ca5f8c66983bf002e0e9c20c838487930ea46a486491ab600ec1e98d651aaa0f243c5cd5f0c0a001469b47438b4215c40464649807600042138d4f1aaa4fa43bc881f0792357c3748d650a464a8c1b1864919a50f261cd8ff0875300ec00083cb1aca0f246ad86e9084e357c6a78d550736147498a93e887235e146a483cb075235920fac391016702cc0fa460b9cd613940dd408f8b3e1342000c0010c16023c6b283d31ab506561c6839d071e342c67a83e50a9e120c06f40018c1635ac0008d19007635540ca8d5f026e3f8466940018c160004ba64649871e5e146a140018c1635ac20780012e8e1de440f8d5529424c7c669460b87ae182a1b8c4cf099a0dc2305c60b011e35ac01b8eb9032a0f347658e930e8639e4bc286491a1e3a941ce97488e87023c6b5838f0ff2206c3b88ec7263e343a324c4cf09965e142a783e51a1e0e0c1ce841918e1182e04783d7006e182c73c8eb9071a023c6b581950ff23b2c40d83ab0ee23b1c687460b811e0e9430583d71d95182e6b58037011e0654294c3d71d7100061c684cf099a353cba49747000200c44208cd3104e0e9c1b58d42895f10643054195899a13240ca448187aa0fbe757838f1ce50cd63a19444833f0e6c757419d97aa178c24086d908fa156c1f7408f84ae023a059d203016506561cd8dc90ff1023e675800b1ad609540ca8d2b2eaa34f430682b319ca10246aa87c5104a1df4047838f1a920f946a14195832a18340028e2e832b35ac67584af001621940ca819d0c1a1024206800505ae067c1e68e38833f139427382b30b42339c1f28183033e26946c0419f899613340b68a8d133e2a3a0cecd6b095e002c43283cd0566132c306840d000a363c7428d67097e0b5c0b68a8e832b22ac3e2883f032a5d1cba5419581fe095445587c50f96222c3e6882110860acc01a8529032a06740cf877d29420e6c23488a10c9213cc6d68087251e0cd409d93cf0f1536b6005867b1c19219630680051b5921162948844895f35ac6e28dff095e21940b983c91a9137fe6ad83cd1d0d37160058d6b0c1a102400283e51bfe37145d88e730efa0e3c7574dff895e21940b997551a860acc3be838f1aa912be257886587aa34f2257c4cb09921bb425788650f9e33941ea8d1e99cb0acc6724ceb84ae09e40028d6b019609546758dff1b5a34dc7178e43010e14a4159967a99d736b413c85b1099e13247698ca501b6391c675839f04522cd41fc8b2e9da709e439384cf032a13241ff83f5193a59f46244ed18ed2274a727c4071cd613941c34d6b9ad63b4c3068e4e8eef4fa407287769c9f00147274ec7899e1334025839306d535ae1eb8d6a9a770fd400543ef9a760fba754c0730f764e6409e4e8b9db20f5c78b4e898e6633ca73ace552a7d398e1eb908099ff234cad78cfe9cbf073cb744e5b9eae1a761cd869c9c9300bc1c24e4580e60724436886f0f4a474c0a1819b0f7538fe31c974e99d31a643418ce89c6700bc745453f8a7e0b82700c74f26ed37d619893f28b6716ccaa94df184c6497c0b34de38ad6237a2b8c0210ae137662348aba9b973e1c3794dab871a163a6cec1050a4d3666595972316b52476306840904aa5882481c90307ae2472041c0831fd50196041806482d7020c0b54d97810653422f1c0830bc5141604185048c23020c3084d958106) (q (ReplayFast.packedGroup 6 0x95486b85b104ae036403e96dd0d764f642af83a51aba3c2c05893c9231e5c0c9fc40b1893233e40958cf320da30747cc9739267a02c2095c12b20cd01f6005825700c6001413983f5078e10b406d80cb071a4f24213956b075a09dc956878280c7002c002903d01b609cc0ea80cb071a05fc97686e9085a01f495e8257008a09dc1d680630f0505fe86b8005001640f41fa82731b6a075424c8257254e05fc7128183052e0b5c0aa8a2727b638d499e866482ff075406d80cb071a05fc13b8d050f051c1e02892ee8d4b33bc10f444d88a211340968e90890b11f4242844d005e3a42351c0ab01aa4c849d54649848609ea2d2c7070c9240dc2d28ef90e321814351900b20620e741e386a48e3340d428e8f810c9240dc2d28ef9118a208c3e78257201608a4a58465781964212001c0030cae4a92383cf8107aa40ca352c2970ef91a8e12b90370c930f5c7c046478d4e33440044037806e00c401e8ed88aaf481c1c585571b7513d627a86468c470754801818a8c13386c9224367823e072403983668bfb13dc27c89928bc711a457245c18eb211a4bce45bd8c0e002c001454bb01229ba07ac4d701ea103228bcfdf08e10f9e2a582790b7a5a341f384710e6209e439c83a90a965a346e385172d66036c7d283fb26a2348c01e81f70f9a2084a5045bd84f209cc783458d894e2d422b8caf916760ce458f452984f24022279c42f116e36c2276c7591cbd133ea0286a4899b0e741cd8f76899739647f183971ddd13262e08706895f426478d4497aa421a8a240d007205511ee2568f68826707443ab807108ce59d4a1e8be30e52066c0cb813286634efc23d8a6b06622c3a23dc3371159104e15f94ca88231d949dd43ef81b60eb406e80d907ea00bcbc581b887933c6c3c143a98a5e1e842c5438fa3aa519a1c2c30b20790dfe0558d7086e3096c009895a86d757bc22d846718ad00060008d8c86d30004bda4335800251fa18cc00117e10b360008798840f00043de41a1800206820fac0010efd067e00087b8833b00043954195800221e20b9c9af043d035e70a94f8816732ec807408fa8fa265403d40098a5e229428a40078ae21be42684003804225cc00185010a9a36d437f86f90375000e4b9852f2e4e023c28a400180060b3400481950002001c6c793e903ea210475a88271d8e0dc41eb8d011bd63ae41d583c8800f00040048195000600dc26784cb099a0e3c05984130822001c2768e0b06d502ce0048195071e000c01b84cf099a21043bc8827103e227c1b44001801206540008173084e0b346c48e9d026e07d41c78cfd1d460eac0cf4009801202cc1f281731cd613942738483005e0e1c2a98d9f0016000c294800901660f940b98e6b09ca139c241802f070e154c6cf800b059a000c0ce800901660f940b98e6b09ca139c241802f070e154c6cf800b01ae000c09b83d71a1d065673781950012000c0cf83ff00160f5c73c419f801205cc2728003245e081a0cac0b3071a05cc00484e7073606541c28e77000600041eb86e91cf106761eb8d9a82e7000c166817307aa364a0b9c17300120ffc25741738166002400081730f16168437f819d1d8607d473983e51a2e267c9b0419d87aa000a0b9c0b300021e2c303802109e502ce240800301660f341eb8e930012000486b84bf0dd2125c10340b380060f34742400989961324004819f1906000c1ea819d02e602ca0cfc4cb09920c640048ad5099e326c00183f50b19067626584c9099e002464d83e5099a328c18c800300020e341f784272efa19243a187ca82e7002418c80011d9e1202059c4cb0992133c00487cb193500260cf81730632000c00084cd09920f341eb80a1001209e4010837f14b20fcc0ce879314990026001819f01420f5c18c82cd00021334264800900420dfc52c840d071a002c1b983a91b3639e41dc80b31d9614bc19a40098006067c1eb8173059a11ec20380db0bc600246cd8d0f026e3ae2004c0010a66002223dc003033e0f5c26684c907ea16f42f1847b18f5178e00183cd059a36140b68e5688f713244d88173059a000423d83b907ca55c473c8d9b1ad202cc2978eca8b7b000c1eb8173000216f41dc83e52ae21cd22dec00307ae0f340008e930dd23a1424bc39b1d19067e0b983190006000439384cf099a13245678ac9121a0f5c0cf89f904f20fd456d8abf084e500454d8d6f15ba198cbbe956b1bf60f9424b419f8006132418c83d7099e2b2448584cd159e05cc1668037019602740cf840d07520e34005837308f6366c7528e790eee02cc0258ecb0756343a0cfc00307ae0f3418c84c9121a133c56484cd159e05cc00083f3157e1e4c0cec5dd0a66182430285bd033905ce18c8003099205cc13c837f07e617f42f1819f157d17f6001831904f20dfc1f984c9149a067e1ea878b033e181476145e38142000a1bfc4cf09922b240508a5682e70c6400084cd099217f41bf83f502e62b3c48684810f160ee41f384f30a661bfcbb68e050bc505ce0b9800307aa39822fec40d095f002c3c54173859a000c0b681731b250dfe16684af08610c66166818b0632188c69d80010c461c1429985b109320c6400186390e4e1c842658719099212e46418cb9079a109c37888bd11260dfc65a94b50bde0e6c742437f8992132c2668ca313aa000429985fd0b7a) (ReplayFast.packedGroup 6 0x3061f8860a804f47ac2a8805f043e0bcc935936904ea40e429892cb28ea07a40768043004e3a8470882731f7e0bbc13686b91afa102c1d280c1077a262c2148c32822f47ac02f9369022e0a8c0f38f950aa209cc13a8fbf1cc5079e02f936904da09942a8821f05de0bcc8f581a5035a07a4298825725ee0ca467b84d303060626051916e822f154402f821f05de4da48f581b5034a07a413681170a5e09cc13a8cf70b161ab43238145031210b4b7a840a8313169415582b121e5045e8f5855100be087c17781ef20d902d61db83f121ae136421c838d022e0dec1bc81e703121a5cb7a87690cce194c0108427085a0b1c1d38e9123ee3fbc1278d130fc20d7c1828e7b01690c16b26846b060a214c41f848106c6528c77f435fac9a0d7c9da8ba686bf149c182c03b10a906260c4830506be10ac293435f860a06241af842d0a4d0d8e018836286bf47dc2188ff521ae30840c481e7022e10841db83f1071a5b7c9759645077e3a0c2828e7d03721394151844908620b2c70f4305822e0edc1f880ff060a5b7c97596451d0614140dc84e5089210c2182c11706f60fc474883a703ce435c1c6830506be04dc7e78fe686bf4aa48f68e9e860b062486b835f084e5602163ce6b25d659147418504816b0b1c3be80b5026e3992163c3050efa133c16384051de90d8e42b881f06c50c164748b8c8313062429a830a831306248fb842721ae35f20c4c1170042079c1bd8305097e48bc3978189035a05440a98451128252dc167844a860b00840f3811706f20dec21090d7060a10b421591c309d21cbc3968451035a0c94051866f0cb65dd48654305822e00840f38379076e0fc486b84470c52109c22484e90e5a1cc4225866f059e561ca5b83050a2a4ff2225d0d708a9111e08b83a706f600840f3842108621394227873f088e06bc22580451ad9145633782cf0a2a56dc2d7444b9852154a223c117089e112c1db81b91d06111a2a9c2cf0145113e21884e507e20edc653844683cf0ffc21083b707e2079c227927f1cfa55ec1df8309088d113e0f39489076e0fc486b96f50ed21a1c2168ca71e41111e86b9548860b225497583c12c8a5f3c0dc41e780a2045c1bc81e70a6e196c28a904307fa0edc86b87e1060a3a0caa4430584a623cc13d411787fa0ffc227812d0aa61a3cbbe81172f82111a08bc55307fa0edc1f8811707821a3cbbe83ff2a9a27ac1d64117860a435c08b43058aa65df4a098421076e0fc473e83bf21ae0c14aa44553884e5bd4a0990d7061235f2227c44f08a6109c69c45358cce196c33790d700a20afc184910513ca438412c4447aa9a0eb2210c421088d11561828d7c8843108486b8670884323240d292b9004249d486b904b084223240d292b9004212f43b2927507e2435c6fb92c308a630347488538888f23240d292b90042435caae84218cd2253c20843b789620eda20dc87b0f410f263b088ee878f1d643a98cc486fb37644a18aba858b01dcba1427784ea28520f0c94b0b1a2d5a0bfc17f094611520bfcf91190d02c615882b31c5901f60f0940680573d2c1854005805602c4002807d1b6a018c855827702fe1a24ad282c50d7614b4a5a8456848b5bec5be417f84ee01f412b802b016200146da978f254a0454122817e84ef00ac05880632ca10916005825501b625ec3338273074a43fcbfc821b0ae905fe3338d408163095c0158005001601f46da92a504aa036c03190d7071a02c40bf86bb2eda091414982152eb2480421580a32452588a122d25105223d3a0bfc06300fa4a946da8005005602c4bc7825521ae0e9440189730b3e13440bf8123085d05fe31b906d0146085489240b18016036c1c681d504e646cc88491c12f0e086c058834b0c4502c606583c880570014005807d254a036c03190d70b6200ac97680b104ae42ac06e817f2eee44240aa906d0b32494436d417fabb209148308cbd2f1205fa122ca27042a3c4a058c07d2f2900ae03e979504ae001403e800b04aa036c03190d70056494495492bf2c6e2a9490082928057002c06c90ab000a036c86b807d0eda36d495282551a76018c1c68a69005614ccbb6859f12b258dc9198f4f1a961f649e08a33058a086c34a81ad008a5c24122402b8b620b5c0898a69019648cc01597f92f12352caad85348057086c89e8f4322923f248a2802b218501f6002807d004216fc0058063016210da03ec02121ae16fc69d806304ee157c1be90ab08561004a3b8bf3078e26dc03e43c7972e0dac38d953686fb16fc005842f016302c41be427784ae00840318bf304ee002c06d85c70b7e36541d68d3b00c6435c1e3955b0842106c1b896a884ef002c06d90ab04ed1086aad84471a7d0f1e67d842e82ff2e5c1b589712a6d02c606d86ff0df202c203ec3bf08ad018e00581b702fe0014031800b07ea126486b838d0b621314952978f1b6a10b42148257078e14b46ae86d908424e1caec85531c3e09cc03e4553854621221e3c0cb01b60eb41fa83c682ff001400583f502fe1ba4213825701b60eb406583c7871a40b41e4417f8016435c03183f5000a576412a8499071a16c412b90ab052e05fc262920100fa387a0bfc1b7001504ae4cd85c71a8e09346d240b18f42154c1d6407dabfa2a8c4b694e90abe1aec74a406380c6002c002903d2f1e4a9413981d507ea)))) (q (q (ReplayFast.packedGroup 6 0x10642498e5307ea38aa2a5ca6d14ee16c40e6845b07ea152a35ec6bd001629b235ec4d920a91a7e6d185f314ed1a5653883b714e51a465ab83b7169d1a3659a9761076e2cca2edd3ed2a764d7a2c9c5930dae1afc2ed8d748d171a2433382ff28e919960e384670cc9132634284c88323213c3ca844303360644069466f9f3e324a334c4ad27da0cec99446658612009a330d7931a59196e513960f144e30d46364629ac3a18a232bc25305ad194e67882d48417082c170464d81860962314cbbd065e2eb2311c1d303a2290a305d455004d180625e90d723e517f636f8dd6800b09e400244ff89fe17f2099c56b02650d9e22f83668bff1d54aa74283844e0a0a041c1ad010505ae342816a829f06b40a745a7804243b204bccd1012d108e3458422878f1d741e343c98cbe0f22031c60500c514d61ff83e68a2714c49654481839657fa23cc60110b911762df8d7e826b014409a404d810a0132098c13103750f860e58f0e81930a2406442dda07630a20a8c4a307c1053e0a8814e82130424a66425dab9211720dfcccb037d071e16e847904ba2cac0e38b5b03962d7c5b183f11eea2d0a23cc25d038e2d6c1ff81c716b649d453c84791656097400583370ce2289a23ccb2b038e2d6c93a825d05ba2d7c2408a0f184e5ec41f88b4284bb11e429a81c716b611e493a8a790eca2cac19b832d144e2c6c36b94c504ba11e616e81c716b6144c23c97d3097e071c5ad81d7252916569d396a68a6b2cac16e8b5f038e2d6c93a8a7926ae20543ca8481141e45448524481838e4fac5ad447996722cac16e8b5f0eba071c5ad8b630a26072c1ab8813112616dcb5385f30ba212045a183f9141d0b7659581c716b60b7453c927516c609d45788279141e02ac1fe915110fd0b760e38b5b07fa2cac16e8b4304f2283c0b18c27038e2d6c3b58b3904ea2bc49d7878d106a11e49e58b4d133e2d5216ec1c707ee2d6a12ec1c7097a2d6a0e3c53509b2071c6708b6314f2063c59541c78a6a13642d38b2b038e4e9448d933c838f165413d8b2b0a6a29e40e39307144d071e59585950a6a29e40e384d90b4e331c40a88710f122ce4406925d04e62bc42ff827315e220443fd881516560d0c118929725925ae40a3827d16160b7408e825c8bff4f0c1fa8b428b5b571cb5c86910d1a23d22d3cb1b165614d453c832d122d165629a8a7904f2283c595875f0b2a2c6c196893c8b2b2cac3af85c504f2283c29a8a79091e1b5c33692fb144e12dc19b8b55029646322c6c4a72bed15d681e8e1b0986154eb6c830a8a6b13645958d9917b64cf45b1849b16aa4d3caad45158ea253da09fc86d10d61e943d7813f032e05da289cb5f16c62cac53c850586760714267c4ad0b6e4e9c9bd4481890251cc93a8f6f073601cc43f819b069d12062b48b5b1a8a51ca235ca0d00e62cda162c2c52e822be222ac15509325dda227c5952939112e0a98289119501b603680a9265511260898e24888f09e41fe807e870f044c16a402f87ca101c2418e6b09ce13940178386886316dc700412182424c0220bc25917ca4b3a049c093080b38a412c43bd8b4e16ac26a43938ca607aa1c8c1e513390dee58f8af9167617fc59c437981460dbe11f825886c71d9ca6e404f8b4a013c01c8f9486bf1a2414485132b8a09cc0f29286865350ac11f951e860b23543b086610e6e15344c642f998fe009a179c3bf1b7e0f02169c4651c8a550a163c3a108e1097612e81a0855747942d683e8851b592417c424d8c1a240a102cf1b29c507ce01e8e20836f19347a9412ba5a23cea08bc5f32532429207ac28d05a903b607a81b7097a009c07a903d01da045c0108bab0b8e16fc3828fa118fe02545b98de7066e38d49838c8a81eb045c0108bab02561bf438280f482571bf438292ba822f181c38186fd0f420084382812a81db1c0c37e838d01da045c2968390822f03b41c680272262171c2df80210e061bf425e840707d62f5463f40ed80422eac38186fd0f4214b4010870521a6093206bc72f0e6e1cfc9ec893280bf197c06b402780be3d0406d920d0c1a009c0f9920b22823f1c5f983cd226a12f4a5a4027881a009c906405f80ce3f1c90680ed00be002a076c117227e483430381f31f0a430403380ed2d1241ec29587e70f8a1dc4845912d07261af432b8c9881db482c07641e9815a047c18c4117a41a095c08b41e78c1a001208bd07b022e43040138ddf0f8a1dc490d91351d5a44b43cf836f19be386208bc39f00920804905914104ae009c83d820501962472013c0270015017e7a08279022e0e3402f411783e609e49068bf3079a44d401385a1296a1a7c65295711c361c0c37e913f0d7600848918bd51f0e3c3425d8bff02da56ac12f40ed84ae450202fc1f307260e7c8969071227d009e13c8005241900268f580090aa2017c10f82f3058e51d401382ef05a6079c9b4827304ea3a8408b81a5035a07a4206838d0b0603b45718329129a4af415540ed804e03b2163c0270012154402f821f024e04bc9b482751b4a3e748f5805f022e4da413a8551043e04bc177802700120b4c2af89372811002602f972f00be105c297805f00121ab467b400985e606ec2a881e9001216ac66880271c2203b60768fe100890aae0518e1e81db07e40f3402780be3a84013855126d209cc13a8fbf04b1) (q (ReplayFast.packedGroup 6 0x2cdc5ac84652e462d6231ec1cb102e0d6491b875316b21edc5b045fb8396422404545c5a4ba427413045118d06144427d85032b22134c66b8e511c625a3a0d9cb3b162229b40d98b1e8423003400b821112f9152e64688ff188513262e8875b28311206029914e8707182c35d81c681bf09e400297b904e60d941c18b2915de072c26483f903b215fc5a08b09016e4e2441e881706d2051c72480df049e36d40e38e1b17be5adc24044c984f20e0c5ac845588ca009a1c1c2730b621154573838320222c9a1c1c00507f20e0c2bf8b0488ab16c41398454870709e400297b90b620fe45758d6f038e093c3b483830d6e226c37c8db488ab072c22a83f915d659f222acd45039625c457644339a820a6a218c52d1311105e13c952687bf154413d8265082d0f3e35d8a2686f701442fd800d1aed0d3e25689c48633607485242cd87620f7a0d5c66d09ad064638480ed0e1505c6343959c819f070c05084308003000406784991c365b64b6d8384819f000406784992c6d033e0c88171094e122424c8001019e06ac593875314165bb440a8795107609d457693af10320f3c9d58b3f00e60fcc59a41ab964e1d4c50581cf125e231c5ac963715fa1224b7696a710261c7c2e685cf1126230489b85f30c7a190c82a8de8832305c425080cf000251c40c88193164a0edc04081c7164611840d0c30b004d064ea3881c70e9a06840d581cb032603fc1668a0913fe0edc3208ce2859b072c2db9471038e3d747ad967d0e3e23041bd83f115f5064ea3881ab038e061c5048f5d1eb6064a0d5c1c7141a2d4c57f83b7169654c4a1c41a1822606840c38b528343044c0d08187141106867ad9471038e3d74040819396660fc459e4191921200020b8c0cf000228440b88b2d03222ebc5b04191a8e2071c7ae8f5b167606061f88b4482e300040f08499019e28445ae8b2d02e22d840c8818116ba491c232846728022cec0e38301124106465ae81130322491c2338419038e199c2194191942206060e8875f263505c65ae8b2d142229a446e8b2d16ba491c23284190d0e2cecace81699eb62d12067c0cf03c2115400040cf84f200041ff9471038e033c5b08b2d16763dbc09240cf800251c40e3849907fe09e42508169019e0c645994169a8e2071c1ff8279019e2ccc5a98b25024b11a4b7f40cf82aa5dda040c113030d002e07f8186800300040c0800b04f20ffc04084a1095a29cc34a8a7714d629b485c845f1b465bfc0e340818002060400583ff04f229ec5b08b2d09461d740e08b570d2242e40e3867908c23dbca9581711785002e000808114f612840058a728103000425684a316ae002e0008181001629ac4f681cf08da1a540408a772cde3d6c4088a6f0f4a0fc47dc8a6c810311b434a89ed07fa0fdc5369153137229ba00ecf5d1eb629b41f88a6e801700040c084ad142202840058291165a11b43488a11019e2d1400e97b116760ff45b0400b800212b450880a103022cb4508846d0d22126400581250102052458e93592402033c8f24125942202b45a280cf823e2cb450883f107ee2cec5b0845f069d020608f8343038606840fa82cd102a1e343d6884b090205d40e380ff0cce1a2c21980cf161a103c09b81248017070c6a58169274a5da44e18af304fa064c58640018932152c0d5819124721b540408a0b1e522c9c005968702d20cdc43093a52ed22bf40e38aed04fa0a240558001160d002e593808114160284794890516b24df49ab8199102a1ed43ca8175214a04140398afd166a19b4005870e8103070436a84c910c209542d8827916b22c9c3ae81c70102057c34f968706ae204440988a9112634ec59a94e30ad2517a040cb2701024a5c2e296872b95132659381c10792071c26483f50d3e020499d85c523ca214494b88172d0e120234fcb3f04f22d64593875d02be5a1c1ab8811102a212c41d85c51ca60ebc9d5827315d91716207841928ca2d22264c1c704f22d645938b3529c63fea0c8d3eb03210d6e13c8fa716510c662b48b52832312640d584a3063217141db854b09921b9434f86db166e280c4928b310eba028408f86bd038e1a34b37867910723324b7f8dc11cbe097c40a856500de01a4053810103221dbc1ad46db83560c6424c84a30b8a1af40e384690eca009c18580c317b91af636a88608d3f1b544308b1f076e2c8c5008073165258a40e384bb0eaa407a264c5c50daa00843b28d330346569c34f865f0992266234fc1c70d3e009c234868c8d3f0c2c06192168b8b28240508a09166617141fb8b53164a01cc6e045c594122ccc0398021167a1024056801d019e2d1c8e98813164a171424081c70cbe3b445fa97508b8b0cb458a85c527a50c66251860103820ff421083ff16a62c945a383f114120d0c08f8b3d014202b4bd881690631180686b89108357152c53a81ab27d6071c3008a6d13da3d74535460187fa0ffc1f88a7714d627b47ad8a6e8357152c53a88f7035629b447586008357152c53a84992dea069453587b713da197c47b838d00e601fc34f8a712e9e1a1cb8195a321a226644a789811a5e29dc0d58dc08d3f10e43a2865f1351152e24c84d9095249cc36a854b23e65f240e692fb14ee555c43a88172cde29aa2a5c5c50b62073436a8a770d7a152c232955710c221bc449869e8a971b54536854b14e2) (ReplayFast.packedGroup 6 0x3e1417d8127133a4c7ca6b86ad0752004c2c391fd0dae0c6c13d807f24d6095c0ff8e25001e0f14684851700f501fe001825880271a9c165852f00fe05140098f85133a0bec0da8271047e0b220a2c37104da496208cc0c70289004e03f857d02320aa40f3825b002614bc31581eb138e0dc412c85fd05863e22154c2cb03ce15f408c852f0d4e096c009841305ee5e1c136865d1c2218dc12c81f900864f240d9c0a31a11046612d80130d4e1ab4165852f0c8e33441368e0880ff096c00982cb036601fc87f811880ff3f8403f41198232134203fc1b304e601fc154826d0cba2f92154c1b3059614bc353825b002615f420982730d5a199c1c98991023252b48c388f3004e17940d381b50b123afc2f8854d130e0aa22f8c42709d2102a2c4c3a52e0506ce29782731f0a06cc13f84088593199c2c341b385961ab403f86a728ee0b2c013931f059214bc2c5854f04e63e1420d81b30a9b04dc2d241b381fe3c9c2068ad113e258bc00081b289a70004b58407f84a609cc03f926b0596169401381370bc901fe12d801300fe34a4a44804121525a6c2f844138ca20dc426942cb8d6218042098eeb01860b2c1fa96fc8597184c85782cb057e0084358852f25961624aca854d00a60c2413d8661036a09c412080452e15104e30984128c03014418544138c0a104c29786b125963bac30080c3215e577caa680510cda15341fa82590612014c06191e5008a0ffc3fa8aa51a11181629786b12596014c01090af04f6577c184954d2b2a014415f946b036a09c412080451299180685782cb2792008415f86b10a5e184c33083088bf7174492a93628bef02b46b84413882627822f2c2c903ce3ac2164c0031e8e0f4c1e58f4305923cfa2f0c02f1e4d0b261648eb08b870f5c77042c98c0a0b22247cf472396431a1efc937004d079629681e50a6213e41ef9369002e094412c43df8a6214b46d941e58aa2016c36b852d09f235d4247858f0b86238429883df04b20fd413980dd23ca20bc62281e5061617561518e068b87154429686d709f235d42478daa8aeb140c28484fb139e22ba2a0d0ff250d13f6012889728b90676254942e809717eca8a804b0339130e207931288df567c938446d83960cec2ed817b07a211b21a1c0a10cd10c0e389871f0bed06763a983432e3a556466486790a360c0c2a0863b11061dd43b887c309fa22142ea819c88db176cb21846f23f511262248f5488d702ac43f44499ab236ba210ce671a6a447a1cacb270a1a2bb21adc08915ce298c57590dc80bf0cf46ce40078ec2017cb46968f0d0a001c35c405f80422eac02f43139c365b6a166c65f0e1909fe11f918683d3117c09e41938a3215da0c2c56d100904fe0f3870081774cf453a40b9835e4ef2001c6070005022605c808916b204fc05d8664827f02e40e3808916b2119c0d040bb8172071c594808916b2119c05d8b61027e2c644e18b53093a0e5209fc32f2a1504662f090d30bca264205cc0bb16c202e4506808916b2074428a8875102e046453b93ed16510466594808916b202ec5b08119260a2bfc0c2813f16a5061608984b92ca104660448118827f11b459480b9141a02245ac81d101762d8428a8875102e21a441a813f15fe044c9e481932ece0614b8141938cce194a09fc0bb28762d8205dc089017204fc05d89bb081904fe04480bb0cbe02e4010813f1bfa103209fc9831756170c2df93088177022405c840d011202e40e38b5901762bfca918b09141a119c9408869106a04fc5a594012826527c5a9818586ca0b345a0413f817602e4506808916b2071c77281d11a0e1874bbf8639205102ee05c8a0d01122d640e38467250200040e882a30176014408c838d280a429c26184b714ee2d4c0508d270d2204fa08cc0b9081902ee0448b59038e119c0134089800202e45068119011211ac59480bb14ee49d4a38922f16c20f1c39683f103262d047ac8aef2c8e2c649c8953b11ad02ee08c80b9011211ac5948343141a072405d80a10c0210841f88b5316962d040a581e8823312fc25e8118811302e4506808900fe2ca40c28a7724ea51c41e383f112762d020c2c0b900fe435c50680bb014210847fc87452a61046605d8a76811302e4506808914ee0284776408981123d0a05dcb61023202ec5a94119817228340508b2902f62d8205dc0b91652283405d8b19274a09ea05dc0a113b902e659480b914ee02ec31e83ff038e2cdc34a835b27d60edc5b08b53136647da05cc001017212fc5ac8575072902e6000811901722c240ea91b7163258dc8e68aff06020a6413f90f4823349d405dcb590aea5c8a05ccb610ea6072c2248b19065e008434f8357101a200440887a50d920754b1b8aff04e602e405d80ff237e2d4c8f780012dc102ee58c80bb0372051c189827d023227445a589392dad046631e89e52a6102ee08c812f1bda18f4a9840b983aa06bc05c80bb1282061234fcb61065e126425f8b59256615d62338574889311242bac63d038d112634b84490aea2d82224c4490d2e2bfc32083392876204440788a9113a000476492931eca2d6423483ff0d191a5618481c7166e11a40134691aefe03fc594805114ee5a2c19d830916c219b4ab1463d8c7a0ffc5ac864380024cf231ec64307f22d0431e88630ed251c499890b914ee2d8447d8b528c87))) (q (ReplayFast.packedGroup 6 0x42416a83a50696194c10d82f10e290aae08994cd0316036c04682790556030c00280ed2a1a095c24294f1257e199ca7191568557044c9e4818b03aa3424155830f22dd141ea638d08829f46142db9162821309e4a6b80db021e075413981090f92053cb59968d04b10c3e028864c81d30c3c074448f84b23c8c6f790e6821f07e4087448581865a82226c27900ee30fa21ec60b04e62e4caaf4245848a312221dc2791962116c66043ff84f2119c46343f9996632b21aac08d04f24cf45ce8c9d1982072c1aa93aa87434cf488041a9811a462c04681a908910e2685695c0835302344b7875317b609e4aec81a906b20e24256833b102216543d28c891f5e32a21c4c08d04f216dc9b8904719110c76046827904b209cc46d94c712c10c6e04485b7118e4cf45964287896204c20ecc5690ada071a09cc469038d023614380db0272023417b831b0742076218dc39b1e890a1e09c802683b304e406d808d05ee0c6c7a2408d811a16c413983ff0272036c13c82c309ca03b46da82572d1a0a1c2cf81d90442457cb5141d98272009c161808d01da0c7413c825709ca0a1c4ac81d920f20a1497641d987fe023413c8db52d1a095409c827307f2036c35d81d91e364afc10d82f105a2023a143c08d04e60ffc09c82c301da09e46da968d04ae5e3c1fc802701b6562c0ec84af050d0c76046813907f24d8425882c2850f0a1c6208c8f18ea1434649428788c231bc5c38c3918fa175c6f141d983b2136413c81c701122c7c5978ae9050e1d540e580b71eea17ec4648f6e8443586c344800328e90236110808d09ca04e40ec83f92a9242e40984221811a13941ff8273027207641fc80db04f20c74aa48eb11cd6120c2c782212c065cc411382792d4610444ef431d811a0ffc09c83f90afe504c24c827303b209e42c780272c06232425f84b106fa14b40e096f709760e24b3e408d811a04e613981d907fe0fe42958139087614d426a843d06021fb4a098db9063a38ca21ec1d90a565bd413c83ff08761a6409c868707f2113429a84d5090a141ca6b82cb0186014417f88c903b210a406d804507f239ac13986e32aca25a4b0282d504b21c54666873a887714ac0ec96f502725d3c21391f7119d04e61fc852b0ed20764b7a81390852030c06d90b902623c8220dcfab1ce90e267d985b718ee2e3c21e8c8682730fe40ec852b0ed25bd485c8131027251c43db80c304e60ffc06d827908e24d4473a83a10a5a106c44d8e490712533c760831d0cce023c68441319cd6120c1e0963d1d0606e400b801f0261106e13983ff0a561a5c06183f909b2036c13c847126a239d420d89df0b6e089c6218c77171e123c562441b81863d84018851d10aa10ec2a48fe4827314ac85c94710f6e030c13983ff07f2036c13c80cb0abe14d416594d709aa10d41df86c1204a3aac28b847126a23e948e5852d2dee161c09c852f083504e65ba8b8f02723dd22c3c8df186d14be05b8df1029a30ea296cc73158232145c589c91921145e06180db0a2d14ae185805105460c24061827307fe0fe412c91e50a560af46dc83ff04f2163c06d8e5b1c0d14ae1fc80db01860c2c028825923ca3c82286c1cb1ee913d62db8594891f02dc6f84287965e0ec434640e981d20a1a0f8c2b303e1121e2ad805a88af4d1c22d96cc883745ac55e4413839616521eac279011108e630c84f4810f021c9ff8238878b28040398b1e86b74b1486f40638586018c33d42f785ee3b8418dc39d004d0bde1c682c305ee17848dc42f7871a19ec161cd7d03ce0aa60468d7d0c1a0aa42968f8512390aa622b808d1afa183420483e507ba095c12a82a9052a00047e4912f228a43a483e8f431c3220ac8ff408d84e635f422b82f70586095c002827901960aa404683f909a60a542968f8511f20f5483e8f43218614ac8e5408d9afa0014203845726c20bdc161825704aa09e415485a10b6222cc900831b052a000c186808c86370d6c0448b1f2d8a143217bc00504f216841f28d2f2f76101c3b285c885873c9c154c0db0b3635f2093c0770111000e16582c31fc2000c21582f68007000c309831b0552049a18dc2c300060ea418d8a5f1fc20b2c2f280712ab50c6e1618fe105960c6c21682f68637049c1f8831b03de079cb7c80fa8753049c065831b03ce0e347f080030c2614bc96582cb0bca14ac24791cb07ae3ea21c9c02121950c6e165831b24d6049c0f383239cc63e5218dc2c31fc20b2c17bc54d0bc90b260a794cc85870b2c01342a98d1e55320f5c0710111055e0f3950c828b090468a41278006397203fc017001e5272001c6130005004e05589130b8a2032001c01300060084356857d0e72191c0f382cb2a91004e009827b0006079c35386ad05960fd46b1954880071ab41d4807f002609ec093852f0b16055c417866701b6153c16581450daa000c2c3947d195644a421384871aad055e35386ad059651dc20d4127802609ec03f86a70d5a0b2c29781271b52535c91686670006037406c95bf0f820f14aa4414585963c9a093c021002609ec03f852f0afa43fc0ab84d1024e199cafa412786460fd423c407f80261a9c35682cb2b3201fc2be95a50c5607ac4e3895919a2199c13d83ff07ea049c87f85fd27b2480485a865f02b60a4c892412799b243ac09382fa80ff199c35382cb0a5e) (q (ReplayFast.packedGroup 6 0x14412c80db006e238401082a30aea163c5cc86b30d2e0bfc36b831f1b2e24a47d283fb0c362282032c01b0092030c3878051016e00bc03283c90809019604680490186014406d8d7906120194af382bd063902de02480c300a20fd4b7c40498036036c06580b702120e34002870f030a4694aa48eb12c06063cb98822700921e120c7c3f504e6006c25b93fa830b0fd4002801b04f25e4cb4a9548821302dc13c858f02120234aec802729c63e8420b809512a607542d896030ada38da05bc01b0a220c1405b410f8b8e59e205bd7a70037042405b810f003606141398a7b011a57644ed8a62821f02dc0878b2d12a6006a087c01b0956063c00d941f10de224c4348859106a06143ad80b701b608341fa8b210ba223ec2db85ef164a417c2af8b0f274a043c1d6420d816e061458f85b704e602dc00d846502120234aec8591030b0f5405bc273016d059e2db8c6c816f006c08480b702ce061499e88ff011a099a0c2c75b011a576498784e110da21bc4548893030a023410689db17010836233856b092e1c8c49f418598da17fc5c14167803602dc0c2933d02ce0fd4084808d2bb208345c1970f16ed083600d80b7030a4cf43ad8109011a5764270886f112621a441a925d02ce0fd4002838d0d2e036c92081f38ace174c4968e69189e0ebc91f8e41041a4d420c2c167000a042404695d9016e006c06d8499261e0a4c33392372e4610dc217881510263e6c4388893030a100c2af897b075a014417f8c250fc2123a0c2c45b13822e6a0b3c109011a576400d80b70eb6059c0c284e110da21bc3d28893267a086c0f98c4284371d6c04695d909c221bc449886d0f4a4cf40f989db16e907ce51a926716e1061625384a90309059e084808d016e006c0b384a70382310c4739723280211220e0c8fd08ca5c945c14185950623f45624167803602dc3ad8109011a57642708875102e59a4437889305fe11545ba821b248102de00d8109011a09e405b95d9098206140b381c109c221b43d2933d1f5e499c62a90bb17f5070613c8d4520b906160c281c109320b0a0e0c18507ea0014084801b04f24cf40e083af2a9106160c283f5000a008400d8279016e1304084808d2bb2014417f81f3048a138499e886917f62dfc4518c4a848b15f42c1805115ae1b6468e825883e7036c13c8f23126a0f440e083d9267907066358b7f156635446254185816e036cbad83ad02120234aec801b04f215f441795351cda1a24ad2835f04fa2a8c0c2843b13b23cca0c2caa30982138ca89886918d62acc608880128d9059e13c8c9115824dc461f40b784f207041fa858f011a105c00d83410212036c05b816718d212ec2268d7b17c63d140c2863901fe01920e0c01b04f2042405b816718d2119c0138109003609e40b38c692a3a21a492e8c4b00a2030c5bf909d2785059e9b888ff15c102de63588ff1989006e084808d0382006c0b38b271562319c05b83f5187a16dc256856d00ee1a5c08482a3011a036c13c81851ee63ddc7a384c51dd6183c35583e700a23dec0dd8f1703e611f47b34185818654347a240b7838202340b38c670e9e04245588b27003631242e880b70b62030c0028c3d0ada01dc2f78891111a20b492e88010746314c0c282731b6d061680b92072616303a05bc08d02ce07046338b27003609cc0468c4916fa02dc3a7869701b6032c0c285b71e8e3f341228283079a17ea0c2c08d18922df405b874f05fe2fe42db8bd082cf09cc046816716ba0704b3788131126203492e881510760424aec81d50b62036c5d08185080632341fa8ca122b639041d7822726a1059e0e08109011a09e40b38a75067609cc46383948437157c4bd41678382042404695d902ce0756046967d20d617442e9856d04e62e441fa8b8882cf16dc0e0401b8382042400d874f011a059c5938ab118ca15ac0ea83f518921744b6585b7095a316c3ea888d111e497444e86f7181e270c9d28db683ab02345938c650ad6036c13c858f187a01dc7a280c30b6e3dda0b3c1090382006c04695d9139a0234aec96690ba2174c0b38273173d059e4098893003602340b381d5166a538c57241d59026224c7ee4167811a0fd47ee8b3e80370234aec8b5d15be319c6618167003624ac2e8846919420fd464641c1811a09e463181092bb209e4084808d15b6330404493ed101a200440a880b10221e942368cb5043632240ea80771f5e32a40e08c0713860bfc903930b1855086e046827902122b6c66093ed102a202c2368cb5101a49741fa8c9d043630ac9d2920127ee2e7210dc4ad27da203c44e88150f6a0cec30f874707a209cc1aa41c18382047409d80ff0cce10d420784192c8632d20eac08d04f20224644807702122b6c0e080db197e105c2c78ad91b4e17047a2863901fe030c032410983aa036c08993c9299a0554084821b0556030c028809308350aae10d8109022640f415580db1d62169409b920c8557036404680db04f2001412b8485080e3c6cbad89a284370424155811303161264712808d04f2022410d903d295e13040e684e110de224c16485b1000a095c2f996d307660762164d4cd01b655248b98e4b07ea396cb69421b81b6075408994cd02aa4f24061805101263c82087c3652fb5042608994cd02aa036c08781d50fa64af49e48e250042036413980030592) (ReplayFast.packedGroup 6 0x6c0c1830101ee037404680db07de2b4c8c58e5b235d061613980dd01b2001400d81b905fa370c12c94e70a121f22017c00501b6006c0c1830b06021a2407b827301ba03640c2802f031e06840dc82fd1b86123a0d0c01b000a09cc0c18301030a00bc0c780f701b60c2ca6781ad05ca0c94247418f8036060c18583010d1203dc06e80d9017203bc936928909ee13ec6c381ad07dd061600d8183060203dc06d830b2a021d2c34494cf01ba036405c80ef01fe02dc046932724da094c9448acb09f64f646c392ab2bb500be010800501b6006c0c1830101ee09cc06e80d9016e0234017818f030a3c720c7c9e5025e1fb46e181b8830b25bc22486ef06721bac83288d8805f036c00d818306160c0434480f7299e037406c80b901de09cc05b808d04f249b41298043251213ec9ec8d870fda4704708896f08921264017933d0b6e32220c1c0db000a03dc13981832132061435d8027031e02dc04683ff038d063e1eb952e830b3d1c8a596f10705060e07b86bb004e02dc002808d04f20be41b583f92a6e0fd42db843c81ef060c00d8273030a279418080f701b60bda07bc01b04e6060c0c289e5060209e407b80b925ee157c05b808d20da3d7c5e388d9178a2ecc5e58b670dde2fb20c2c18304f203dc2c7869701b6006c05c92f7006e09cc0468185004e0c04355929d071237e48bc89572a2106160c280f7016e0234224818304f2163c00d80b925ee09cc00280db05ee0c04355929d172a3ce46a64185811a03dc4b780b708921d4c13c855f04e6072c1ac881311262f6c64484031711060e13c80f70d32006c05c92f704e6037406c8005011a036ca848cf31b8606e411a812f05ca009c1ad918a81ef006c05c92f7000a0fd407b825923ca03c406f40f7803602e497b80f706020fd4002825923ca037a07bc3a5003602e497b8273011a504c07b906d07be1a241c840f7800a036c00d830b0d661a2407b81bb0afa160c1fa88950d2e02e497b8037004209642d589c70c2e0fec69188a11f4903de1fa801b01724bdc002847904b102e613980dd01b202dc002801b011a09e421a80f7086e063c185830101721acc0c183f5074a1f8ca0993f9192e5f140ad8d088307006c0c7830b01721acc180827301ba03641f381850f4e279205cc1a104e6006c0c7830113ca06cc18595690d12036406e843501ee023420381a927f214240c181ad01725d6c17e41a984e6006c0c7830113ca06cc0028437016e0234be281a908e106ce00280db0036063c18583010d12036406e843501ee09cc05b83ad2eb606844f282fd035a0fbc2818b7927f2359cbb481b28343006c0c78301086e10d406e80d9016e023491482e51c4a4f9c0dc418f8b4a009c00280db026e3ac20c2c43701b2037421a80f7016e023413c869907ce11fc9fc89292f8a02f20a0c4d11acd032e0518526818b01ecbb79347021102de00d80b701960c2a05bc2c3207a032c00d80b7000a023424c842d096e169401380df1c52031412c933d02f20fd47d040cb8cbe02de002858101960fd4002801b011a063c05b8f1106163e840134109a81e2eca05bc18f01960fd405b801b04f206140a08aa9181230fc4ba940f095204220a0c185031e02dc00280db034207740a081f11ef60e748d041a1816e006c34b8463034105060c2818f011a576405b800503ba11940a084dd020a21a442c83cb03a907c604695d9000a119426e88691002050415a8105055e2ad454e923507922aba0a0c08d2bb2119426e886b0f5e21b43d2814100ee2c3c6fa8a6a83bb233425483c91569075655a8a9d079250c45574185831e0234aec80cb07ea02dc3728005003609e45d9895d150e2e945de84a924ee21a442c8185144e0f245dc9019202a0ed41b081d50472158c2e783cb03b9075605b818f0036032c54384a9011a576413c8bbd24ee21a442c80050dca0fd45d9895d030a289c1e49019079602dc0c7801b019600141fa8bb308ca46820c2c86d115211943508569030a201a0c7c0b7000a5c643874185a85219d433b85210b65032e002801b019647943878259096e05e61df83c109f230b2084c75b05b5032e00d80df000a0c2c04685a7080d02de06580ff016e001406d8f2081bf0014aa440b7800a006c05b83c9096e0c2c6be40b7819602dc002801b011a036c714963d018a0c04185802b0ec23c4434496df154233741fa83e5001e5dbc12c92ef0ffd031671480051afa037c24192970782003c1df84f9000a35f424c801b011a036c13993fb018a07fc1ad40df8036023406d83f507ca3c9cbb740cb811a02dcaec80050036036c13c80cb0b4a2dac01395491afa126425b83c107ea0f9479e8bc5191230f455f8c832cd20cdc0bc40cb816e001400d808d06163c44550800500361c3c70b852716d63adc68440b7800a1602017c38d005e396a032c38d15a638f2024c01b011a09e42448b2716ba00042098088800b00140618062800b0014046806509a6030c06d804880cb006c12b80c301b63c6cbad92bf04e6037406c8255000a1fc4032808f00f651f48d6873280cb03b4154404981be1fc200dc01b0cda012406180b7071a019402885d4816f006c02480c300a20194372808d01b609e405b8eab1f4a106c1fd8d091cea0224269856903e102de00d855504f2023403280bd0092030c06e80d904e6))))) (q (q (q (ReplayFast.packedGroup 6 0x294a0a2c275171103de561809718e9034e0698b3b039e01c4b8b83591276066c408881518ee1e943ca83f70286429407b8449158a321c3438419288a12e41f2949681ef374464640d381ee2cec1fb9717015a31da032c06501a503de2a58c9281bf000c127400b8016012e002840c8017051461f800b190a012c56084a3191e037c6488dcf102a1e543da814b000a293c98180a1065a23249d78c1703462fa45c540df987e037c025c0f7028a323c61f81cb0116205440588110f4a49d464884bf001632144da804b18fa48bc39781eb10fe06640cd813b01fe477425084c308a1012e0e5808b102222a442587a5102e5454038804a828b002c64294711582051424c84bd192230fc0a7c1c502f6176c19d83d123f50516a388c3f028a037c64841458cbe1da4005814501865c820a2c65f28ee274c3418db0801700840a284b10016324436a8765029e47ccb7a865f0186068c35d97bb02d610c20a7cc3f028a002c648927515821b541db8c7d191e20e40d58bc6801705141db8c7d029e51c461f8c8f08c21d3408f800b04bd053e06f8c3e828b30fc0a2814f192229fc19c84b92c6e2f1a0a7cc89096e1b5443088ff191d05166449513028a32440a789171581053e9a7831304b905164ec8c8881ef001452740df9582072c3a986e514fe0d5c40a8005069e293a06ec0050811036e00281e71239036608e867d032a188416f40bda24e030c05e40cb826e149a062c2d11c6a0f3a05ecfdb07ae45b2027c04f017a40f4223827900ce27ac13a80cb00ae0f041e186dd26fd015e3069548809f015c7ea83ab071a183434b82751d661aec342948926da1f440279603049a0c8c4719730817b0fcc7ea4057817a09e402b97c10c1a52ec13a89eb059e4db4a4182590a020a2412840bd822602f416b800312f609d481e80c52a8a111c13c80670195031605e82d7059e18ac001827504f242a481e8fd5088e008430680670542054c9fe80c50e5e0e9c06593c92a961c5a062c275207a3f54223827900ce0e9c06593c908a502f67ea82792f820fcc02a82751efe094c81e80bd03f601044bd844704f2019c06280cb804e297c1b583f908d62e5a062c27913d61834b9d845308461cdc2ec937f078102f61d58fd4817311a4a5340b78eca064204bc0a1179102365298a2f134e27d2041c0ab04ea2dd2032c0ab015a2e12024c51f0ae500be5148a23093a288200fc01f001e051200dd545001b014412c4005800a39fc006400580920194139801b004e00bc1d4800501b612bc935854d1d61006e06d802f0752006c1d683f505e6019406f401b80ca001406d801b004e0e74758401b80ca00340178639016e006c046802712de1124041947d08ae320c2508352810738940a9893080cb006c185802f0d521abc006800500ca1264701963d012e5dda032c049005e18e400d808d04f2019499e80830172307411d8cb4817316dcb3781cb101e59f444e871f137d020e13980b7011a09e465c8cc11742174cb3788e5102a323441d83f527963282032c04900360c2c34b8273016e001404680db04f201946338c6b170613040e681c10ba6138462194c110d20fd492e883503e50196006802f0c7209cc06e80b70036023413c806518ba318c36384c1039a1384435889d0dea18a4712842d252901962db874f01062df40328c5a8107073400a40658d8e174c93c86f0802b335400a404984e602dc04682790112078418d8049267a2b9cb2b8b2c801b00bc1d480b7000a006c06d8083035a003414880a300ca370c05c975b075a396c03d40b99e360c2c18086a905f90196041801b016e0034051815f005e0ea4002808d01b6094c942927f00ca01ec72d8407098a3fda032c005003602341fa8179216a03ea006c02f075202dc002808d01b609e4006806524d6122c2938089029e04dc0db4065801a00bc1d480db1e3a0192006c02f0752036caf5808304e602dc002801b011a5d6c1d69283001a096495f830105c6141a006c53724d607fc7118527001a0c2c35780c5249e13bcbc088e6810700bc1d4827301ba036405b801b011a036c0dc80b92eb6020c1d68e5b250601ec95f926b1c4502e606e80d9037200bc1d480b7000a006c06d80b904a614dc93581ff001e02f407b80cb014657ac24595331c460fd41858c011a1103de19083271bca0b9494340bd81ba03640dc80b904a600bc05b800500360c04adf8321031102e60028259005e0ea405b801b01b6019478d8f1d06020b9405197691c52106a032c00504b200bc1d480b70036023406d82912bd64a0c1d686e71a1100be13980050036036c05c80f703060c2c18094cf0d1202f40178185035a04bc172832500ca063c791825916d637540d0418f81ee001406d801b03060c2ca6780b906021a2405e8185035a0b94192812f005e09cc05b808d238212640328f2304b23a6c23883a10091019600d8183060202e400280db06161a2405e8185025e06b401780f701ba02dc936818f09ee0684032947d21a9061606e80d905fa0614a2887331c1d02f60d480dd01b209cc0c1808300365d6c06d80f71cb60eb405c8d21000a0c2cab480b7011a09e412c80bd00f6141a05ec7331bde02f20d4c01b03060c04bad941304e6037404180d9017203bc9368043251213ec6b08e7f1b6100be01780b7011a09e4000831a8343) (q (ReplayFast.packedGroup 6 0x3e47c286bb05f203e402d80db053a18bc27d8503053206340948451153206b4132862c81f3016c06d829d0a0657d430680c301f20d8435d40f9816e016c06d829d0a06030c0f3931f259e081401340b780b6036c14e95f50c66183406180b72549036e06d80f90032016c306829b043e08645f48db480b7079c20280c30816586c02d81d707520bc498f82550c1a0b34952957d053e48040bf84e7080d05fe0bf8e992bd60aac7ae8780859b101420583a90186586c17882cd0da2135a166c3a90c1a102416642f18c56509437d85010599016e20280c30816586c02d862b1192509202dc05b0186101498f840b2c36183414b82c52b7a3d1202dc40507520bbc30688c91b6a4a94178805b1d110bc63068405119236d41d482ef05e2412c927805b04da1cf40dd84e501860b0a09cc1392ec1102e06182211fa51026109827a880f2ec47898a2685030a04a3344058c1a079c02543ff833250ba1fdc60d00950fe61009186815f547443688a90ff6119c3ab811d276602bc3f2947a87eb189c36f943285370a6414d80191c990e5e59d807103e505ee96080e302f5025672a8f7722fe0e5c4b04005800a0252041c0050105034e00280d2805f001401743ef800a17da1e2c00507890086010841c858b001416243ed804210821f3c0210a810f7e0028622869300141a443d9804219aa146c02105190d8e002836287ab0014ab74165804205921e8c0050c910f3e00285bc876b00145f2437f800a0dfa1d4c00512390e8e0108dca87430014b14439d8042419a1cac0050f0d0e460028ebc871300147be438380425c2a1bec0210af10dae002876286c300147df435f800a211a10bc005042d0d76002861482b300140ac435b800a11020dfc021037d0d56010960a86a70084681435180420fb21a0c005266d0cb60028ed4864b001495b431f800a27f2064c02101910c760108bfc861f001485443058042473a17bc02121fd0bce01089c685b7001443b42cf80425f0a166c02113350b2601086d8856b00844c242af804225fa155c0052c2d0aa6010897685430014a7f42938042253213dc00504f5076e00281da8507001450c4279800a28a213bc005143509ce0028a1c84cf0014511425f800a281a12ec00513d909360028a00848b0014516423b800a28ba11cc005142508d60028a1684370014502420d800a28e20ffc005146d07ce0028a5283e3001450141eb800a29320f2c00514b507860028a4083bb001450f41d5800a28920e2c0051415070600289ee836f001450841b3800a29820d4c0051455068e00289f2834300144fd4195800a28ea0c8c005147d063e0028a42831300142054185800a29120c1c005147905ee072911107ae3eea0a8d083045245320a7c37328890516bc8979325965a92084c00303c903de78d800321923d2206fc0df1da1026679d8ee301863c9204ac2532c41023612c8099298d020e132827a80f301c40454065800a019403c83f7186e2c7c51b8071015a072406a878d24ba14a43c787af10b220d43b586030106310c13a8b7527964f0c61d82310c9e30244e58ad11551020e93a8aa90106042401581510daa30ea041c76b0c1a19b45ee8c9f187636449c88c0880f3019403c8005146e072461e8b1f00e2022c62082cd18861d449ce8c39010603548e9886f09c25004b674083800a020c51b408b9f96547203cc00500ca2aa451b8b1f00e242940328aa9187a001451b8b1f0f221e3c8e987a50f5e21bca0f951d1886310434486130d8a2ecc0a7890706ba25bc4db8c3a80cb001404a806501ee58a403c8b35149a2afc038818523a6204c1a88359066e3e3c17f8bc480f3001407b962900ca0fdc03c808d028a474c4098351011601ec17f8182828b00140bd8f7d24622ae2046c07907ee001407b962900ca023434482ff028a053c1a888150f2a05ee0bd90a4829f18342c98974828b0014b14860d1efa2ae4544923123a6204c1a88593153d023630680650ce20c2a03cc3f7000a03dcb1480650c1a27d45238079011a294404588151076244452593cb04ed023634482ff143a0cdc1a888150f6a180c01586bf0daa28bc52584a31be901e64fa876b05b2294c9f684ad102a053c3da8a4b00f21a2417f8a1d1bea28bc301922c80f3292c4fa8a5327da2044425830b14a20a8c4cf84b114925194207807928f2023207bc095175e2cd40028a4d00e2019407b830b059a32340a2887e81ef02545d78b35000a2934038806505fe322c0a288f080cb025407b875900ca2ebc0028b35149a5c5c0a2c0ab028906168528abe80cb03dc04a80052c52022c40a879500ca2cd45268071103205120bdc09700e22cba032c3f701ee1a5c0029629011620543ca802720b609d41be81850142019207bc17b000a03dc0c48a5081ef05ec04a80f70312322a07bc0f707ee49d4a38818281ef073c0bd8095031e322c56183f701ee060c30191d30d7e204c60c832d06a1063e0bd81898ece5dea0bdc6890d261cbc00282f907ee05ec0c1875901a6009c917962906fa022c19d8815069e06162308a48830700140e38a5119264adc7c58c7482f71a2434982f90e6e1834208409582f606140c1903d012906160bd81850c26259a0c2d33d093206140bd4095ae464cf426c84a90129061630685528307184c887417b800a1d7c5ed80d381a6) (ReplayFast.packedGroup 6 0xdc1fe82eb0c2607c422f86672ea2097a01bc05d003600dc30183f30c1a0bac30980172de609d402b82170ece0144027800106320194ba886b5248e440433986830d0a1d4c5ed954b2866512c1ac8219167e17f440685d7066a2c5a032c01b0cce005a01bc057002e04d4309804f0c1a00dc02ec01700ae04d402e4037818a134a00dc01700ae183413a8309006e1dac032869328262794a00881d003619c43018d3480cb00dc02b805305d601741fe813880bb015c00b80510c26013c306841a806f015c029801700a20bac309804f0c1a00dc20d955a806f015c1848053002e01441758613009e183401b841b29c500de00b860d2826207400d805704ea279415e869300a2184caa58045059e0924010401784ea013c30680fb002e015c185876705d6184c180950100a6109c8fb803707ee139c032805d0d39005e02b830106161a243b3801703c6184ca80865f00a602441d683fd0c062074916814d098a10b4326866327920fb20a6c04f2ff900de04882eb0c26013c306841b2315005e02b83010fda0c2c3b386132a020244306825919b6094400b814d07e60e3402b830b0c261a5c0298091075a0e2c29d80370c26013c306841b082a39d20a6c05706161d9c30983012a02197c0298091009e183420d80c50299024602b860d009e0244275926b1e410246027860d0c26024498f80c5069902460488056869b015c032830085d7013c306847081a701d47b54057809e015a046cfad07963ec2027c08d009e0fcc294408d8c26013c04683f3263e0f9472d408d809e184c1fb83f306c2034c8d7827500a24c7c47482eb0119034e1a6861304ea0d8402783f707e61834b7980d30b0a0234343896f17b61d4c0f58947171102361a6827506c201443b3804f0bba183404681ba86c3013c30983e507e64c7c30683011c7601921adc07704990d567229280869b013c1f9861307ca4c7c1a68308850f139c14340bb80020c641a080a101750d3672d8064809f4794027883683fb307c04c404f809e01440bc81fd001e0f0c36e95cf06160c043b384d5180254020fec04f00a2374c977830b06021d9ca80404f83fa0104223804f0586120c0ed844e8633093499e81c485f312a418c42f181520352166c1ff188631043408c3881a7310c646875f01a50a7e84090bd0ef90a7613c807116050a662ab87e084ef4e9413d40638b863d1c12b85c31e8e009c0bf8f090efa0e6c0318f44849f184c81c4247967629b49048b1e83db396c06e87e103d903160628e7483db09fc13d413d84ee07b454381c3027a0f741238bbd0532028414e824f052a2f0214ec1ed150e09dc050813d048e2ef40568bbb0eb606720f6c13d07ba091c0f69471031107b609e83dd048e289c14c829f03da04f41238bbd04ee48bc396936524e20ebc14e884d26890a7e09e83dd048e12e414c41ed84ee091c5de813d17765474436884b08ce13241d783dd0532055414e8490827b2ed414f82cd07e207b41ad8bbb094e091c5de85b7002a18e413b93230a36157c4e0886f23a621b442587a5125a173c2e687230eb60b344ae8af700e247649f0809d013e066c054813d176e1aeca4f8300827b116c09e92b508850b365d98247177a0b342b68af6859b091c5de800717820b3444985b70be50b3613b8bb300e6091c5de800717821d3c43795431776091c5de8277000e2f042db811728e22a1a14fca27048e2ef413b829f177604cc57b429f976a0fc414f42c7a97a555c15dc72309190a7e5138247177a09dc5d9829b8ad21d54234829b113222c4b94966a85371e5c3d587bb0336508a123c29b053e2ed41f98246853f09dc0e4829b17760a7c5e0851510de474c05682bb01a90a7e0038277053e0aee0388af6853f0a6c5dd8a272a3a21bc8e98277039248c214ec40f083251945db4247848e2eca14dc27703920ff45d9807307ee180c3098bb506ce48c45db878d0f1e21643d7829b000e5d3c06f8bc113c62ebc54380a126f212b46a986e117490a6e13b83fd176601cc0e483f7176a48c43c688590f221e941b38bb70c061dac5138b6f17461a4c0dd8baf0d822a1c14d83b717710a6e251938e853309dc5de8bb9176a3f4441a888d05323e8c5e0429984ee2ee45de8bb51fa220d44348a95177620f43cb9275012e2a1a14ac0ad20e5091e5dd824704ee550c43791d30f7609dc055827516c9093e1278007144d093e13b83b7176e2ef4c068af6848f1d5c3a88a2703db2f04003c1ed0cbe001c70b86d10da6091c1be804a848f197cb908007818618340034235a772022210fc7c70376433412382ae84331fdc11a40978386025a087c1fb021d08160f386308233179c08c41ed83ce169a0c6c4811ef503ae06180ea82ff0a8c02d414d80b621f2094c4d906fd03e60e48ea8806300c415d404d80660132076c1ed06a9036e67488ae818b0b1c9a840b7815a1b1c0a6408f871e3fb202dc1e707f6016c05b860d0186435c04794750d0a5a32047c05b0c1a435c2c7405b83ce4c7c0f38257016e1b3c06186bb00b6183412a803720da031451395bd069a07dc3e6882101b6023c57c80ed0529036e832802729423d1205bc0b701861c1416140b78c1a4bb4299860d0186101495294b50b46079c1e7824f016e346c06e40b78c1a09ea02dc257016e079c02d80db2bea030c14e84fb0c1a))) (q (ReplayFast.packedGroup 6 0xbc02a8b0282f700cc7ae80f915f105d604480f98066073c017805501f204e4005875302ea5c5c0cc834328e20a920bac0331eba289a07cc033005e01540e780f9144e0e2c8358f5d07e503e6019802f00aa234c4098893058a3704050813b01f22a5a09dd471005d03e601992090b6e52ac5444033805e00cc09e81cb03aa015413c947103820cb42674033827a289c0ea966f0bc609cc01781cb00aa09e40ea83f11eea0772017c17b1f3204ec0ba81c101f200cc189802f04f2276c11c4175827a00cc0ba813b00664dc40038278805f04ec189813d005e061c141402f827600cc9d2802f2679061e09d8033027a074c189827901f20cbc364858c82df01c420f413b82f6001c0b7859902de085409e817b01f205bc01981d10eb6234cb9188110f4a061c995819b093200cc09d80ff23ba1d242538624830f129c14e417b827a00cc0bac8ff144d05be07c8033260221d440b88d3027905b694380032db901ae03582f082bf15842e794c2820f02840ce40f9827a00cc07c837d2e4503e607c8a270066101408383c90e9204e40d681a526e2440c15241078066019424d83a881f323fc01940578fbe08f2019c26703c62bf409e88d3102a1e54406925d1026224c0b68b6d039e1d740af80f912ca1014180830b00e20f84b8b8dc112760bc401980a7179a42945489193020e0c4c07180571dbe3d9c171827f245105b62e988190806089c45d415f80a603e20aed45727665bfc2a1944681fb00fc03140f984ce2bf403880e980c600fc98f40d7ae9e27da01dc03b263d01662b7827680ab12f41618963097a5c843b281e701360c3487184010d8613a427981a512d500ae0158c6d031e086402a8ab500b22efc5c04059805631b40c7821900aa2ad406793a51825015625c8219008e00ac6368c6507be2704437889313ae2e04435889d094e4e94b1b8c130cb658ca015c04718ca063c10c805500562ad442d8b8100b2057c5f4405984321d6c0c78c13271624f2015c0550daa182481e8731005501560238405096e5b62023c18f0432011c60988b3156a033c63686d5035622cc55a8047271604f4609818f0142070c02a8345076e315c08f810502ea1ec43d687a503ea02b462683f1188201cc0f44055808e304c0a48ab5032e06640c783b718ae015462683f11882117c0c380ff01f1015610c80471826052455a927518da1d3c0b384b5028e063c1ee85d1072a1cb424a83af27ae4d12023c219008e31b40af86e1031e4e945c085d30156275c446925d04c208c4193404782be1b840ae8765096645d49e9929b252e16fc2e3863501fa479438582a90cda0e8a01fc38d0082529c01f85a510461f3cb2581e722dd010601d8f950076079c731403f8076079c191803f19da0a8c1af83d7199d00fe013803b03ce0e3484094a710361dc4020803f2976527421590c700b244ec6c5913280830e340f3803b2102529c41187cf229e44a44558fcc80770e340f3804101ae13ac1299489000649ac15180550b4a206c3f7803b0b4a000caa8804702de05b421385bb1f6e03a47e2404782f6109c161403b80763f0487990e501c6011a06bcea700810156aa892f50b490126147805c808301fc02480510082079c02e864b2a9101060208d29061e0daa024c04125de012402986ba8093094c0248307269613e403f81e700aa5edcaa4405586be0b0a024c041293a0154694830f00fe3dfc02982fb0092048c06b93d4879f1bbc376818c877b0ef41a6431783e60f3c2b783fa8487090c479422d84b601720f9c1f30016310c469880d100220543ca88110fb6102c0e48b3b072e48c463b840d19260c24c06822d19020804a00805d04fe461c8828c87183608c413e8316881b310c1cb8409191a1da40f9800b1b8202849178ac488174c7c1cb80628813136402544078e3e471a1fec0890ba21d3c1268a6b015a070c0508dbc84ef07640444013802609da0f6c01303d9049e0098126846b004c11a40838026020a0a2c0130289002e009800a800b004c002431b80260c6a044c01301110fee009866e8693004c1a443f78026277a1e3c013078d0fce00989e687a3004c1e843ed8026144a0adc01302b50e560098394879f004c7b7439180260e421b5c01306d50f0e00984ba8753004c60e439b8026231a1ccc013198d0e3e00996d08717004cade437f80261a620abc01302ad0df6009961086cf004cae84361802636921a6c0132f250cd600984c08633004cb5a431180265aba17ac01315450bae00995f28543004c15042cf802617a2152c01315250a4e0098bac851b004c618427b80262dfa13ac013179d097e0098c4a83c3004c0f041d580260752128c013156509260098bd88433004c63441e380262f9a0dec01318c506260098c10829b004c62e413980262fba09ac013195d03760098c54818b004c570409b8026037204ac01318d502460098cc480cb004c5f0405d802609ea025c0130095015e0098beb0b6e2f9a027c0130311012614982f4806f076c0de4035854a0e6200dc3e50519005e53a933d14d5004e02b801700a2184c306801b006e0fdc1fe805d04ea5bcc032803515d22cbc58f8b3b0bae1d4c009403580ba005c02b801b0c1a00dc1fe861307ee04d434b805105460bac02785eb0cce45a4188809b012a132c01a84f10091019602e80170036) (q (ReplayFast.packedGroup 6 0x21ac3d7865501fe216c573816301162c9403e83311a9621b442580cd011e0ee41dd80d9015e2c1206cc0d9018e0f9407180032f6d038e08794330426400206cc65901e9023e04280cd0d2e1174388811906ca0dcc1ba810f08b214f41ec80f52865022e0448085049a216c573802d161e4c04434885928620ebc43791d310da212c066809716421c441b2837324dd00b6044824d260221bc44991d310d61ebc436884b019a1d5448f80e5024248045738b2502be052c04b841f020e195459080a9014e09fc01689ad10120ebc20787110ab20d94937402d805a1b2c36683030aca1efc080877a80fb0224126807d161e004c592808b260221ac3d7808f14d6052c981408f8112093403e8b0f00262c9402e81d1285a513c596408b80fa2c3c0098b2500ba127c24e8a6b285a2cb203ec089019a1d5412680e3049a0744044800124ee21a441a886b113a58cc596857b017a0136044824d03a202141c680cd0d2e40f4233808b06120134037819b0236047c0478b2301b2174403e40e5846203341268089047e2b9c233819c810b2c7c0668469019a1a5c1e18e5d078a0212066c103009609340e480890002040c593927710d221640728b2d0b6e4c8c00a851b0c72157c0668b0f0d9216344f4892d0b9e17340678a6b038e247c1c68de90c324054089897b164a0b54a6782ff09720554a5b8492820702240728b2d049a033458780cf14d651c40e340e5800e071a071c93d14d5033602e93a5019a2c92032c0651f4503360e3824d0112033459080e3164e0154a388b2d016e29aa071c089019a2c8412680ad0eb6038c0838a6a81c7022412680cd164217440e481c7217e06aa066c24d0392071c0448001019a2c9c93b886f1126038c53590bf165a16dc4eb9323002a2b9c2af8639299e591a071c24d03920224000927710d61ebc3ad814b083e041c32a819b026e013401340cd849a022400081c9038e0154a388b2d14d60d043a785b70f522a14440823f0d1651041d783db10664d7a043c3f107fa2c82042d31f1ed501f6590811d293e2c12026c3c5049a07343ad84d9009a01f42339101038e1a1c0428087000250ba043c4d9220209340568b21293e0c04000813f06366062042c24d0eb61c7c2e985d115ce2c84ace837308321c4459283af00020ffcbd6407d809a093403983c500d201bc48f81cd0eb61364a3d8085011e0fbc0538b2100fa00bc1808103293e1dec3b98b23110e209c04384451c320db42a294bc810f1c8c33f96750326597203ec085038e0934a33886f112621b43fd88690eb651ec0e682ff160a01f408080e314d60b7c476872303550216126804d0eb651ec1e2806900de247c0e684d90d2e0c2404783ef058e029c590949f164619e4263844501ca53ca026c24d019a0f14034806f123e07343ad812928ce51ec434886f10ea021440088930abe5e8c2f994bd058e1ca42e581c7033e13542c1857d01c2013417b909f0592021c1518b0f13d24dd45924129849a03341e281cd0eb613642339101038e1a1c09481c1293e5004a098b21164a0d9492b93950abe1274b6a8b2c838313641e28467038e44043438129039a0c041a088ed035724b45964129a2021744590949f24860c044a48340810b033403983c500d201bc48f81d1026e519c436886910de21d43fd889302521c8c39485d10b9e067c59080e1010a01f43b9949f104e2c8c1b68444825304dca33886d115221d443480cd00d207440d580e102060da40178b0505fe04a40e341ab826e519c43788930eb617d443688a90ff621a4066806903a201f409481c70d125b544c7412981fe247c34b860106160a8c02681f50e4a0d148ef8b0f0c72558a06cc0cd013a2c8c48f8b1f1ae60f8ca4f8b2080fb01a4037891f03a20c245828697068e04a406681f5010a1dec3eb888700fa5e8c0d594bc80fb0d1c034806f24ba1d6c16981d10382174c0ce909104c603642cb851900f907060d581c0825301a4037875b05a607440478129014e1dec3eb8887035659d40e0c5f50a32537c29f857683571c8c2e7820a833b3bf4a3341879b6601720aec13702b9016634b805882f713347a84175a04e04e20b5c2d120da00ba09ec113005d04ee1c9802e82730b5401740f98ada3c52052c29705ae00ba032c025112d00ce04b9299214100be09e802f2cde0292017c8150f2a00cc03280f9005e015409c8a97012e04ea09cc0f9005e204c44980a500ca05ac7d1813882d70294904803282770fc45e9413987e22a2a052c065006600bc02a8139054a0cec9f6834f1029019607c802f07e200bc02a806502f62f4a032c16b00ca09d42db818680cb029401980650b6e2452032c0a50ea600cc0e7802f02d6289c1ab881510162044425813b0526246403284b5005e48bc1db872d08de09220b5c753014a00bc019946f093205ac05681752e2e02220bac033039e13d20b5c033039e13d413a40a5805e075c07c803300aa05d413a8bd30eba0cbc5d481530b6e061c3b4822d02d62da4b23823f11961ce41808afb0bf20294b8b4187806609d40e78a2720d615ac57d417582ea05ee017805502723d6c0194175865e1d4c01980ad02765c5c57a416b82a64ff41f3964729da4f640b582cf0f8e1bcc1ea82dc82772a0401740f9830e05d407c803302764824532413b82f604ec513418781f2) (ReplayFast.packedGroup 6 0x8640de802d03c2074403c4031804a3e8401881e1037a002c1aa82188063009498f8fa1078639740168031031e034c6204031804a00c40c8829b187900c601282eb042e3e841e184e3057659d2012c031004a00b4019807103fd00ce016807506b500c601c8031004a015401680330abe15b40ff81f303921d3c2db959b186e51c455480a1214a2efc06784ad0f1e1e545ba8c091062227444b823f07b617d41d7871f1a3638fc3784033804a00c401c8055006607fc0f9806528e22aa2019c02500620154019804700ca045c85283d307961e343ca931f10b2225c18188b518c212c41db804d1ed1011e0198039004a00c402a802d030a1d3c2db84ad2956223c44e86f7048a011c98f817b03da030cb0d404780aa061425680310b6e1d3c012802d2956223c44e86f7048a225c4058fe102ae3dcc6a6809b096201740c1827f2c86103c8a14033807200cca3881a2806700e4012803100aa00b40198fe102ae51c402a8ab70b6e52ac6a6889701361e541f28f6301a100ce012931f00720094018805500ba026ca388ab70b6e396c7bb83e5006500e6018802500aa39741e1803918da011c0c78c5f00ca128455a84bf263e3dc201cc025263e00e2032c5b7022d00e60128e5d07863dac01c803100aa00b4234806300ca0b34184830b057a0e0485b811528261a4c097809905fa28c4bae80c8807300941e18e5d1e06018c061860106163ddc78a82a30a4a00e40fb87cd104202e47b5406583fe07246209317186d013622f8c588067030c12a961b2882026a018c031006605341db80dd096207840168025001601d402a809528e24c7c128845f08f500ce0f0802d004a002c03a81c9006251c4128814b00aa025425281e1014242943d9878d0f1e0cf442c87af005e590c0bb8667067d00c60f08025263e00b40058075043239741e190b0804b0fc4019806500620154016802503c2097c0a681c900e203f4184830b076202540f092310d461e3413d8859089624640c4402580ca00c402a802d00fe013402a803100ca01fc01685b72ada225c040820d004a060a040c02d006601c410180fc80ff31b40b38c5f189a1d3c27e403380ca00c402a802d07e201fc040803318da317c0c780b7189900ce2b580330b6e55b444b880b010a01c408b4085841a23ec0c1407f83c2094404a825f029a23ec42f91d3012d01961f894710062015403f8081014207840c2820d00ca060a040c251156e2aac0328aae80ff0154a38807f0346094455b8aab07420a5203fc76900620204a38807f010e219c0f3802d09ce0234344868b2a0204c4a3a802f010a546c045805d04d634340dc80ef16d60bdc0b0408d89ce1da443381e7011e0174042826d200a1a942c185fd05ee0abc0dd408580aa079c02e876910ce023405781af24ca09bc0428fa5044608949a88fe11ce902163b4805503ce00ec1d693511a12160c04240af83ce017412181bf015e1ad47f0935104463e941c8805102b63422057c73f055e1aac1c88538811f219c24183c1077e05cc05f805c810f1da402a81e70c7210b43338087005e139c045c131020a39c203fc0810ed200c40f396f507e2069c02e80fb1c52591465383c104e213cc353807f05d9021e1288ab7155622fc5574081806200b404086870ed20fc465380df010e5d3c0459413119d022e0f383a70835021e06f805d074a0b2c2be85830d0e1da4a0997032efa54d418081b504860bccac3958d063902162f68158810300ec34380310ed20fc465381e709fe037c9368f2080630edc018407d8b060bcc1b8938c809b02540c29311189d00ce0c28033189d00c6018804d04a2015404a81e109620fc412f80970f1e1ebc4e5818926b24794900404d80620e8402a802d009a061455b8c5900e2047c852878d23a620d4258807d07e2313a03ec185015a4d141d79359182a0d140a48206809b00c41d0802d00ba013403e83f1041901f60d184ad0b6e1d3c2e885f5111e227437b93a5048901362db874f00e20134acd83f11555013605080cf052a0fc49d28c0a806312d4a37802b00aa00b4a2d83b7010200c404a8185301a3162018c02d061603f40f380310b6e01c40f04031805e1904185803f01fa0154018914f0abe49fc17690c4806300bc1858641229e4bf48a5402d81120334042802d164e01545968001006201f459285b703ce0204026407d805a2c9c01881d700020154596808503ce033404485b700fa118459184bf07e202d459091a30d365b2a03ec089005a2c9c02a8b2d0b6e00c4000808503ce12fc8cc404d8d2e0c2c25f9146806300b45938055165a021c042402d80020134045807d075e2cb40188089049a4c044348859019a00b4592935d032e0ae2045c089165a00c426c8405019a16dc233905280fb136420280cd08ce11c2016cb2d005a29ac044824d260221bc449807d13ae2b9c9d2811313d100c626c80cd009a2cb4045846701120934980886d1096101404280310b6e5564591837322ed01360668467005a29ac044824d260221a441a81d1009a0b1a018c3650116033423380ff005a29ac044824d260221bc449886b113a20c44348859123e2cb42db89d715ce1c441d783db013a1e8c59286c726ba18fc0cc80e100620a02045c4d9009d00b6044824d260221bc8e9802d012e2c82016c02d161e0524044824d2602)))) (q (q (ReplayFast.packedGroup 6 0x99478d4025804a004c03b81c7024e07640928126804b00b4015838d263e009402a805d0026018c184803103b20c5c04c833b065e0314225828c80630e3498f802d038e004c012806306120b6401580510186072c02a83c700ba096c1518e5d1b423ddc78a820100ae00e404880310365015e0e5835910221e947d781e5006204d201cc0c31eee441415f80990dd63de2018c1cb1b42237c0368dc10a8e4b74104820e805b01641c6931f1cba42c2015c02b071a4c7c1858062805700bc0128055024e01dc0ec81c7002611a4039963b036d00961c6804a804708fc17a4015a46e004e03f8025002600ac75d87eb0062008c00a81d1066a00b42d4851510de474c035845b23b231444cb809f00e900ae0188025009e008c00a81d100fe16a419a84e110de224c8e9886910b221b43fd8013004a00b4038846523b203540cc819b015600ac207803918c230ec0a68b7b293e24b403c8bf70e4638a41fc82e0805700ac0128171009500e6989847708ea101c04a4031804600540e8807f002600ac012802d006200e404a8ebb0d0e511403883650812502c1b98c4e8073074428a886f23a601c4232845b214a48c40308aab15522ab4343814e8063008c00a81d10072145443791d310da1e94016807f006201c406a819b121e03fc3d14039802a01fc0098023004a00b475d940100e20c0407e840880630cd4987803101424762018c1d1066a4c3c2708251156e16dc9d4892d14fa1c7c9cd93a5014500560098023002a116c0ca40158056008c0098015030611940ff807f030a009434381e1288a0dcc10b970f041900560098023002a11940ff4015802a068c03f818503c2008c19a8013005600942db805d006213f410640318d8e00c401781e1042e163422d8333032a0914bb3949f279208fc3f9403188b6065408993c92ecd005603f81850d8e008c24e81e1066a00ac012816305b6052c91597af0b6e26b4196831f041a00541d7805d0c72012c08c8e1d00c9004e03f8023004a00b419a8013006257642ae84df10da1e9402b80390102066c038814281030cd40838aae807300e404a8023066a009401895d90026157426f886910b209449af83af080a13140594039807200b40118031156e05bc02b4065847e510202bc18503c200e601180250062004c2ae8405098a16dc8cc403180460cd4012801300620d7426d886f112621ac44e886910b206140c186c7010a00ac20285b70bea598c378805d0ba2157c31c820d08e20ebc714943126ba461c12281471b66591c465837b1c2900c6042801300460094202802d28ce21a4437885923a6015c0188c610b5200e40e8833528623054b2386c127c20664bd640578026008c2d4808500460204009802500ae519c43788931f4616dc62396630abe10142388e2904b200ec8114057805a0214011946710de224c03281d1066a4ea40408013004a101449685cd0b6e519c4348859071a022c04e809f08e20ebc714943100ae43c2045c5b71ff902160098023012a05341c78085075e00942028470810b008c0f081d128d221bc8e9886910b24d740cc823480eb51a443488590d8e0f341eb847326ba3a04073922680cb159c2da85f280730ebc238403380a200ba009c01300b900c619a8095030a2e0c78c9466802700cc018802d00e2004c0d140338062008c012802d00e2085c0c293a5048a1b240f0858d066601840174031804600c40e88033012a55e4436886f0f4a474c06a819b028500ce011803128ce21bc8e980d111260a04054802d004a0174040833529de027c1c6840507ae17cc027856700f20f947099176806300cc0c281a300ba008c9d282450d9207842db930d066600c401740338066004e0c281e102c6008c9158013063d00ce01183350071008e0158025005a06440de8023006630f42b6800700ea0194633407f800e00aa019c025032200b403880fd004a008c0b1802b000e319c0de8191080a014c2db84ad177e033c7b98b7d181e4e942624023804a06440168071010203f40428025156201fc040803300560c4c6338191005a01c40de840500a6014404c808b0cce044c16a83cf0b6e008c7828f17031a12e40ef93dd108a3d9a045c051005600942029767036a4f248e0825906a6021e120805c810b009455881bd00560c4c633874f032207240168071010901fe01281bd00562ac41898c670e9e06440e4802d00e201fc042cc490b6e566a03fc02501020644016807101fa0c04029802b15620c4c03f805c81030094025407f8132576c0a9808080670094025802500562ac41898191005a01c401980fd00a60c0404c95db02a601fc02e808191960b8c13f407f832207240de8c492462502c3c883650f4a504c9b38c52806700940158ab1032200b4038831318ce00c60158025080a199c01880531e9900c60158025080a199c1d9803b1e9900ae0168025006600ac018807f042e119c0998f35041901fe0c89311189100c6015803300620094016807f032201c4c0680fd18a6527c184407f8056009410b8033006200b42b581331bba0c540d4949f032900ae0128217006600c4016818f00e200ac62f8c650eb6063c54a849b083e21a49d489ab156a21645c08199015a313403c83af26ba50c4636942d182501e62028711074e4d42026c1091b05011e11f805c8073074417c4033804a) (q (ReplayFast.packedGroup 6 0x62c4ca849905424cf48118c2f1a1101b6007800d0546248a007c01300e60eb41b2800f000a00341518601000e0004036848a80e70174009800f001a0a8c033800700023c746f98339066e0d9c155827f12be2b32037c01305460ce419b95d506ce0aac55382910ad609fca5f8acc80db0ce419b8367055633fc566400f801a0a8c007818724d649b402183ad25be13dc3f0848700da035c0ed8926801f061c1d692df1c4e08742ad837b001a0a8c007849900264cf4300800700de521c29b89e300220b24213958305da2342037c007054e53ec9db801c801f061c1d687e105d20874243855b06f6094c00682a300da003c93580f2801f0034151806f03b606e421b94870a6e278c007801107ea0b240b0406f800e004c00682a32c320fc4b41853713c622545538d0880db18040c340678c8a0032028c017211a0f5c7cb400d801a000201ec01701263e92006c053001900d6a0a82d4801b00bc028800d010601b2006c00d005d006600b801d210d005e00c817f002d00660178017018600640f7806702d5005e01a8017003207bc01e800320d900f60398000806b00bc03381ef002e00640b54017806a00bc000801903de0964041807500ba001c11f801700de0b2c1c34017802600f4017801903de01bc16582d51d5603fc0fb80230f9a208400b4075805e07bc12c8083003201bc16582d5022600bc0f78259010601bc165803d1d5607dc3e68821002e006416a80ff002601741848241047e008c47081150705005e00b81ef01325954a508900806b000400c801703de01cc165803503fa088c0c382ac80e707bc02e8db300df005c0f7806d9e460f5c49a406ba5be0a62011c02307c20c7a034c077000100d600c82b30069016e0158000805b0f1c1ac401d8196026200cc001003a017400c805b03de36ca00ec019005a016c017800303de0074036801703de02c429382b71201007600b81ef02560acc07b401980d2007418482a319da01a400e802d057a0174035826d0aa25cbc8aa8019192d01ae0168069003a000c15e805d282a09fc04d401d803a01a61518ced00d2000402e8017002600b400181ef0546397406d800702da10ccb23805903e6018c1c4833b1c3d01a61518ced0512000402e8017005a000c0f782a31cba001c869868904420844202806900c601dc0ac8e1e80d336cc035850a80b3005c03b8062805b00b40348001005e030c02e801703de0c041718f1d056210fc03a801703de0162016c06f00d20afc02e8309299e55a415e82bf2afa10d411994b7274a50ac0168425035a498cb81406f80d2007615182ff003901a602e81ef00de01a402d807300eb0dbc7664073805e005c0f7806300024afc159815080df019c35d8025050901b6078825880b3016411481b080d3005c01780630b4a0ac405e839f03de4afc6ed40678546199c00e405586c200241bf403180aa013a00ec0250ef9005e033931f00a603f2000c069003a51c401880130396005c044806d26aa2054000806f14f5000600981cb00da022400084f480db017400e80130396005c04482911a9608fc03680730676299c2db811d2cfa59a47ba8723102229bc3fd938504fd01ce00b803100d2004c0448a7b01423d6c6e08b4500e60fc41cb406f80022712018c0170062097404480130a0a06da018c01d28e201a200ec01d0062007400b81b7002601a40e580891eea0fc410d401d803a01a425f808900d2004c00e806f002e4cb439683f100ba591c0b48013011259bc407889d00023d6c2db8747162501be00e81c70112004c7ae8017167601a40e583f700021654aa08570803b02240e380131eba005c1238017002601a4044801d1eb6060200ec01300d2071c00e92090111007600e808880db0a243ce81ad064101a60348643002501ae9e482ef003e0e72034c069005e004c0e5801701120e6c5ae81c50002482402e859514ea52bc0a9844b047e0c84583827d2cfa234c08e87230fd101a600981cb002e0224151800100d20e6c5ae84890b2901a699e8012802f0154034802f00ca004c044875d0002005c0be930701420712034c8ed002601540448007038e000403580e900da071453a966f00d201bc05084ed2476204440a81990156029c2d687fb0f6a19540ae8b0680db23fc009406b800e23b418480010026001c0e3805500ba23fc05d923b0dae0a2445c4065800e0e12030d31f03d62cd40388062804f009c09b80fc80b3404c80d82231e0500b6194805c80130e9402e805900060184003816b00ca013c3888005018e0b0c0048cf90852076c01684c480cb000c0b5825321a605b40f385830ed205942d783f10ed20a1c16140618756000c869816d00b215f42c1806103ce046403e83630e810186003801321a605b40f3838d00c200bc5808db304b2007c1e8823f23ca38a415795871d2e0fc410893df035a124c24c8f9306f258bc9a3839b0f3501860f3838d058236cc12c83d1255e4794ac3861707e20a8c0038697085e1264031829f06365a4c86440598006160c0f38059014a05d402e825303f205b486983a500c201ac3b4816500ca16ba035d0d3009e1c44032c1410ca50186bbe94132e0604b41254059800605d41d2805904a6048c21a40598006029200fc01f00b9015e18c8253049e09c201cc56b064900c601281f0805b177c1f4402b84a6) (ReplayFast.packedGroup 5 0xe84000802d2cfe00da007c00505960e3400780190066180428793c91bc21acc1298015004e01e200ac0330c021acc34b9211005200446f0800101d60b2c2af820106f6022401b82a70fba148c409801510aa10e48ae4019800a0b2c00c89bd0c8a1acc013401980320014165800f02720114184836100ee0b9c0f393f90042021c12c400f800a006c015800f04a60b2c10286b3004e0a9c31b8081003900ae00282cb00361acc00789bd004f00142c182332afa027404582f7012d006e322800f801e006600282cb027201ac2c1857d0d56079c21a80350106561c17b861100f9003e1848005059604e41728077006601ec00083a103ce004c2af8437001e076c1cc88110fb6014c00c8159096e00f2007c3611f3a0e94a094005804e003c00281e7001a49ac35d400f83ce003a002c1e7001a00fc002804f20465522002c1e7004e006c00283f11166003404a9548804f079c013400583ce006c006802b22de00bc002803100b900be01d83ad001a08743f083ad2a920b0c6889023009e1a4c060402b83ce003401f81e7003600340008013045a4afc015832b00c6010c03383370672010428c8597046e210c44485b90ad601c40d0401b803600ba02ec06f00b900d601a802e8047008c02e402b8056017203ec07d00b9015e02b805c802f005c191409d8546580204bc2a3043d02561518178812709fc02e40918cae00ba047c05d05460de2046c0171d15022e1b8805c8113343402e4049809200ba042c05d01da00ba041d673005d020615180a280ff0a8c97b407baac600ba03cd3ad00b901de145802e80eb07ec017407384d20172036c10d005d01ae17f802e80cf005c83f406583f200ba02fc115005d016e00b907680a7005c1174043802e4202020c01720d100de00b822a803f005c847401b801a00fc00f81f903f6003402e80010056018c00782c10036580c113973080370eb496f9213003601aa007c00d001d007e006801f00b9009e00b800d00ba010400fc05b0769003e01385a4801b014c007804b00ce51c400682a300ce001c00f8013000200dc0348099065a0cdc19c83670ffa428c5668201000900de033800d0546007c180868900ba017c93580430b3a5864135803680bf003c0338007001a0a8c03d80990712017c0f9401f802e019c003800d003e1c7400b8013000201a407c8366803f005c0338007001e0034151800b00f607cc2db908c801f014c00783ad00da0194039804f06ee0fac00f8f9280e7044408592df2eba0ad41a8804e80cb003c032807304a6180428796ad00b901ce00b806d009e408c7d2406580da0eb4007800d0546498cbae801300ca))) (q (ReplayFast.packedGroup 4 0x24074805b067651c41c4400f80e208ea004c005000e00340f9800b00061014004400d8002000c02c40098b6e010a001c0050186003472e8003204a1c1c18c904f00ae00442a781b52e06325a001c0150006030c00680051cba001c0048de10d560dfc0c3825901e201cc02382fd09aa069484a972c8007030c00680050012378400189bd05c610d400790968013002400ac00500950026004813d001203fc061800d000a3974003837f04b201cc02384d52e5a011c00080130962008c7ec40098186003400180051cba01ac0048035001f024c04d40098186061a002c017000a002403f8014801300140018017001e002405281750a620fb402a9211062200441c88dcd036a051200bc005001e002400c8017002a0194188806d06d5005e002800f0012079c1f6801680330014001800f001202940ba809100ea01941f6834d010a012401a4015801e079c00b400f800a0eac00281e7001e409400a864d030e03c404380190d5604f46f081110705006600a8945001d005600c800505960054102800f204a079c04780508033005400080050596081434b800f204a079c1c68259008e0ef4179861700320564046401981325a4c00f40158c8a003c02f800500da0d2400a902503ce0964043805f02760c141a54015800a004c2af8201009a) (q (ReplayFast.packedGroup 2 0x18c034800b00023974192856b2c05001e004803b0006018c0348257000a001c0f98013001a45bc034800106760cbc1c48a81001d003600280090076000c03180690026018410b800703e6002c3a789a1102a21c44e04009800a000c00480250016397400080e90072019a004c00700060014009800d03e6) (ReplayFast.packedGroup 0 0x90006095c00280070076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39669 : (runProg 6 (evenMask 217) (s39669,get4 s39669 0) p39669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h34 h38 h70 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s39669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R Z7032 u70 70),(R u1 Z3 1)⟩,⟨Z917,(R (R Z4773 u84 84) u96 96),Z917,Z917⟩,⟨(R u104 Z2075 104),Z5613,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u88 Z2892 88),(R Z6304 u28 28),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3774,(R Z7236 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1248,Z5096,Z1248,Z1248⟩,⟨Z2329,Z5778,Z2329,Z2329⟩,⟨(R u63 Z3037 63),Z6608,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u12 Z460 12),Z4152,(R Z7585 u94 94),(R u12 Z460 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5233 u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2530 113),(R Z6011 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3215,Z6744,Z3215,Z3215⟩⟩,⟨⟨Z710,Z4476,Z7795,Z710⟩,⟨Z1809,(R Z5462 u96 96),Z1809,Z1809⟩,⟨Z2685,Z6135,Z2685,Z2685⟩,⟨Z3328,(R (R Z6889 u28 28) u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,Z7080,(R u65 Z29 65)⟩,⟨Z969,Z4821,Z969,Z969⟩,⟨(R u106 Z2116 106),Z5686,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2930 49),(R Z6430 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3849,Z7270,(R u38 Z262 38)⟩,⟨Z1287,Z5134,Z1287,Z1287⟩,⟨(R u38 Z2356 38),Z5834,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3095 u28 28),Z6662,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4210 u84 84) u96 96),(R (R Z7637 u28 28) u94 94),(R u15 Z524 15)⟩,⟨(R Z1494 u94 94),(R (R Z5260 u84 84) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2546 49),(R Z6036 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3239 63),Z6775,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4540 u96 96),(R Z7848 u108 108),(R u15 Z741 15)⟩,⟨Z1838,Z5505,Z1838,Z1838⟩,⟨(R u113 Z2732 113),Z6168,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3420,(R Z6913 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3699,(R Z7126 u94 94),(R u65 Z64 65)⟩,⟨(R u86 Z1052 86),(R Z4856 u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2211,(R Z5715 u96 96),Z2211,Z2211⟩,⟨Z2978,(R (R Z6476 u28 28) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R (R Z7338 u28 28) u108 108),(R u79 Z341 79)⟩,⟨Z1322,Z5154,Z1322,Z1322⟩,⟨Z2390,Z5870,Z2390,Z2390⟩,⟨Z3124,Z6690,Z3124,Z3124⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4328 u96 96),(R (R Z7680 u28 28) u108 108),(R (R u12 Z589 12) u28 28)⟩,⟨Z1553,(R Z5289 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2597 49),(R Z6066 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3258 127),(R (R Z6824 u28 28) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4636,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1919 u102 102),(R Z5541 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2790,(R Z6214 u108 108),Z2790,Z2790⟩,⟨Z3465,(R (R (R Z6971 u28 28) u70 70) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,Z7180,(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z4903,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u12 Z2252 12),(R Z5746 u96 96),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3004,(R Z6519 u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z411 1),(R Z4008 u96 96),Z7396,(R u1 Z411 1)⟩,⟨(R Z1366 u28 28),Z5190,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2478 u40 40),Z5968,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3166 127),(R (R Z6719 u28 28) u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,Z4384,(R (R Z7724 u94 94) u108 108),Z669⟩,⟨(R u38 (R u34 Z1724 34) 38),(R Z5311 u84 84),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨Z2652,(R Z6092 u70 70),Z2652,Z2652⟩,⟨(R u127 Z3291 127),Z6859,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4710,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),Z5578,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),Z6262,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3521,(R Z7001 u70 70),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,Z7040,(R u1 Z12 1)⟩,⟨Z935,(R Z4779 u84 84),Z935,Z935⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5653 u96 96),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u104 Z2899 104),(R Z6330 u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R Z7244 u94 94),(R u1 Z201 1)⟩,⟨Z1262,Z5105,Z1262,Z1262⟩,⟨Z2339,Z5783,Z2339,Z2339⟩,⟨(R u127 Z3051 127),Z6616,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z491,Z4172,Z7604,Z491⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5244 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2534 113),Z6018,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3225 u94 94),(R Z6752 u28 28),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4496,(R Z7809 u108 108),(R (R Z721 u70 70) u94 94)⟩,⟨Z1815,Z5469,Z1815,Z1815⟩,⟨(R Z2695 u84 84),Z6147,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3372,(R Z6895 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R Z7102 u108 108),Z35⟩,⟨Z986,Z4825,Z986,Z986⟩,⟨(R u106 Z2169 106),Z5701,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2946 113),Z6446,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R Z7284 u108 108),(R u15 Z305 15)⟩,⟨Z1295,(R Z5138 u96 96),Z1295,Z1295⟩,⟨(R u38 Z2363 38),Z5857,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3101,Z6670,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z551 79),(R Z4224 u84 84),(R (R Z7641 u28 28) u94 94),(R u79 Z551 79)⟩,⟨Z1499,(R (R Z5265 u84 84) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R Z6042 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3245 63),Z6784,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4552 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1854,Z5524,Z1854,Z1854⟩,⟨(R u113 Z2743 113),Z6184,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3437,(R (R Z6920 u28 28) u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7143,(R u1 Z91 1)⟩,⟨(R u86 Z1059 86),Z4862,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2230,(R Z5728 u96 96),Z2230,Z2230⟩,⟨(R Z2988 u42 42),(R Z6486 u28 28),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z349,Z3883,(R Z7342 u28 28),Z349⟩,⟨Z1329,Z5168,Z1329,Z1329⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5879 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3128 63),Z6702,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4348,(R Z7684 u28 28),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5299 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6071 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3263 127),(R Z6828 u28 28),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4676,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5549,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R Z2800 u102 102),Z6228,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3491,(R (R Z6978 u28 28) u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3758,(R Z7190 u28 28),(R u12 Z146 12)⟩,⟨(R u88 Z1159 88),(R Z5061 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u12 Z2262 12),(R Z5750 u96 96),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u106 Z3008 106),Z6570,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4028,(R Z7430 u28 28),(R u1 Z426 1)⟩,⟨Z1375,(R Z5212 u84 84),Z1375,Z1375⟩,⟨(R Z2503 u108 108),(R Z5982 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3192,(R Z6725 u70 70),Z3192,Z3192⟩⟩,⟨⟨Z681,Z4410,(R Z7728 u94 94),Z681⟩,⟨(R Z1786 u33 33),Z5423,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2664,(R Z6098 u70 70),Z2664,Z2664⟩,⟨(R u127 Z3296 127),(R Z6874 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4724,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2007 104),Z5582,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2855,(R Z6274 u108 108),Z2855,Z2855⟩,⟨Z3540,(R Z7010 u70 70),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7048 u108 108),(R u65 Z21 65)⟩,⟨Z960,(R Z4783 u84 84),Z960,Z960⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z5660 u96 96),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u88 Z2903 88),Z6348,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,Z7257,(R u65 Z232 65)⟩,⟨Z1268,Z5111,Z1268,Z1268⟩,⟨Z2343,Z5787,Z2343,Z2343⟩,⟨(R u127 Z3062 127),Z6622,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4178,Z7621,(R u106 Z503 106)⟩,⟨Z1454,(R Z5248 u84 84),Z1454,Z1454⟩,⟨(R u113 Z2538 113),Z6024,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3229 u94 94),(R Z6759 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4508,Z7815,(R u15 Z727 15)⟩,⟨(R u34 Z1821 34),Z5484,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R Z2699 u84 84),(R Z6152 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3394,(R Z6901 u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3672,(R (R Z7113 u28 28) u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1023,Z4843,Z1023,Z1023⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5705,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u113 Z2955 113),(R (R Z6452 u28 28) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,Z7289,(R u15 Z315 15)⟩,⟨Z1305,(R Z5144 u96 96),Z1305,Z1305⟩,⟨(R u106 Z2375 106),Z5861,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3112,(R Z6676 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R Z562 u76 76),(R Z4240 u84 84),(R Z7657 u28 28),(R Z562 u76 76)⟩,⟨Z1506,(R Z5271 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2571 113),(R Z6051 u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3250 127),Z6809,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4574,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1873 38),Z5531,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2753,(R Z6190 u94 94),Z2753,Z2753⟩,⟨Z3454,(R Z6930 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,Z7161,(R u1 Z104 1)⟩,⟨Z1075,Z4866,Z1075,Z1075⟩,⟨(R Z2238 u108 108),(R Z5738 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2992,(R Z6492 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3980,(R Z7349 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1336 u94 94),Z5180,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5954 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3151 127),Z6710,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4356,(R Z7697 u94 94),(R u79 Z646 79)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5303 u84 84),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2624 113),(R Z6080 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3267 63),(R Z6836 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4688,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1934 38),Z5564,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2814 63),Z6242,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3498,(R (R Z6983 u70 70) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3762,Z7219,(R u12 Z158 12)⟩,⟨Z1181,(R Z5067 u84 84),Z1181,Z1181⟩,⟨Z2313,Z5763,Z2313,Z2313⟩,⟨Z3013,(R Z6584 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R Z7481 u108 108),(R u65 Z440 65)⟩,⟨Z1382,(R Z5220 u84 84),Z1382,Z1382⟩,⟨(R u49 Z2515 49),(R Z5988 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3198,(R Z6729 u70 70),Z3198,Z3198⟩⟩,⟨⟨Z690,Z4456,Z7774,Z690⟩,⟨(R Z1791 u33 33),(R Z5432 u96 96),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2668,Z6104,Z2668,Z2668⟩,⟨Z3318,Z6878,Z3318,Z3318⟩⟩,⟨⟨(R Z886 u22 22),Z4756,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 Z2061 104),Z5586,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2881 u24 24),Z6280,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3557,(R Z7014 u70 70),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7057 u94 94),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z4814,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2110 106),Z5670,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2920 49),Z6414,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,Z7266,(R u65 Z239 65)⟩,⟨Z1282,(R Z5116 u96 96),Z1282,Z1282⟩,⟨Z2348,Z5826,Z2348,Z2348⟩,⟨Z3083,Z6628,Z3083,Z3083⟩⟩,⟨⟨Z512,(R Z4194 u84 84),Z7631,Z512⟩,⟨Z1490,(R Z5255 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R Z6031 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3235 63),Z6763,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4532 u96 96),(R Z7844 u108 108),(R u15 Z732 15)⟩,⟨Z1828,Z5497,Z1828,Z1828⟩,⟨(R u49 Z2717 49),Z6162,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3403,(R Z6908 u70 70),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R Z7117 u28 28),(R u1 Z43 1)⟩,⟨(R Z1046 u22 22),(R Z4851 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,(R Z5711 u96 96),Z2189,Z2189⟩,⟨Z2965,(R Z6463 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R Z7296 u94 94),(R u79 Z328 79)⟩,⟨(R Z1311 u28 28),Z5149,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u106 Z2381 106),Z5865,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3120 u108 108),(R Z6683 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u12 Z583 12),Z4314,(R Z7665 u28 28),(R u12 Z583 12)⟩,⟨Z1513,(R Z5275 u84 84),Z1513,Z1513⟩,⟨(R Z2593 u98 98),(R (R Z6056 u28 28) u70 70),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u127 Z3254 127),Z6817,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4584,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R Z5537 u96 96),Z1911,Z1911⟩,⟨(R Z2775 u22 22),Z6202,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3460,(R (R Z6960 u70 70) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7170,(R u65 Z118 65)⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u94 94),Z4890,(R (R u86 (R Z1127 u70 70) 86) u94 94),(R (R u86 (R Z1127 u70 70) 86) u94 94)⟩,⟨Z2248,(R Z5742 u96 96),Z2248,Z2248⟩,⟨Z2998,(R Z6504 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3992,(R Z7389 u108 108),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1341,Z5186,Z1341,Z1341⟩,⟨Z2454,Z5960,Z2454,Z2454⟩,⟨(R u127 Z3162 127),(R Z6714 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4366,(R Z7708 u94 94),(R u79 Z657 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5307 u84 84),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2635 113),(R Z6086 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3271 63),Z6853,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4698,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1944 38),Z5574,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2834 127),(R Z6250 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3506,(R (R Z6988 u70 70) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z164,Z3767,(R Z7230 u28 28),Z164⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5071 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2319,Z5774,Z2319,Z2319⟩,⟨(R u63 Z3024 63),Z6595,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4130,(R Z7577 u28 28),(R u65 Z449 65)⟩,⟨Z1390,(R Z5225 u84 84),Z1390,Z1390⟩,⟨(R u113 Z2526 113),Z5998,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3208,(R Z6736 u28 28),Z3208,Z3208⟩⟩,⟨⟨Z694,Z4468,(R Z7790 u108 108),Z694⟩,⟨Z1799,(R Z5458 u96 96),Z1799,Z1799⟩,⟨Z2678,Z6120,Z2678,Z2678⟩,⟨Z3324,Z6882,Z3324,Z3324⟩⟩,⟨⟨(R u86 Z907 86),Z4764,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u104 Z2065 104),(R Z5604 u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6290,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3574,(R (R Z7027 u70 70) u108 108),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7034 u70 70),(R u1 Z5 1)⟩,⟨Z922,(R Z4774 u84 84),Z922,Z922⟩,⟨(R u104 Z2076 104),Z5639,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6307 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z194,Z3793,(R Z7237 u28 28),Z194⟩,⟨Z1257,Z5101,Z1257,Z1257⟩,⟨Z2330,Z5779,Z2330,Z2330⟩,⟨(R u127 Z3045 127),(R Z6610 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u12 Z462 12),Z4158,(R Z7586 u94 94),(R u12 Z462 12)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5234 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2531 113),(R Z6012 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3217,Z6745,Z3217,Z3217⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4482,Z7806,(R (R Z718 u70 70) u94 94)⟩,⟨Z1812,(R Z5463 u96 96),Z1812,Z1812⟩,⟨Z2687,Z6136,Z2687,Z2687⟩,⟨Z3351,(R (R Z6890 u70 70) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R Z7095 u28 28),(R u65 Z31 65)⟩,⟨Z973,Z4822,Z973,Z973⟩,⟨Z2125,Z5694,Z2125,Z2125⟩,⟨(R u49 Z2932 49),(R Z6432 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3854,Z7271,(R Z268 u22 22)⟩,⟨Z1288,Z5135,Z1288,Z1288⟩,⟨(R u38 Z2357 38),Z5853,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3096 u28 28),Z6663,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4212 u84 84) u96 96),(R (R (R Z7638 u28 28) u94 94) u108 108),(R u15 Z525 15)⟩,⟨(R Z1495 u94 94),(R (R Z5262 u84 84) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6038 u70 70),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3241 63),Z6777,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4542 u96 96),Z7851,(R u79 Z742 79)⟩,⟨(R Z1843 u40 40),(R Z5510 u96 96),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2733 113),Z6170,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3432,(R Z6914 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,(R Z7127 u94 94),(R u65 Z69 65)⟩,⟨(R u86 Z1053 86),(R Z4857 u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2212,(R Z5716 u96 96),Z2212,Z2212⟩,⟨Z2983,(R Z6479 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R Z7339 u28 28),(R u79 Z343 79)⟩,⟨Z1323,Z5155,Z1323,Z1323⟩,⟨(R u106 Z2393 106),Z5871,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3125 63),Z6691,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R u12 Z590 12) u28 28),Z4332,(R (R Z7681 u28 28) u108 108),(R (R u12 Z590 12) u28 28)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5290 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6067 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3259 127),(R Z6825 u28 28),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4640,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1920 u102 102),Z5545,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u86 Z2792 86),(R Z6216 u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3467,(R (R Z6974 u28 28) u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R Z7183 u108 108),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),(R Z5058 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2259,(R Z5747 u96 96),Z2259,Z2259⟩,⟨(R u106 Z3005 106),(R Z6522 u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4012,(R Z7412 u94 94),(R u1 Z414 1)⟩,⟨Z1369,Z5191,Z1369,Z1369⟩,⟨(R Z2479 u40 40),Z5970,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3175,(R (R Z6720 u70 70) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z671,Z4400,(R (R Z7725 u94 94) u108 108),Z671⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),(R Z5312 u84 84),(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨Z2653,(R Z6094 u70 70),Z2653,Z2653⟩,⟨(R u127 Z3292 127),Z6861,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4712,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),Z5579,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),Z6264,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3524,(R Z7006 u70 70),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3613,(R Z7041 u28 28),(R (R u1 Z18 1) u33 33)⟩,⟨Z940,(R Z4780 u84 84),Z940,Z940⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5655 u96 96),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u88 Z2900 88),Z6338,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R Z7245 u94 94),(R u1 Z206 1)⟩,⟨Z1264,Z5107,Z1264,Z1264⟩,⟨Z2340,Z5784,Z2340,Z2340⟩,⟨(R u127 Z3056 127),Z6618,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4173,Z7606,(R u106 Z492 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5245 u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2535 113),Z6019,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3226 u94 94),(R Z6753 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4498,(R Z7810 u108 108),(R (R Z722 u70 70) u94 94)⟩,⟨Z1817,Z5470,Z1817,Z1817⟩,⟨(R Z2696 u84 84),Z6148,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3375,(R Z6898 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7105,(R u1 Z36 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4827 u96 96),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u106 Z2172 106),Z5702,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2947 113),Z6448,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R Z7285 u108 108),(R u15 Z308 15)⟩,⟨Z1296,(R Z5140 u96 96),Z1296,Z1296⟩,⟨Z2364,Z5858,Z2364,Z2364⟩,⟨Z3106,Z6672,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z555 79),(R Z4230 u84 84),(R (R Z7642 u28 28) u94 94),(R u79 Z555 79)⟩,⟨Z1501,(R (R Z5266 u84 84) u96 96),Z1501,Z1501⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6043 u70 70),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u63 Z3247 63),Z6790,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4560,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1863 104),Z5528,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2744 113),(R Z6186 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3439,(R (R Z6921 u70 70) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,Z7146,(R u1 Z92 1)⟩,⟨Z1063,Z4863,Z1063,Z1063⟩,⟨Z2235,(R Z5729 u96 96),Z2235,Z2235⟩,⟨(R Z2989 u42 42),(R Z6488 u28 28),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z353,Z3885,(R Z7345 u94 94),Z353⟩,⟨Z1330,Z5170,Z1330,Z1330⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5891,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3136 63),Z6703,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4350,(R Z7685 u28 28),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5300 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6072 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3264,(R Z6830 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4680,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5550,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨Z2806,Z6230,Z2806,Z2806⟩,⟨Z3493,(R (R Z6979 u28 28) u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z147,Z3759,(R Z7197 u108 108),Z147⟩,⟨(R u88 Z1161 88),(R (R Z5062 u84 84) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2263 u42 42),(R Z5751 u96 96),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3009,Z6572,Z3009,Z3009⟩⟩,⟨⟨Z429,Z4032,(R Z7441 u94 94),Z429⟩,⟨Z1376,(R Z5214 u84 84),Z1376,Z1376⟩,⟨(R u49 Z2509 49),(R Z5983 u28 28),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3195,(R (R Z6726 u70 70) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z685,(R Z4426 u96 96),(R Z7729 u94 94),Z685⟩,⟨(R Z1787 u33 33),Z5426,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2665,(R Z6099 u70 70),Z2665,Z2665⟩,⟨(R u127 Z3298 127),(R Z6875 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4732,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2009 104),Z5583,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2859,(R Z6275 u108 108),Z2859,Z2859⟩,⟨Z3542,(R (R Z7011 u70 70) u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z7050,(R u65 Z22 65)⟩,⟨Z961,Z4799,Z961,Z961⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z5661 u96 96),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6402 u28 28),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R Z7260 u108 108),(R u65 Z233 65)⟩,⟨Z1273,Z5112,Z1273,Z1273⟩,⟨Z2344,Z5788,Z2344,Z2344⟩,⟨(R u127 Z3063 127),Z6623,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4180,(R Z7624 u108 108),(R u106 Z504 106)⟩,⟨Z1470,(R Z5250 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2539 113),Z6026,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3232 63),Z6760,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4516 u96 96),Z7817,(R u15 Z728 15)⟩,⟨(R u34 Z1822 34),Z5486,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2700,Z6155,Z2700,Z2700⟩,⟨Z3395,(R Z6904 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R Z7114 u28 28),(R u1 Z40 1)⟩,⟨Z1037,Z4847,Z1037,Z1037⟩,⟨(R (R u106 Z2185 106) u108 108),Z5706,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u113 Z2956 113),(R Z6458 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3866,Z7290,(R u15 Z317 15)⟩,⟨Z1306,(R Z5145 u96 96),Z1306,Z1306⟩,⟨Z2377,Z5862,Z2377,Z2377⟩,⟨Z3115,(R Z6678 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u12 Z569 12),(R Z4242 u84 84),(R Z7658 u28 28),(R u12 Z569 12)⟩,⟨Z1507,(R Z5272 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2572 113),(R Z6052 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3251 127),(R Z6813 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4576,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1874 38),(R Z5532 u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 Z2756 38),(R Z6192 u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3455,(R (R Z6934 u28 28) u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3725,(R Z7165 u108 108),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4867,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2240 u108 108),(R Z5739 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u106 Z2994 106),(R Z6498 u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3982 u84 84),(R Z7350 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1337 u94 94),Z5181,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5955 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3152 127),Z6711,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4358,(R Z7702 u94 94),(R u79 Z647 79)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5304 u84 84),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2632 113),(R (R Z6082 u70 70) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3268 63),(R Z6837 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4692,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z5565,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u63 Z2815 63),Z6244,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3500,(R (R Z6984 u70 70) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3763,(R Z7222 u108 108),(R u12 Z159 12)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5068 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2316,Z5765,Z2316,Z2316⟩,⟨Z3018,Z6587,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),Z4044,(R (R Z7567 u28 28) u94 94),(R u65 Z441 65)⟩,⟨Z1387,(R Z5221 u84 84),Z1387,Z1387⟩,⟨(R u49 Z2518 49),Z5994,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3199,(R Z6730 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z691,Z4458,Z7775,Z691⟩,⟨Z1796,(R Z5443 u96 96),Z1796,Z1796⟩,⟨Z2669,Z6106,Z2669,Z2669⟩,⟨Z3319,Z6879,Z3319,Z3319⟩⟩,⟨⟨(R Z887 u22 22),(R Z4757 u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2062 104),(R Z5587 u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6282,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3560,(R Z7015 u70 70),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7065,(R u65 Z26 65)⟩,⟨(R Z965 u84 84),(R Z4815 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2112 106),Z5671,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2921 49),Z6416,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3842,(R Z7267 u108 108),(R Z244 u70 70)⟩,⟨Z1283,Z5123,Z1283,Z1283⟩,⟨(R u38 Z2350 38),Z5828,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3085,(R Z6654 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4202 u84 84),Z7632,(R u15 (R u12 Z513 12) 15)⟩,⟨Z1491,(R Z5256 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2543 49),(R Z6032 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3236 63),(R Z6767 u28 28),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4534 u96 96),(R Z7845 u108 108),(R u15 Z735 15)⟩,⟨(R u34 Z1832 34),Z5498,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2719 49),Z6163,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3412,(R Z6909 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3686,(R Z7120 u94 94),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1048 u22 22),(R Z4853 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2191,(R Z5712 u96 96),Z2191,Z2191⟩,⟨Z2966,(R Z6464 u28 28),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R Z7321 u94 94),(R u79 Z331 79)⟩,⟨Z1316,Z5151,Z1316,Z1316⟩,⟨Z2384,Z5867,Z2384,Z2384⟩,⟨(R Z3121 u108 108),(R Z6684 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4320,(R Z7676 u28 28),(R (R u12 Z586 12) u28 28)⟩,⟨Z1516,(R Z5276 u84 84),Z1516,Z1516⟩,⟨Z2594,(R (R Z6058 u70 70) u94 94),Z2594,Z2594⟩,⟨(R u127 Z3255 127),(R (R Z6818 u28 28) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4588,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,(R Z5538 u96 96),Z1912,Z1912⟩,⟨Z2781,Z6204,Z2781,Z2781⟩,⟨Z3462,(R Z6965 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7172,(R u65 Z126 65)⟩,⟨Z1129,Z4892,Z1129,Z1129⟩,⟨(R u12 Z2249 12),(R Z5743 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u106 Z3001 106),(R Z6512 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4000,(R Z7390 u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1356,Z5187,Z1356,Z1356⟩,⟨(R Z2475 u40 40),Z5962,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3163 127),(R Z6715 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4368,(R Z7710 u94 94),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5308 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6087 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3272 63),Z6854,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4700,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5575,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2837 127),(R Z6252 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3510,(R (R Z6989 u70 70) u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3769,(R (R Z7233 u28 28) u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5072 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2326,Z5775,Z2326,Z2326⟩,⟨(R u63 Z3025 63),Z6596,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R Z7580 u94 94),(R u65 Z450 65)⟩,⟨Z1392,(R Z5227 u84 84),Z1392,Z1392⟩,⟨(R u113 Z2527 113),Z6000,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3209,(R Z6737 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z695,(R Z4469 u96 96),Z7792,Z695⟩,⟨Z1800,(R Z5459 u96 96),Z1800,Z1800⟩,⟨Z2679,(R Z6122 u28 28),Z2679,Z2679⟩,⟨Z3325,Z6883,Z3325,Z3325⟩⟩,⟨⟨(R u86 Z908 86),Z4766,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u104 Z2066 104),(R Z5605 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2886,Z6292,Z2886,Z2886⟩,⟨Z3575,(R (R Z7028 u70 70) u108 108),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R Z7036 u70 70),(R u1 Z6 1)⟩,⟨Z923,(R Z4776 u84 84),Z923,Z923⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5643,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u104 Z2897 104),(R Z6308 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z199 1),Z3794,(R Z7240 u94 94),(R u1 Z199 1)⟩,⟨Z1259,Z5103,Z1259,Z1259⟩,⟨Z2331,Z5780,Z2331,Z2331⟩,⟨(R u127 Z3049 127),(R Z6611 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u12 Z471 12),Z4160,(R Z7587 u94 94),(R u12 Z471 12)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5236 u84 84) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2532 113),Z6014,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3220,Z6746,Z3220,Z3220⟩⟩,⟨⟨(R Z719 u70 70),Z4492,Z7807,(R Z719 u70 70)⟩,⟨Z1813,Z5465,Z1813,Z1813⟩,⟨Z2690,Z6139,Z2690,Z2690⟩,⟨Z3352,(R Z6892 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7096 u94 94),(R u65 Z32 65)⟩,⟨Z974,Z4823,Z974,Z974⟩,⟨Z2135,Z5697,Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z6438,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z3858,(R Z7278 u108 108),Z300⟩,⟨Z1293,Z5136,Z1293,Z1293⟩,⟨Z2358,Z5854,Z2358,Z2358⟩,⟨(R Z3097 u28 28),Z6667,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4213 u84 84),(R (R Z7639 u28 28) u94 94),(R u15 Z531 15)⟩,⟨(R Z1496 u94 94),(R (R Z5263 u84 84) u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2548 49),(R Z6039 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3243 63),Z6778,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4544 u96 96),Z7852,(R u79 Z743 79)⟩,⟨(R u104 Z1850 104),(R Z5521 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2738 113),Z6172,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3434,(R Z6915 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3704,Z7137,(R (R Z87 u70 70) u98 98)⟩,⟨(R u86 Z1057 86),(R Z4858 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2214,(R Z5726 u96 96),Z2214,Z2214⟩,⟨(R Z2986 u42 42),(R Z6482 u28 28),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R Z7340 u28 28),(R u79 Z344 79)⟩,⟨Z1324,Z5156,Z1324,Z1324⟩,⟨(R Z2398 u102 102),Z5872,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3126 63),Z6695,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R u12 Z591 12) u28 28),Z4340,(R Z7682 u28 28),(R (R u12 Z591 12) u28 28)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5291 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2606 49),(R Z6068 u70 70),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3260 127),(R Z6826 u28 28),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4644,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1922 u102 102),Z5547,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u86 Z2794 86),Z6219,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3488,(R (R Z6976 u28 28) u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3749,Z7184,Z139⟩,⟨(R u88 Z1156 88),(R Z5059 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u12 Z2260 12),(R Z5748 u96 96),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3006,(R Z6528 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z415 1),Z4018,(R (R Z7423 u28 28) u94 94),(R u1 Z415 1)⟩,⟨Z1370,Z5192,Z1370,Z1370⟩,⟨(R u104 Z2494 104),Z5978,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3177,(R Z6722 u70 70),Z3177,Z3177⟩⟩,⟨⟨Z676,Z4405,(R (R Z7726 u94 94) u108 108),Z676⟩,⟨Z1765,(R Z5420 u96 96),Z1765,Z1765⟩,⟨Z2658,(R Z6095 u70 70),Z2658,Z2658⟩,⟨(R u127 Z3293 127),(R Z6869 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4716,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),Z5580,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2850 127),Z6270,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3525,(R Z7007 u70 70),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7042 u94 94),(R u65 Z19 65)⟩,⟨Z941,(R Z4781 u84 84),Z941,Z941⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5658 u96 96),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6339,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z207 1),Z3826,(R Z7246 u94 94),(R u1 Z207 1)⟩,⟨Z1265,Z5109,Z1265,Z1265⟩,⟨Z2341,Z5785,Z2341,Z2341⟩,⟨(R u127 Z3057 127),Z6619,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4174,Z7609,(R u106 Z495 106)⟩,⟨Z1447,(R Z5246 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2536 113),Z6022,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3227 u94 94),Z6755,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4500,(R Z7811 u108 108),(R (R Z723 u70 70) u94 94)⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨(R Z2697 u84 84),(R Z6150 u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3392,(R Z6899 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,Z7106,(R u1 Z37 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4838 u96 96),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u106 Z2181 106),Z5703,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2952 113),(R (R Z6450 u28 28) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3862,(R Z7286 u108 108),(R u15 Z309 15)⟩,⟨Z1297,(R Z5142 u96 96),Z1297,Z1297⟩,⟨(R u38 Z2368 38),Z5859,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3108,(R Z6674 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),(R Z4234 u84 84),(R (R Z7655 u28 28) u108 108),(R u79 Z556 79)⟩,⟨Z1503,(R (R Z5267 u84 84) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2568 113),(R Z6044 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3248 127),Z6791,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4568,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5529,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u113 Z2745 113),(R Z6187 u28 28),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3451,(R Z6924 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3721,Z7149,(R u1 Z100 1)⟩,⟨Z1064,Z4864,Z1064,Z1064⟩,⟨(R Z2236 u108 108),(R Z5730 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2990 u42 42),(R Z6490 u28 28),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z354,Z3886,(R Z7347 u94 94),Z354⟩,⟨Z1334,Z5171,Z1334,Z1334⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5922,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3138 63),Z6704,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4352,(R Z7686 u28 28),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5301 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6078 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3265 63),(R (R Z6834 u94 94) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4684,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5562,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u63 Z2808 63),Z6232,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3495,(R (R Z6980 u28 28) u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z148,Z3760,(R Z7215 u28 28),Z148⟩,⟨(R u88 Z1162 88),(R Z5063 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2295,(R Z5752 u96 96),Z2295,Z2295⟩,⟨(R u106 Z3010 106),Z6580,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4036,Z7458,(R u65 Z434 65)⟩,⟨Z1377,(R Z5218 u84 84),Z1377,Z1377⟩,⟨(R u49 Z2511 49),(R Z5984 u28 28),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3196,(R Z6727 u70 70),Z3196,Z3196⟩⟩,⟨⟨Z688,(R Z4428 u96 96),(R Z7730 u94 94),Z688⟩,⟨(R Z1788 u33 33),Z5427,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2666,(R Z6100 u70 70),Z2666,Z2666⟩,⟨(R Z3316 u96 96),(R Z6876 u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4751 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2010 104),Z5584,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2870,(R Z6276 u108 108),Z2870,Z2870⟩,⟨Z3543,(R Z7012 u70 70),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7051,(R u65 Z23 65)⟩,⟨Z962,Z4803,Z962,Z962⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z5662 u96 96),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6404 u28 28),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,Z7261,(R u65 Z237 65)⟩,⟨Z1274,Z5113,Z1274,Z1274⟩,⟨Z2345,Z5823,Z2345,Z2345⟩,⟨Z3068,Z6624,Z3068,Z3068⟩⟩,⟨⟨(R u106 Z505 106),Z4184,(R Z7625 u108 108),(R u106 Z505 106)⟩,⟨Z1471,(R Z5253 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2540 113),Z6028,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3233 63),Z6761,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4524 u96 96),(R Z7835 u108 108),(R u15 Z730 15)⟩,⟨Z1826,Z5487,Z1826,Z1826⟩,⟨(R u49 Z2706 49),Z6158,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3397,(R (R Z6905 u28 28) u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R Z7115 u28 28),(R u1 Z41 1)⟩,⟨(R Z1044 u22 22),Z4848,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5707,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u113 Z2958 113),(R Z6460 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3868,Z7291,(R u15 Z318 15)⟩,⟨Z1307,(R Z5146 u96 96),Z1307,Z1307⟩,⟨Z2378,Z5863,Z2378,Z2378⟩,⟨(R Z3118 u108 108),(R Z6679 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u12 Z578 12),(R Z4244 u84 84),(R (R Z7662 u28 28) u108 108),(R u12 Z578 12)⟩,⟨Z1510,(R Z5273 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2574 113),(R (R Z6054 u28 28) u70 70),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3252 127),Z6815,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4577,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1879 38),(R Z5534 u96 96),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2764,Z6198,Z2764,Z2764⟩,⟨Z3456,(R (R Z6941 u70 70) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,(R Z7166 u108 108),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4877,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2241,(R Z5740 u96 96),Z2241,Z2241⟩,⟨Z2995,(R Z6500 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3984 u84 84),(R Z7351 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1339 u94 94),Z5183,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5956 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3153 127),Z6712,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4362,(R Z7706 u94 94),(R u79 Z648 79)⟩,⟨(R Z1629 u28 28),(R Z5305 u84 84),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2633 113),(R (R Z6083 u70 70) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3269 63),(R Z6838 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4694,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z5572,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u63 Z2820 63),(R Z6246 u28 28),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3501,(R (R Z6986 u70 70) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z160,Z3764,Z7226,Z160⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5069 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2317,Z5766,Z2317,Z2317⟩,⟨(R u63 Z3019 63),Z6590,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4048,(R Z7574 u28 28),(R u65 Z446 65)⟩,⟨Z1388,(R Z5223 u84 84),Z1388,Z1388⟩,⟨(R u49 (R Z2524 u33 33) 49),Z5995,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3200,Z6731,Z3200,Z3200⟩⟩,⟨⟨Z692,Z4460,(R Z7788 u108 108),Z692⟩,⟨Z1797,(R Z5454 u96 96),Z1797,Z1797⟩,⟨Z2670,Z6108,Z2670,Z2670⟩,⟨Z3320,Z6880,Z3320,Z3320⟩⟩,⟨⟨Z888,Z4758,Z888,Z888⟩,⟨(R u104 Z2063 104),(R Z5598 u96 96),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6286,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3564,(R Z7025 u70 70),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7066,(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z4816,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2113 106),Z5683,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2926 49),Z6420,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3847,Z7268,(R u38 Z251 38)⟩,⟨Z1285,(R Z5127 u96 96),Z1285,Z1285⟩,⟨Z2351,Z5832,Z2351,Z2351⟩,⟨(R Z3093 u28 28),(R Z6655 u108 108),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4206 u84 84),(R (R Z7634 u28 28) u94 94),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1492,(R Z5257 u84 84),Z1492,Z1492⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6034 u70 70),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3237 63),(R Z6768 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4536 u96 96),(R Z7846 u108 108),(R u15 Z737 15)⟩,⟨(R u34 Z1833 34),Z5503,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2727 113),Z6164,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3417,(R Z6911 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3688,(R (R Z7123 u94 94) u108 108),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1049,(R Z4854 u96 96),Z1049,Z1049⟩,⟨Z2193,(R Z5713 u96 96),Z2193,Z2193⟩,⟨Z2972,(R Z6472 u28 28),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z335 79),Z3877,(R Z7327 u108 108),(R u79 Z335 79)⟩,⟨Z1317,Z5152,Z1317,Z1317⟩,⟨(R u106 Z2386 106),Z5868,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3122 u108 108),(R Z6686 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u12 Z587 12),Z4322,(R (R Z7678 u28 28) u108 108),(R u12 Z587 12)⟩,⟨Z1519,(R Z5287 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2595 49),(R (R Z6059 u70 70) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3256 127),(R Z6820 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4628,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1913,(R Z5539 u96 96),Z1913,Z1913⟩,⟨(R u86 Z2783 86),Z6210,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3463,(R (R Z6966 u70 70) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,(R Z7176 u28 28),(R u65 Z127 65)⟩,⟨Z1141,Z4894,Z1141,Z1141⟩,⟨Z2250,(R Z5744 u96 96),Z2250,Z2250⟩,⟨Z3002,(R (R Z6514 u94 94) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4002,Z7392,(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1362 u28 28),Z5188,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2476 u40 40),Z5964,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3164 127),(R Z6716 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4377 u96 96),(R Z7711 u94 94),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R Z6088 u70 70),Z2645,Z2645⟩,⟨(R u63 Z3273 63),Z6855,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z811,Z4704,Z811,Z811⟩,⟨Z1977,Z5576,Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6258,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3512,(R (R Z6990 u70 70) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3771,(R Z7234 u28 28),(R Z190 u84 84)⟩,⟨Z1235,(R Z5091 u96 96),Z1235,Z1235⟩,⟨Z2327,Z5776,Z2327,Z2327⟩,⟨(R u63 Z3031 63),Z6598,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4146 u96 96),(R (R Z7583 u94 94) u108 108),(R u65 Z452 65)⟩,⟨Z1393,(R Z5231 u84 84),Z1393,Z1393⟩,⟨(R u113 Z2528 113),Z6007,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3211,Z6739,Z3211,Z3211⟩⟩,⟨⟨Z697,(R Z4470 u96 96),Z7793,Z697⟩,⟨Z1801,(R Z5460 u96 96),Z1801,Z1801⟩,⟨Z2681,(R Z6124 u28 28),Z2681,Z2681⟩,⟨Z3326,(R Z6886 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u86 Z909 86),Z4767,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u104 Z2073 104),(R Z5607 u96 96),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2888 104),(R Z6302 u28 28),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3577,(R (R Z7029 u70 70) u108 108),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7037,(R u1 Z9 1)⟩,⟨Z934,(R Z4778 u84 84),Z934,Z934⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5647,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u88 Z2898 88),Z6314,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R (R Z7243 u94 94) u108 108),(R u1 Z200 1)⟩,⟨Z1260,(R Z5104 u96 96),Z1260,Z1260⟩,⟨Z2338,Z5782,Z2338,Z2338⟩,⟨(R u127 Z3050 127),Z6615,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4168,(R Z7600 u108 108),(R Z484 u42 42)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5243 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2533 113),Z6016,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3224,Z6751,Z3224,Z3224⟩⟩,⟨⟨(R Z720 u94 94),Z4494,(R Z7808 u108 108),(R Z720 u94 94)⟩,⟨Z1814,Z5467,Z1814,Z1814⟩,⟨Z2694,Z6140,Z2694,Z2694⟩,⟨Z3357,(R Z6893 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7099,(R u65 Z34 65)⟩,⟨Z980,Z4824,Z980,Z980⟩,⟨(R u106 Z2168 106),Z5698,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2943 113),Z6444,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3859,(R Z7283 u108 108),(R u15 Z302 15)⟩,⟨Z1294,Z5137,Z1294,Z1294⟩,⟨(R u38 Z2362 38),Z5855,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3099,Z6668,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),(R Z4216 u84 84),(R (R Z7640 u28 28) u94 94),(R u79 Z550 79)⟩,⟨(R Z1497 u94 94),(R (R Z5264 u84 84) u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6040 u70 70),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3244 63),(R Z6781 u28 28),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4548 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1851 104),Z5522,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2739 113),Z6182,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3436,(R Z6916 u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z88,Z3706,Z7142,Z88⟩,⟨(R u86 Z1058 86),Z4860,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2229,(R Z5727 u96 96),Z2229,Z2229⟩,⟨Z2987,(R Z6483 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R Z7341 u28 28),(R u79 Z346 79)⟩,⟨Z1328,Z5166,Z1328,Z1328⟩,⟨Z2401,Z5874,Z2401,Z2401⟩,⟨(R u63 Z3127 63),Z6696,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,Z4346,(R Z7683 u28 28),Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5298 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2607 49),(R Z6070 u70 70),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3261 127),(R Z6827 u28 28),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4648,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z5548,Z1923,Z1923⟩,⟨(R u86 Z2797 86),Z6222,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3489,(R (R (R Z6977 u28 28) u70 70) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7186,Z141⟩,⟨(R u88 Z1158 88),(R Z5060 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u12 Z2261 12),(R Z5749 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u106 Z3007 106),(R Z6532 u94 94),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4020,(R (R Z7429 u28 28) u108 108),(R u1 Z424 1)⟩,⟨Z1371,(R (R Z5211 u84 84) u96 96),Z1371,Z1371⟩,⟨(R u104 Z2495 104),Z5980,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3190,(R Z6723 u70 70),Z3190,Z3190⟩⟩,⟨⟨Z679,Z4408,(R Z7727 u94 94),Z679⟩,⟨Z1770,Z5421,Z1770,Z1770⟩,⟨Z2660,(R Z6096 u70 70),Z2660,Z2660⟩,⟨(R u127 Z3295 127),Z6872,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4720,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2006 104),Z5581,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2852 127),Z6272,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3536,(R Z7008 u70 70),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7045,(R u65 Z20 65)⟩,⟨Z943,(R Z4782 u84 84),Z943,Z943⟩,⟨Z2083,(R Z5659 u96 96),Z2083,Z2083⟩,⟨(R u104 Z2902 104),Z6344,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3827,(R Z7247 u94 94),(R u1 Z213 1)⟩,⟨Z1267,Z5110,Z1267,Z1267⟩,⟨Z2342,Z5786,Z2342,Z2342⟩,⟨(R u127 Z3061 127),Z6620,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z502,Z4176,Z7611,Z502⟩,⟨Z1452,(R (R Z5247 u84 84) u96 96),Z1452,Z1452⟩,⟨(R u113 Z2537 113),Z6023,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3228 u94 94),Z6756,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4502,Z7813,(R u15 Z726 15)⟩,⟨(R u34 Z1820 34),Z5472,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R Z2698 u84 84),(R Z6151 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3393,(R Z6900 u70 70),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R (R Z7107 u28 28) u94 94),(R u1 Z38 1)⟩,⟨(R (R Z996 u24 24) u28 28),Z4839,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5704,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u113 Z2953 113),(R (R Z6451 u28 28) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3863,Z7287,(R u15 Z314 15)⟩,⟨Z1298,(R Z5143 u96 96),Z1298,Z1298⟩,⟨(R Z2371 u42 42),Z5860,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3110,(R Z6675 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z557 79),(R Z4237 u84 84),(R Z7656 u28 28),(R u79 Z557 79)⟩,⟨Z1504,(R Z5269 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2569 113),(R Z6050 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3249 127),Z6792,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4572,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨Z2750,(R Z6188 u28 28),Z2750,Z2750⟩,⟨Z3452,(R Z6929 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,Z7150,(R u1 Z101 1)⟩,⟨Z1065,Z4865,Z1065,Z1065⟩,⟨(R Z2237 u108 108),(R Z5731 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2991 u42 42),(R Z6491 u28 28),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z375 u40 40),Z3978,(R (R Z7348 u94 94) u108 108),(R Z375 u40 40)⟩,⟨(R Z1335 u94 94),Z5179,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5934 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3140 63),Z6706,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4354,(R Z7687 u28 28),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5302 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6079 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3266 63),(R Z6835 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4685,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1933 38),Z5563,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2811 63),Z6234,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3496,(R (R Z6981 u28 28) u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3761,(R Z7216 u94 94),(R u12 Z152 12)⟩,⟨(R u88 Z1165 88),(R Z5065 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2300,Z5762,Z2300,Z2300⟩,⟨(R u106 Z3011 106),(R Z6583 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4038,(R Z7480 u108 108),(R u65 Z437 65)⟩,⟨Z1381,(R Z5219 u84 84),Z1381,Z1381⟩,⟨(R u49 Z2514 49),(R Z5986 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3197,(R Z6728 u70 70),Z3197,Z3197⟩⟩,⟨⟨Z689,Z4432,(R Z7731 u94 94),Z689⟩,⟨(R Z1789 u33 33),Z5429,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2667,Z6102,Z2667,Z2667⟩,⟨Z3317,(R Z6877 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z864,Z4754,Z864,Z864⟩,⟨Z2029,Z5585,Z2029,Z2029⟩,⟨(R Z2880 u40 40),Z6278,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3553,(R Z7013 u70 70),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7052,(R u65 Z24 65)⟩,⟨Z963,Z4809,Z963,Z963⟩,⟨(R (R Z2108 u33 33) u42 42),Z5669,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨Z2912,(R Z6408 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z3831,Z7262,(R u65 Z238 65)⟩,⟨Z1280,Z5114,Z1280,Z1280⟩,⟨Z2347,Z5824,Z2347,Z2347⟩,⟨Z3071,Z6626,Z3071,Z3071⟩⟩,⟨⟨(R Z506 u76 76),Z4188,(R Z7626 u108 108),(R Z506 u76 76)⟩,⟨Z1473,(R Z5254 u84 84),Z1473,Z1473⟩,⟨Z2541,(R Z6030 u70 70),Z2541,Z2541⟩,⟨(R u63 Z3234 63),Z6762,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4529 u96 96),(R Z7843 u108 108),(R u15 Z731 15)⟩,⟨Z1827,Z5495,Z1827,Z1827⟩,⟨(R u49 Z2707 49),Z6161,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3399,(R (R Z6906 u70 70) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3682,(R Z7116 u28 28),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1045 u22 22),(R Z4849 u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z5709 u96 96),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z2961,(R Z6462 u28 28),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),Z3873,Z7292,(R u15 Z320 15)⟩,⟨Z1308,(R Z5147 u96 96),Z1308,Z1308⟩,⟨(R u106 Z2380 106),Z5864,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3119,(R Z6682 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u12 Z580 12),(R Z4246 u84 84),(R Z7663 u28 28),(R u12 Z580 12)⟩,⟨Z1512,(R Z5274 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2576 113),(R (R Z6055 u28 28) u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3253 127),Z6816,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4580,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1897 u33 33),(R Z5536 u96 96),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u38 Z2767 38),Z6200,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3458,(R (R Z6959 u28 28) u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,Z7168,(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4879,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2247,(R Z5741 u96 96),Z2247,Z2247⟩,⟨(R u106 Z2997 106),(R Z6503 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3990,(R Z7352 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1340 u94 94),Z5184,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5958,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3154 127),(R Z6713 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4364,(R (R Z7707 u94 94) u108 108),(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),(R Z5306 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z6084 u70 70) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3270 63),(R Z6851 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4696,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z5573,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u63 Z2826 63),(R Z6248 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3505,(R (R (R Z6987 u70 70) u94 94) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3765,(R (R Z7227 u28 28) u94 94),(R u12 Z161 12)⟩,⟨(R u88 Z1218 88),(R Z5070 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2318,Z5767,Z2318,Z2318⟩,⟨(R u63 Z3023 63),Z6591,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4122 u84 84),(R Z7576 u28 28),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z5224 u84 84) u96 96),Z1389,Z1389⟩,⟨(R u113 Z2525 113),Z5996,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3201,Z6732,Z3201,Z3201⟩⟩,⟨⟨Z693,Z4464,(R Z7789 u108 108),Z693⟩,⟨Z1798,(R Z5456 u96 96),Z1798,Z1798⟩,⟨Z2671,Z6118,Z2671,Z2671⟩,⟨Z3323,Z6881,Z3323,Z3323⟩⟩,⟨⟨(R Z889 u22 22),Z4762,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2064 104),(R Z5603 u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6288,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3572,(R Z7026 u70 70),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7070 u28 28),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z4818,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2115 106),Z5685,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2929 49),Z6428,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u38 Z260 38),Z3848,Z7269,(R u38 Z260 38)⟩,⟨Z1286,Z5128,Z1286,Z1286⟩,⟨Z2352,Z5833,Z2352,Z2352⟩,⟨(R Z3094 u28 28),(R Z6656 u108 108),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4209 u84 84) u96 96),(R (R Z7635 u28 28) u94 94),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1493,(R (R Z5258 u84 84) u96 96),Z1493,Z1493⟩,⟨(R u49 Z2545 49),(R Z6035 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3238 63),(R Z6774 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4538 u96 96),(R Z7847 u108 108),(R u15 Z739 15)⟩,⟨(R u34 Z1834 34),Z5504,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2731 113),Z6166,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3418,(R (R Z6912 u70 70) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R Z7125 u94 94),(R u65 Z63 65)⟩,⟨(R u86 Z1051 86),(R Z4855 u96 96),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2210,(R Z5714 u96 96),Z2210,Z2210⟩,⟨Z2976,(R (R Z6474 u28 28) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R (R Z7332 u28 28) u94 94),(R u79 Z340 79)⟩,⟨Z1318,Z5153,Z1318,Z1318⟩,⟨(R u106 Z2387 106),Z5869,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3123 u108 108),(R Z6688 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R u12 Z588 12) u28 28),(R Z4326 u96 96),(R (R Z7679 u28 28) u108 108),(R (R u12 Z588 12) u28 28)⟩,⟨(R Z1526 u22 22),(R Z5288 u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2596 49),(R (R Z6060 u70 70) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3257 127),(R Z6821 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨(R Z1918 u102 102),(R Z5540 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u86 Z2788 86),Z6212,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3464,(R Z6970 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,(R Z7177 u94 94),(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),Z4899,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u12 Z2251 12),(R Z5745 u96 96),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u106 Z3003 106),(R (R Z6516 u94 94) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z406,(R Z4006 u96 96),Z7395,Z406⟩,⟨(R Z1364 u28 28),Z5189,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2477,Z5966,Z2477,Z2477⟩,⟨(R u127 Z3165 127),(R Z6718 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4380 u96 96),(R Z7720 u94 94),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5310 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R Z6091 u70 70),Z2647,Z2647⟩,⟨(R u63 Z3274 63),(R Z6858 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4708,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1999 u40 40),Z5577,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2846 127),Z6260,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3517,(R (R Z6991 u70 70) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3773,(R Z7235 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1236,Z5094,Z1236,Z1236⟩,⟨Z2328,Z5777,Z2328,Z2328⟩,⟨(R u63 Z3035 63),Z6600,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z459,(R Z4148 u96 96),(R Z7584 u94 94),Z459⟩,⟨Z1424,(R Z5232 u84 84),Z1424,Z1424⟩,⟨(R u113 Z2529 113),Z6008,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3214,Z6742,Z3214,Z3214⟩⟩,⟨⟨Z704,(R Z4472 u96 96),Z7794,Z704⟩,⟨Z1808,(R Z5461 u96 96),Z1808,Z1808⟩,⟨Z2684,(R Z6128 u94 94),Z2684,Z2684⟩,⟨Z3327,(R Z6888 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R Z914 u84 84),(R Z4770 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2074 104),Z5611,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u88 Z2889 88),(R Z6303 u28 28),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3578,(R (R Z7030 u70 70) u108 108),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39669 ok39669)
