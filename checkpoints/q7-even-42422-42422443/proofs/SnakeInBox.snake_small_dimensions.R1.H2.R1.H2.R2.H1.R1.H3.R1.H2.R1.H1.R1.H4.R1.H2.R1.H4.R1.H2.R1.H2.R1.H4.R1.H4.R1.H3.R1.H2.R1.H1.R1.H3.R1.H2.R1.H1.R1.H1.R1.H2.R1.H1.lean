import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33939 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506479) (lf 7453367401470543560740) (lf 155653)) (node (lf 1368227) (lf 116561319460936) (lf 1368227) (lf 1368227)) (node (lf 5436432397) (lf 12482723884) (lf 5436432397) (lf 5436432397)) (node (lf 62129454227497) (lf 90169349013516) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 702640716170477700) (lf 3260771) (lf 936856480001851440) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 1008885487811002384) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361361107) (lf 95662746697774) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192074449) (lf 127554758180906) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108525670533) (lf 878301993096364056) (lf 9003056051943247773766) (lf 117108525670533)) (node (lf 1499191) (lf 83568118792216) (lf 1499191) (lf 1499191)) (node (lf 123159665344664) (lf 123151745400904) (lf 123159665344664) (lf 123159665344664)) (node (lf 136905775554793) (lf 7231790286609372577804) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280076) (lf 119859854393388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150198940) (lf 92363808931880) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827031) (lf 1004410478438940684) (lf 1827031) (lf 1827031)) (node (lf 137455464202462) (lf 1044912086612508684) (lf 137455464202462) (lf 137455464202462)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1098968476817391652) (lf 1597587)) (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 7315628045) (lf 1116992771199516716) (lf 7315628045) (lf 7315628045)) (node (lf 9150666052579048063144) (lf 93468420816916) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222791) (lf 3342709) (lf 1044956066809086000) (lf 11745222791)) (node (lf 59926672416805) (lf 138548129792016) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734814781461) (lf 119858981978166) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 115460666966066) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282175639) (lf 10469531676) (lf 990906274479308880) (lf 12282175639)) (node (lf 1107986675685179542) (lf 9298167903037351002136) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8191345281055680184474) (lf 1008926169741606990) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266907) (lf 6272640659568023879692) (lf 8255266907) (lf 8255266907))) (node (node (lf 8117288054694580748428) (lf 981891932828155950) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 11274879016) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 122606552743972) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 1098959680723877908) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 990885382684278826) (lf 4764852231)) (node (lf 1384489) (lf 83572547584016) (lf 1384489) (lf 1384489)) (node (lf 44535523123217) (lf 136347495546924) (lf 44535523123217) (lf 44535523123217)) (node (lf 68726792478765) (lf 11006246948) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114359947894924) (lf 3359103) (lf 1098979471933669432) (lf 114359947894924)) (node (lf 91277957943849737030778894) (lf 756688305114120216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832803989) (lf 16107044936) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028069) (lf 120959433146436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893333) (lf 13087604776) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424628641944) (lf 1008892084880769052) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725987057749) (lf 11006631972) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 76973062094860) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319063) (lf 14228676692) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 1080956277062434856) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 122606687453222) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 9002956945263654748180) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624254603) (lf 3473751) (lf 9002947950159027896362) (lf 13624254603)) (node (lf 128104447402149) (lf 92368640737296) (lf 128104447402149) (lf 128104447402149)) (node (lf 16107962577) (lf 1135039055815114796) (lf 16107962577) (lf 16107962577)) (node (lf 16175194287) (lf 103365233573926) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 878301992559493136) (lf 8117513256112264724548) (lf 14161240211)) (node (lf 62125695672361) (lf 8264925054926368129048) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134423) (lf 131955757547606) (lf 14430134423) (lf 14430134423)) (node (lf 16712130803) (lf 120960238452816) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 360483) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 136349911810076) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890928797) (lf 14966997074) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056891) (lf 8560172032700990390284) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 16912769148) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857751474246) (lf 9298140890235679752232) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 7449927719) (lf 1099000917779185732) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 765702103854563364) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 882795694166409252) (lf 1138821)) (node (lf 55528357437477) (lf 131952334995528) (lf 55528357437477) (lf 55528357437477)) (node (lf 7315628107) (lf 14362001452) (lf 7315628107) (lf 7315628107)) (node (lf 62129453998121) (lf 101164465455116) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 85771571798148) (lf 3244397) (lf 107759387836464) (lf 85771571798148)) (node (lf 26941055131685) (lf 95667175669776) (lf 26941055131685) (lf 26941055131685)) (node (lf 133605092909203) (lf 1080959575597318190) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507124957392) (lf 12616958000) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 954846693886673028) (lf 981891931351760920) (lf 9002947967751213940810) (lf 954846693886673028)) (node (lf 93694038668630720082395158) (lf 981868287690915864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136354475966616) (lf 1008922871206674504) (lf 136354475966616) (lf 136354475966616)) (node (lf 16712130745) (lf 6125057699778824273932) (lf 16712130745) (lf 16712130745))) (node (node (lf 103914386186389) (lf 131954482479148) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685090977) (lf 1008898681950535720) (lf 12685090977) (lf 12685090977)) (node (lf 12987084341976450695200) (lf 1044912086343999500) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 738671709997269012) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 91266713255974) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1135024766928781398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523139655) (lf 1080966172666970156) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621449384) (lf 103364025614356) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 44533509398541) (lf 3424633) (lf 1099005860212703280) (lf 44533509398541)) (node (lf 33538124849165) (lf 1080943082922901520) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045589) (lf 138550679928886) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 108863999754296) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 107212853329948) (lf 8560280157574954451026) (lf 12282159239)) (node (lf 66524279136297) (lf 756690502258327580) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 1135030259721961550) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 6936741460621285212172) (lf 16980599019) (lf 16980599019))) (node (node (lf 270363) (lf 13087719478) (lf 270363) (lf 270363)) (node (lf 5704851525) (lf 119858042454056) (lf 5704851525) (lf 5704851525)) (node (lf 1892515) (lf 1004423674189283364) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 8117450179329202356244) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 828755797172748330) (lf 13355835527)) (node (lf 31339370061863) (lf 9150269686876188377104) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223433) (lf 1135023662652096556) (lf 6510223433) (lf 6510223433)) (node (lf 68726792429613) (lf 107763145932836) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3422724115) (lf 3473791) (lf 8117459212916736180292) (lf 3422724115)) (node (lf 131403384938639) (lf 783709901133545496) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 14362001486) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 111063962566726) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 828750302635278484) (lf 107213658587176) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 67623924949035) (lf 95667980976156) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 1826864) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 7674674273965792755724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269903) (lf 15033172003) (lf 1269903) (lf 1269903)) (node (lf 56630687883271) (lf 981877083783938088) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852564549) (lf 122610311200816) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 9003056024455457079316) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13624369291) (lf 3391835) (lf 990889780730806320) (lf 13624369291)) (node (lf 1044936279962468516) (lf 8264898028930557345808) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131956429430928) (lf 11677532206) (lf 131956429430928) (lf 131956429430928)) (node (lf 1974385) (lf 127554489745446) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496403) (lf 963877532305375248) (lf 9003002007648207601732) (lf 15944596496403)) (node (lf 11216124826914795126824) (lf 10201137176) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9076798001593970114710) (lf 136354072559706) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 120960372670546) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 100066497314860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126003273486450842) (lf 1008892084880998428) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1008927827197329564) (lf 15570108511) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007735) (lf 7748542315054057996300) (lf 1007735) (lf 1007735))) (node (node (lf 15100813469) (lf 107214598160438) (lf 15100813469) (lf 15100813469)) (node (lf 7181295691) (lf 11677319212) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 122609103372362) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 882795691481890852) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 909817291930681380) (lf 1138823)) (node (lf 10773348921001831055364) (lf 117660831105102) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315529797) (lf 16643981356) (lf 7315529797) (lf 7315529797)) (node (lf 136905372803303) (lf 111060070252556) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3154255887) (lf 3441009) (lf 990902974870536240) (lf 3154255887)) (node (lf 33538124898341) (lf 9664266256) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929188018558074372242) (lf 9298122879135705120814) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 13959299120) (lf 7852679251) (lf 7852679251))) (node (node (lf 1677910035) (lf 1135014318682636312) (lf 8560280153176907939914) (lf 1677910035)) (node (lf 101717107957927) (lf 1134990677303214104) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1080981565829988424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712016057) (lf 6936714439023520940044) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914654638229) (lf 11678277678) (lf 103914654638229) (lf 103914654638229)) (node (lf 1540256) (lf 95668786282536) (lf 1540256) (lf 1540256)) (node (lf 15101206689) (lf 990873288258060308) (lf 15101206689) (lf 15101206689)) (node (lf 3187075) (lf 9002776801278559600660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 7674755353052736733222) (lf 4630814725)) (node (lf 127005338443943) (lf 1080987068958376032) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 119852807815212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 114359142055956) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090458612408334) (lf 3187075) (lf 9003001997752602951730) (lf 10035389090458612408334)) (node (lf 90673421238059478307651596) (lf 9298167898639304491024) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916741) (lf 119859250413626) (lf 14295916741) (lf 14295916741)) (node (lf 68727597867123) (lf 12348915768) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1253401) (lf 1008913529384468508) (lf 9003056064037875679324) (lf 1253401)) (node (lf 12416639129) (lf 756690504137375772) (lf 12416639129) (lf 12416639129)) (node (lf 53332555816989) (lf 9298239996915272777818) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 828739301008605196) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 1335368) (lf 221207) (lf 221207)) (node (lf 97926681115941660810297348) (lf 138549740404776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1004400584578973734) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 8560181044298291658772) (lf 3293461) (lf 3293461)))) (node (node (node (lf 891803995751956615) (lf 3162451) (lf 7674728333653995716650) (lf 891803995751956615)) (node (lf 57727649128485) (lf 6420169578360718196752) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510223377) (lf 1135024762163740716) (lf 6510223377) (lf 6510223377)) (node (lf 7584211051) (lf 115459727441956) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570453523) (lf 878294295977984016) (lf 8117477227315245695044) (lf 5570453523)) (node (lf 130853629116558) (lf 83568118562840) (lf 130853629116558) (lf 130853629116558)) (node (lf 9003002017000365523092) (lf 16643981390) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982748884) (lf 127556637229126) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3959660571) (lf 963877533915988008) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 100066027552796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369885) (lf 14966882372) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245757) (lf 7453331359479384997900) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826959) (lf 16107044899) (lf 1826959) (lf 1826959)) (node (lf 126457193447558) (lf 7896161319033439420456) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638241477) (lf 14966161456) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 7674593222366639472676) (lf 3473695) (lf 3473695)))) (node (node (node (lf 15944059559941) (lf 3375457) (lf 891813885987192880) (lf 15944059559941)) (node (lf 127555698237604) (lf 9664036880) (lf 127555698237604) (lf 127555698237604)) (node (lf 63227757764691) (lf 119858445107246) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129722499121) (lf 97867943788586) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10182981044251920580612) (lf 1080953530431176720) (lf 7674755370644922777670) (lf 10182981044251920580612)) (node (lf 11289920813158002606098) (lf 119856968712216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711950551) (lf 138553498501216) (lf 16711950551) (lf 16711950551)) (node (lf 9150697582724241866934) (lf 127558113624156) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18143888187405) (lf 10939334700) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064438813) (lf 1134992876326469660) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232471708) (lf 16375513183) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 974943) (lf 7748569336651822268428) (lf 974943) (lf 974943))) (node (node (lf 1319057) (lf 107214866546746) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 95662746484780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911015) (lf 1044950569250971730) (lf 16040911015) (lf 16040911015)) (node (lf 3506473) (lf 90167201628196) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 9002947946860493013028) (lf 1204363)) (node (lf 125355601207458) (lf 131954482479182) (lf 125355601207458) (lf 125355601207458)) (node (lf 7315529741) (lf 954863182198259756) (lf 7315529741) (lf 7315529741)) (node (lf 132506789388457) (lf 127552744914956) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956875) (lf 3539313) (lf 114356457701424) (lf 9731956875)) (node (lf 59927477723179) (lf 119856431841296) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995625029) (lf 12214403126) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 884784) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838659591) (lf 783715955829489692) (lf 1098989367538319434) (lf 5838659591)) (node (lf 135802102669479) (lf 9150566928849641881624) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 1135030259721961544) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615723) (lf 8117306059743079727116) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572181645) (lf 878304193596047406) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 8855220874082240544808) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1098959680724000788) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 945837291111579668) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 9003001991155533185062) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 1135043458626453624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7583965263) (lf 138546787188780) (lf 7583965263) (lf 7583965263)) (node (lf 16846250187) (lf 9932996628) (lf 16846250187) (lf 16846250187))) (node (node (lf 87970662170764) (lf 3416479) (lf 936849884811231288) (lf 87970662170764)) (node (lf 26941189349415) (lf 9150287705672744402968) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007206611) (lf 639048) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936101522781798484) (lf 108864805060676) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330428900450345598996) (lf 878297596123529256) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416524441) (lf 819740897712635932) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 14966423564) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 936825693676109836) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 516119) (lf 1597518) (lf 516119) (lf 516119)) (node (lf 125357547602052) (lf 954855485617012776) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 1004417077253636134) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 8117504222524730900500) (lf 3424537) (lf 3424537)))) (node (node (node (lf 5033517067) (lf 3539285) (lf 8117477213021594533930) (lf 5033517067)) (node (lf 10920940896786378440740) (lf 8855139796094808195088) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 62127843385361) (lf 1080987063388209196) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449927727) (lf 134151425392676) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 9663963152) (lf 8117504248913009967172) (lf 14161191059)) (node (lf 26941189333009) (lf 1080947480969183256) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248672278) (lf 131955623329876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 127556905664586) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 1080971124227833896) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 116558702215196) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766869) (lf 14966931530) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105000128700) (lf 7305793435686459179020) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 2214830097) (lf 16643981347) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874311) (lf 8043744278822639026216) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 1004418178778546244) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 7231889378995314442276) (lf 3195173) (lf 3195173)))) (node (node (node (lf 3020136461) (lf 3490145) (lf 990895278289027120) (lf 3020136461)) (node (lf 90068884532266470469812234) (lf 79170072051728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 138550143057966) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225344864161882050265136) (lf 108863060230186) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 117108525670547) (lf 89620398571544) (lf 8560235114981610897478) (lf 117108525670547)) (node (lf 1089973376620322978) (lf 138548666662936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101239449) (lf 1008906378532208694) (lf 15101239449) (lf 15101239449)) (node (lf 13872528070710259515448) (lf 134155988795496) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569869) (lf 116559171977260) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107357) (lf 9298275991627431346204) (lf 12685107357) (lf 12685107357)) (node (lf 778327) (lf 1004392886252634124) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 945832894810177548) (lf 2056415) (lf 2056415))) (node (node (lf 319523) (lf 1008913531397734458) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 1080959575597105196) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1908841) (lf 1099000919389798492) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 7231970443788607258660) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 286727) (lf 3522863) (lf 7674728330355460833316) (lf 286727)) (node (lf 1400995) (lf 117660831105096) (lf 1400995) (lf 1400995)) (node (lf 6241738821) (lf 589868) (lf 6241738821) (lf 6241738821)) (node (lf 57731139051561) (lf 91268860657676) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 79174300680324) (lf 3309923) (lf 945863679390810160) (lf 79174300680324)) (node (lf 1053937981793255562) (lf 1080943082922672144) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410819158163) (lf 954858784151896110) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507124957392) (lf 11409391658) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 702645114753925252) (lf 878304192119652376) (lf 7748569370736682729546) (lf 702645114753925252)) (node (lf 31339772796967) (lf 1008889885857742872) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867253227672) (lf 131948912164936) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712130805) (lf 7674512144379207122956) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127663780156267462668) (lf 123156241842220) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 92364211585064) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 1004413776973873164) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 1098955282677858316) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 765703199339659302) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 981902379597906006) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052440094292082700) (lf 1135007169977434156) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1080992019110461608) (lf 9932505108) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 783705509597364358) (lf 3252619) (lf 120953527566384) (lf 783705509597364358)) (node (lf 33538393350157) (lf 79170072281104) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327135158293) (lf 123157516910646) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 120958225186866) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429659287) (lf 13087506460) (lf 1044949470007853136) (lf 14429659287)) (node (lf 1107986125593821334) (lf 9150666008041444212760) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675162) (lf 1117012562409111630) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266875) (lf 9002758782482003574796) (lf 8255266875) (lf 8255266875))) (node (node (lf 8117414157133615939732) (lf 1008913530592428078) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 11274928168) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1004406082002976804) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 7453367392674450538516) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 1044928579018031146) (lf 4765048839)) (node (lf 26940786663461) (lf 6715299469142098378768) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192783) (lf 138546787237932) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389533805) (lf 97867541135396) (lf 8389533805) (lf 8389533805))) (node (node (lf 1204243) (lf 3383707) (lf 7453367414664683094076) (lf 1204243)) (node (lf 96218744414351) (lf 8043537104443686584344) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416773) (lf 16643981384) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028053) (lf 127556503011396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416393367) (lf 878301994170105896) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 1080949679992438812) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 14966620196) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366077) (lf 1098955282677366796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319055) (lf 14362894422) (lf 1319055) (lf 1319055)) (node (lf 56630151028807) (lf 1116985074618269736) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852630117) (lf 1099000915765919782) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 8560280123490093989908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476787339) (lf 3490135) (lf 990885383758381098) (lf 11476787339)) (node (lf 128105521160359) (lf 756683907067609104) (lf 128105521160359) (lf 128105521160359)) (node (lf 15034097808) (lf 1135043453861691436) (lf 15034097808) (lf 15034097808)) (node (lf 16040943791) (lf 107763280150566) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 878304191582781456) (lf 9002956971651933814852) (lf 14161436819)) (node (lf 62125695672337) (lf 9297942723055982067736) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577650887) (lf 136353804124246) (lf 16577650887) (lf 16577650887)) (node (lf 16712130791) (lf 127557308317776) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 1335340) (lf 12550627467) (lf 12550627467)) (node (lf 138001260044443) (lf 138548935098396) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218653) (lf 14764703807) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 882782500026875916) (lf 1056887) (lf 1056887))) (node (node (lf 10805813401) (lf 16913031292) (lf 10805813401) (lf 10805813401)) (node (lf 1477237857751474244) (lf 8855446054063609479208) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7986798663) (lf 1004417079669555274) (lf 7986798663) (lf 7986798663)) (node (lf 3162407) (lf 9002776810074652622884) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 9002893903664964468772) (lf 1204357)) (node (lf 10773096719422698307588) (lf 131954482479176) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6241738765) (lf 14630469676) (lf 6241738765) (lf 6241738765)) (node (lf 66527500509225) (lf 103363488743436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3285391) (lf 1098986069003108400) (lf 1171471)) (node (lf 33538393350187) (lf 8855220860888101011472) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605361344659) (lf 1116988373153153070) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175136976) (lf 13153894448) (lf 16175136976) (lf 16175136976))) (node (node (lf 954848892909928580) (lf 1008913529116033048) (lf 8117513259410799607882) (lf 954848892909928580)) (node (lf 93696104730989123407855654) (lf 1008889885857792024) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 1080980466318344264) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 6272631652368769122316) (lf 16712114409) (lf 16712114409))) (node (node (lf 103914386186381) (lf 138549404860460) (lf 103914386186381) (lf 103914386186381)) (node (lf 12617973920) (lf 1080956277062205480) (lf 12617973920) (lf 12617973920)) (node (lf 106390194929471084095471648) (lf 122604942622732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034785) (lf 9002749779680795328532) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 7674728331454972461094) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 1008926176385433690) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 5235081260) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925227) (lf 107762072190996) (lf 1925227) (lf 1925227))) (node (node (lf 10035389081661512728588) (lf 3449251) (lf 134148204101680) (lf 10035389081661512728588)) (node (lf 59927477723173) (lf 1008885487811280912) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135043605) (lf 12482838586) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 111063023042616) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 990907373990936658) (lf 14429642887)) (node (lf 66524279136281) (lf 6420223628153316507676) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555817045) (lf 9298140914424935563348) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 7231889365801174908940) (lf 16980599003) (lf 16980599003))) (node (node (lf 270359) (lf 12483584058) (lf 270359) (lf 270359)) (node (lf 4899512325) (lf 123156577386536) (lf 4899512325) (lf 4899512325)) (node (lf 1990891) (lf 1044925280483532836) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 8560172037099036901396) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 9002839863767970807850) (lf 11208417415)) (node (lf 57727649128487) (lf 9297843639466133225488) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583965257) (lf 1008923970718318636) (lf 7583965257) (lf 7583965257)) (node (lf 8389500973) (lf 108862657576996) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570207763) (lf 3506559) (lf 9002902928456405270596) (lf 5570207763)) (node (lf 96218677297294) (lf 10200907800) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510330671253) (lf 14630469710) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982863588) (lf 114362497499206) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 107213658636328) (lf 1269787) (lf 1269787)) (node (lf 67623924949019) (lf 6715398554930970476572) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369941) (lf 14966784056) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672121417788) (lf 828739304498331660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826971) (lf 15033720928) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 1008898681950814248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 127550328922160) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 1098959680724369428) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624500363) (lf 3490139) (lf 1044932977064558640) (lf 13624500363)) (node (lf 127554691580068) (lf 8855193839290336739344) (lf 127554691580068) (lf 127554691580068)) (node (lf 131956429430928) (lf 11677581358) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129722695761) (lf 11140956198) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944596496389) (lf 981891930814890000) (lf 1044942872938086468) (lf 15944596496389)) (node (lf 11216124826914795094032) (lf 10201186328) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101255893) (lf 138553095848026) (lf 15101255893) (lf 15101255893)) (node (lf 16577880247) (lf 127557442535506) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 107214597963820) (lf 1286173) (lf 1286173)) (node (lf 1126003273486385306) (lf 1116978477548503068) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9298167940976811344028) (lf 15571083368) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1007727) (lf 8117477196528920117260) (lf 1007727) (lf 1007727))) (node (node (lf 10805780625) (lf 981891933365026870) (lf 10805780625) (lf 10805780625)) (node (lf 7181393995) (lf 819750793317302316) (lf 7181393995) (lf 7181393995)) (node (lf 15638257863) (lf 1099000918181838922) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 936838887815643172) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 8117504231320823922724) (lf 1204359)) (node (lf 10773348923200854310916) (lf 123156241842254) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436383245) (lf 16912449580) (lf 5436383245) (lf 5436383245)) (node (lf 132506789404841) (lf 114358605185036) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301739535) (lf 3457393) (lf 111057922768944) (lf 5301739535)) (node (lf 24741897609229) (lf 9664315408) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206032956583854226) (lf 9298140893534214635566) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679219) (lf 14093533232) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910023) (lf 878294296783290396) (lf 990902975944425546) (lf 1677910023)) (node (lf 101717107957911) (lf 8855401009271242670104) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 1135026961187029064) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521933496) (lf 7231862344203410636812) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914654638221) (lf 11677491246) (lf 103914654638221) (lf 103914654638221)) (node (lf 1507488) (lf 6715398561528040243240) (lf 1507488) (lf 1507488)) (node (lf 1013431976714698912) (lf 1004423673115541524) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3219847) (lf 846758097833033748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3408201) (lf 8560226090190170095654) (lf 10000375941)) (node (lf 100616656707719) (lf 1117015865977405536) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712209) (lf 123151745351724) (lf 1712209) (lf 1712209)) (node (lf 7181262891) (lf 115458653700116) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389090458612408332) (lf 3219847) (lf 7674728341350577111096) (lf 10035389090458612408332)) (node (lf 90673421238057828838834188) (lf 9150666003643397701648) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16443416787) (lf 123157785346106) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867109) (lf 120958896275516) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 31337759301653) (lf 1135014318951071772) (lf 1098999263142969436) (lf 31337759301653)) (node (lf 16711622839) (lf 8855193845887406506012) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 9298240000213807661152) (lf 6241869909) (lf 6241869909)) (node (lf 16846250203) (lf 846753699786522636) (lf 16846250203) (lf 16846250203))) (node (node (lf 221199) (lf 589891) (lf 221199) (lf 221199)) (node (lf 125908377182341) (lf 6863008542915004121128) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 1004403883113906214) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 7748542319452104507412) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138699) (lf 3277139) (lf 8117450191423830261802) (lf 1138699)) (node (lf 57728185999397) (lf 85771570872336) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965201) (lf 1008926169741606956) (lf 7583965201) (lf 7583965201)) (node (lf 7584211047) (lf 120957285662756) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 89619861700624) (lf 8560199085085080240196) (lf 10134659219)) (node (lf 26941189365801) (lf 963853888912719896) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 16912449614) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 13288439878) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 981891932425502760) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 102265050841116) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890978005) (lf 13288333382) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067049149) (lf 7674692288364302270476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 999887088542466190) (lf 16107462768) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1035945575395639430) (lf 8043735271623384268840) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 1099000916571226162) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 765702099828031524) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 909828284765110320) (lf 24740957921293)) (node (lf 1400875) (lf 819734300642869264) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 123156980039726) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129454063665) (lf 101166478721066) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981046450943836164) (lf 1080971122617221136) (lf 8117477228414757322822) (lf 10182981046450943836164)) (node (lf 11289920815357025861650) (lf 123155503644696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101255833) (lf 136355548954736) (lf 15101255833) (lf 15101255833)) (node (lf 2039929) (lf 14764834908) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 13086818348) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 9298122869240100470812) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 16376389748) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 8117504218126684389388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15100813457) (lf 107214866595898) (lf 15100813457) (lf 15100813457)) (node (lf 128657491845314) (lf 954858784151683116) (lf 128657491845314) (lf 128657491845314)) (node (lf 16577781959) (lf 122609640243282) (lf 16577781959) (lf 16577781959)) (node (lf 3522857) (lf 1098968476816900132) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 8560280132286187012132) (lf 1335435)) (node (lf 1026913085091496068) (lf 138551552344142) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7315628101) (lf 963870381587218476) (lf 7315628101) (lf 7315628101)) (node (lf 136904835899561) (lf 9396125708) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731956871) (lf 3178869) (lf 990907372917112880) (lf 9731956871)) (node (lf 59926403964941) (lf 123154966773776) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045651) (lf 12214452278) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896691) (lf 16375513136) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 878297595318222876) (lf 8117513262709334491216) (lf 5838921751)) (node (lf 135801968418983) (lf 9298140881439586730008) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 1135039055815114824) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 8560027917512914272268) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730837) (lf 107214061240366) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 9150368779262130241576) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1098959680724262932) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 990873288056373268) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 846770192460939306) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 5756068777307456864272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465169) (lf 116553870327852) (lf 5436465169) (lf 5436465169)) (node (lf 16846250155) (lf 134150351650836) (lf 16846250155) (lf 16846250155))) (node (node (lf 936836693155233932) (lf 3441021) (lf 8560280143281303289912) (lf 936836693155233932)) (node (lf 25841409253391) (lf 9297861658262689251352) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 14227767368) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028083) (lf 111063828348996) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1261038684137005078) (lf 11274616867) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16711622825) (lf 85766739165212) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 9932627988) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 945832893065068556) (lf 2072701) (lf 2072701))) (node (node (lf 778263) (lf 14227767331) (lf 778263) (lf 778263)) (node (lf 1026937276495052932) (lf 963862685005971496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 1004418176765280294) (lf 7315726437) (lf 7315726437)) (node (lf 3473689) (lf 8560226080294565445652) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597722763) (lf 3359063) (lf 909820590465564714) (lf 9597722763)) (node (lf 10920940896786848227366) (lf 9297861653864642740240) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 62128917192721) (lf 1117015860944044076) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 93469628776486) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 10939924496) (lf 8560226106682844512324) (lf 12013723795)) (node (lf 62125695688745) (lf 1116976278525018136) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248573974) (lf 136353669906516) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986896951) (lf 13556875338) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550643867) (lf 1135014319756378152) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 119857237147676) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 13959422032) (lf 121510733455517) (lf 121510733455517)) (node (lf 1139548161054572732) (lf 7453367388276404027404) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6509830173) (lf 16644333688) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874309) (lf 9298122875837170237480) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099005867796758692) (lf 990899676537126980) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3227941) (lf 7674611236765148987428) (lf 3227941) (lf 3227941)))) (node (node (node (lf 86321394720907) (lf 3514795) (lf 1044938474622779440) (lf 86321394720907)) (node (lf 102816082649227) (lf 954842291477250064) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 819750794525327406) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991998988336) (lf 111062083518506) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86321931657349) (lf 107212584615960) (lf 8560280150977884684358) (lf 86321931657349)) (node (lf 1089971177395601554) (lf 8264961083723387158552) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711852185) (lf 8265105215404137693238) (lf 16711852185) (lf 16711852185)) (node (lf 13872496543863466164280) (lf 16375513196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85835946946058649289785356) (lf 116561319460908) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091067) (lf 783718697226567720) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 1004393985764278284) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 8560280119092047478796) (lf 2023663) (lf 2023663))) (node (node (lf 352291) (lf 1080971125435793466) (lf 352291) (lf 352291)) (node (lf 5436432453) (lf 1116988373152940076) (lf 5436432453) (lf 5436432453)) (node (lf 66527500755017) (lf 127550597431391) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359023) (lf 7453331372673524531236) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 8117450188125295378468) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 119859854393416) (lf 1466531) (lf 1466531)) (node (lf 7315480645) (lf 639020) (lf 7315480645) (lf 7315480645)) (node (lf 66528037642313) (lf 93467883945996) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 85771571798154) (lf 3342691) (lf 990899676335603760) (lf 85771571798154)) (node (lf 1053944578863022218) (lf 1116971880478507024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361377491) (lf 963865983540854830) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175186152) (lf 11945787440) (lf 16175186152) (lf 16175186152))) (node (node (lf 7822122132367603810436) (lf 107212584845336) (lf 8117504252211544850506) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 1080947480969412632) (lf 30239992635415) (lf 30239992635415)) (node (lf 136353804877976) (lf 138546787237960) (lf 136353804877976) (lf 136353804877976)) (node (lf 16712130793) (lf 8559955859918876213260) (lf 16712130793) (lf 16712130793))) (node (node (lf 85837127663781805736230924) (lf 123158389325868) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 954855485616783400) (lf 516151) (lf 516151)) (node (lf 12987084341976450695248) (lf 990868890211549196) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067569) (lf 7231862348601457147924) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3195205) (lf 6936741474914936373286) (lf 1089541)) (node (lf 56628540203047) (lf 1008923977362178134) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285802479628) (lf 102259413696556) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1117020816129425576) (lf 97866467393556) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1187857) (lf 3375481) (lf 1098999263142838320) (lf 1187857)) (node (lf 59927477755949) (lf 954842291477479440) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327672045637) (lf 131953610063926) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 11946262578) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 878304192388087836) (lf 9003056057440805912656) (lf 12282159251)) (node (lf 1515577) (lf 9298239960631389061144) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1135026961187029070) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 765688905688498188) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414155484147122316) (lf 1080971124630487086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 116559507521576) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1004410480049553444) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 7674728321559367811092) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9666409167489918418951) (lf 3440975) (lf 93465736511530) (lf 9666409167489918418951)) (node (lf 31338833174565) (lf 684626313029550096) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412305) (lf 1080980466318344236) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930605) (lf 101166076067876) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1543675923) (lf 3408255) (lf 936852083834486844) (lf 1543675923)) (node (lf 131403384971431) (lf 8264898033328603856920) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295802005) (lf 16912449608) (lf 14295802005) (lf 14295802005)) (node (lf 136905641205973) (lf 13154222148) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416393365) (lf 878304193193394216) (lf 12416393365) (lf 12416393365)) (node (lf 33539064487979) (lf 1116978477548273692) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389402717) (lf 14966636582) (lf 8389402717) (lf 8389402717)) (node (lf 68727329235005) (lf 801717706734059532) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826977) (lf 14630469667) (lf 1826977) (lf 1826977)) (node (lf 43435608825863) (lf 1134999473396187176) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315693637) (lf 122607894986800) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 9003001981259928535060) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624270987) (lf 3539287) (lf 9003001993354556440618) (lf 13624270987)) (node (lf 128105521160357) (lf 756683907470262288) (lf 128105521160357) (lf 128105521160357)) (node (lf 16107839632) (lf 100067235512366) (lf 16107839632) (lf 16107839632)) (node (lf 16040911023) (lf 111061815083046) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 89619861979152) (lf 8560280149878373056580) (lf 7748434236364146507923)) (node (lf 62125695639569) (lf 100065759117336) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430036119) (lf 123159932829786) (lf 14430036119) (lf 14430036119)) (node (lf 16712130775) (lf 13959528528) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 548908) (lf 14698111115) (lf 14698111115)) (node (lf 846779546229620890) (lf 954848888547246108) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103053717661) (lf 14764728412) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056879) (lf 9002893890470824935436) (lf 1056879) (lf 1056879))) (node (node (lf 10805813393) (lf 878304194132918326) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 9298167911833444024360) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 1004423676739420234) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 828752495148138532) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 8560181053094384680996) (lf 1335429)) (node (lf 10773348923201055662114) (lf 138551552344136) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7315480589) (lf 15033172012) (lf 7315480589) (lf 7315480589)) (node (lf 108807456308923179341512744) (lf 107761535320076) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973579) (lf 3375473) (lf 936859778536783920) (lf 1140973579)) (node (lf 26941055131661) (lf 100065222246416) (lf 26941055131661) (lf 26941055131661)) (node (lf 8929206034056162730178) (lf 1135002771931070510) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 13288128560) (lf 1990771) (lf 1990771))) (node (node (lf 954848893111279748) (lf 1080971123154092056) (lf 945866979670638666) (lf 954848893111279748)) (node (lf 93696104730989123407855638) (lf 1080947480969461784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1117009263874179144) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 738667307924226060) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572230797) (lf 138551552344108) (lf 121506572230797) (lf 121506572230797)) (node (lf 1540280) (lf 1116985074618040360) (lf 1540280) (lf 1540280)) (node (lf 12987084341976450596896) (lf 1099000914021089292) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969249) (lf 9002758786880050085908) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 8117450189224807006246) (lf 2483200005)) (node (lf 100617059377319) (lf 1135026965952036954) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465414) (lf 116553870278700) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255283307) (lf 108861583835156) (lf 8255283307) (lf 8255283307))) (node (node (lf 10035389090457605750796) (lf 3473785) (lf 846774593728774194) (lf 10035389090457605750796)) (node (lf 59926403915789) (lf 1080943082922950672) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879316) (lf 12482887738) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9224480056519836713138) (lf 114361557975096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 9003002015344788996178) (lf 14429905047)) (node (lf 66524279021593) (lf 92369446043676) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321755) (lf 9150666041026793046100) (lf 6510321755) (lf 6510321755)) (node (lf 16980598971) (lf 765688909715030028) (lf 16980598971) (lf 16980598971))) (node (node (lf 270351) (lf 13087752250) (lf 270351) (lf 270351)) (node (lf 6778691653) (lf 131952670539816) (lf 6778691653) (lf 6778691653)) (node (lf 1925315) (lf 90167202013220) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 882786898073387028) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 8560136020396645777450) (lf 13355901063)) (node (lf 57728185999399) (lf 6198808649475800924176) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436416017) (lf 1080981565829988396) (lf 5436416017) (lf 5436416017)) (node (lf 110016824881924623630630956) (lf 111061680865316) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422773267) (lf 3539327) (lf 7674755369545411149892) (lf 3422773267)) (node (lf 130853629149350) (lf 819738698689380376) (lf 130853629149350) (lf 130853629149350)) (node (lf 134705007206549) (lf 15033172046) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982863572) (lf 115462009143366) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1946378259) (lf 954855485616750627) (lf 1946378259) (lf 1946378259)) (node (lf 94902964506261946789871642) (lf 783712101901647900) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241820701) (lf 14966816828) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792886373586534460) (lf 9002839847275296391180) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237135) (lf 15033172035) (lf 1237135) (lf 1237135)) (node (lf 126458200121538) (lf 1080956277062484008) (lf 126458200121538) (lf 126458200121538)) (node (lf 6778560549) (lf 7248273456) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 6272640672762163413028) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155085) (lf 3539291) (lf 97863783039024) (lf 1155085)) (node (lf 1044936279962468516) (lf 9297915697060171284496) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1728595) (lf 116559910174766) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 134151559610406) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46731190542357) (lf 1008895936393117712) (lf 9003056050843736145988) (lf 46731190542357)) (node (lf 11216124826914660876304) (lf 116558433779736) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711868629) (lf 131956428636256) (lf 16711868629) (lf 16711868629)) (node (lf 16577781943) (lf 14093746258) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 107214866432044) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126002723126591642) (lf 1134992876326420508) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232520860) (lf 884831) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 909804097791148044) (lf 1007711) (lf 1007711))) (node (node (lf 1319065) (lf 1008913531129298998) (lf 1319065) (lf 1319065)) (node (lf 6107521035) (lf 837765192095219756) (lf 6107521035) (lf 6107521035)) (node (lf 15638257831) (lf 122609506025552) (lf 15638257831) (lf 15638257831)) (node (lf 3424553) (lf 990882084149395492) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 8560226089090658467876) (lf 1335431)) (node (lf 125905424130181) (lf 123158389325902) (lf 125905424130181) (lf 125905424130181)) (node (lf 7315628113) (lf 100060390408236) (lf 7315628113) (lf 7315628113)) (node (lf 136904835915945) (lf 115458116829196) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3154239495) (lf 3482023) (lf 1098989367538040880) (lf 3154239495)) (node (lf 59926403964965) (lf 116557896908816) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056095482002) (lf 9298167915131978907694) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332435) (lf 14764703792) (lf 8255332435) (lf 8255332435))) (node (node (lf 3691192343) (lf 89620667007004) (lf 9003002010946742485066) (lf 3691192343)) (node (lf 135802102669491) (lf 8265123213309972791320) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 1080987063388209224) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 7453223273088327909388) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682637) (lf 13087653934) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 783718698971414568) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 1044916484390510612) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 882786895388868628) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 936839989206581286) (lf 11074117765)) (node (lf 100617059360903) (lf 1135030264486920288) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465225) (lf 131948912115756) (lf 5436465225) (lf 5436465225)) (node (lf 16040943819) (lf 120956211920916) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059469) (lf 3375485) (lf 882806689282687032) (lf 114908697059469)) (node (lf 90673421238059478307602444) (lf 85772107743256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916693) (lf 131953878499386) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867093) (lf 127555966140476) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330428900450345598996) (lf 92369915838504) (lf 1099005860212736104) (lf 10330428900450345598996)) (node (lf 101717107875993) (lf 783712100156801052) (lf 101717107875993) (lf 101717107875993)) (node (lf 68725718605909) (lf 1826879) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 882782497342357516) (lf 16846250171) (lf 16846250171))) (node (node (lf 778267) (lf 1597512) (lf 778267) (lf 778267)) (node (lf 125358554259650) (lf 819747495990444072) (lf 125358554259650) (lf 125358554259650)) (node (lf 1597603) (lf 1004410480183771174) (lf 1597603) (lf 1597603)) (node (lf 3375385) (lf 8117477200926966628372) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2885787659) (lf 3342675) (lf 882798992701292586) (lf 2885787659)) (node (lf 57728186064937) (lf 702640711539064848) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192777) (lf 1117012562409111596) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 127554355527716) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 107212047745040) (lf 909834884116725828) (lf 10403094675)) (node (lf 26941189365777) (lf 981868287690637336) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426781003847) (lf 119860995244116) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147495) (lf 114362765934666) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107389979) (lf 1008913530189774888) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 10469572636) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 14966898758) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 8560136003903971360780) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 16107044931) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 8855392010868080934952) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1044938474623066172) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 6789167521225479897124) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1946296333) (lf 3440993) (lf 990893079265738800) (lf 1946296333)) (node (lf 32438747504683) (lf 837748699420786704) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222141603906) (lf 131953073193006) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184976) (lf 103365502009386) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10182981046451145187332) (lf 878287699444989976) (lf 909835983628353606) (lf 10182981046451145187332)) (node (lf 133603213631667) (lf 131951596797976) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711868569) (lf 138554572243056) (lf 16711868569) (lf 16711868569)) (node (lf 66528306077753) (lf 134155183489116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237020685) (lf 10939383852) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 9298140883638609985564) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 1004384090159480844) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 936825695555420172) (lf 2056439) (lf 2056439))) (node (node (lf 1843361) (lf 963877535123947578) (lf 1843361) (lf 1843361)) (node (lf 119860392116362) (lf 963865983540641836) (lf 119860392116362) (lf 119860392116362)) (node (lf 16577781927) (lf 1099000918718709842) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 801730900873592868) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 990882085223497764) (lf 1597579)) (node (lf 1026913085091496068) (lf 981901280086278228) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6241689613) (lf 1008906378532012076) (lf 6241689613) (lf 6241689613)) (node (lf 136905372803241) (lf 134149814779916) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745239183) (lf 3277173) (lf 115455969345584) (lf 11745239183)) (node (lf 33538393350181) (lf 131951059927056) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132995624981) (lf 116560447045686) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846332147) (lf 107764085456946) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 10469269532) (lf 8560235120479169036368) (lf 10268893331)) (node (lf 1107986675685277862) (lf 8855446045267516456984) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003407855771) (lf 981901273039798350) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 738667311950757900) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 107214061289518) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 100066832859176) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1099000914557960212) (lf 1990885) (lf 1990885)) (node (lf 3408135) (lf 1044916484390125588) (lf 3408135) (lf 3408135)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 882798990016774186) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 6198790635077291409424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412361) (lf 117653516173356) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772246187) (lf 91270471270436) (lf 15772246187) (lf 15772246187))) (node (node (lf 936836693155233932) (lf 3506557) (lf 990893080339775544) (lf 936836693155233932)) (node (lf 91277957943850287122169870) (lf 756688303235072024) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832804037) (lf 14630469704) (lf 14832804037) (lf 14832804037)) (node (lf 136905641320661) (lf 114362363281476) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1261038684137005076) (lf 11275624488) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 16711622809) (lf 85767141818396) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 9932890132) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 990868890009862156) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614215221262) (lf 14228414548) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 981877083783888936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 1004423674323501094) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 936830093601931284) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10403029131) (lf 3408215) (lf 8560226092389193351210) (lf 10403029131)) (node (lf 10920940896786848227364) (lf 756683905188560912) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 101553901350691461298454544) (lf 1135030259721961516) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194347) (lf 11140464678) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 9664225296) (lf 936856481880997956) (lf 14161207443)) (node (lf 62125695688721) (lf 1134990677302935576) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134471) (lf 138552693194836) (lf 14430134471) (lf 14430134471)) (node (lf 7986798679) (lf 134153975529546) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698127515) (lf 95668450738220) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393243) (lf 123155772080156) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 14966980688) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104999932092) (lf 7674728317161321299980) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 2214797329) (lf 16643981379) (lf 2214797329) (lf 2214797329)) (node (lf 12101532530700077023300) (lf 8265123222106065813544) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047274567) (lf 1004423676336767044) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 8117333094534983532580) (lf 3260709) (lf 3260709)))) (node (node (node (lf 86321394720901) (lf 3539297) (lf 103361341259824) (lf 86321394720901)) (node (lf 129205167055019) (lf 963849490866208784) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092925651) (lf 9297978763947629002798) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991730552880) (lf 114360618450986) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117108525703317) (lf 878297595049787416) (lf 990900776921169990) (lf 117108525703317)) (node (lf 1089973376418857106) (lf 9297978751853001097240) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711950489) (lf 116553870327880) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259417144) (lf 6051198665889813790732) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127537679366701088780) (lf 117658683621420) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021021) (lf 11274649640) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843423) (lf 122604942131212) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 990868891083964428) (lf 2023647) (lf 2023647))) (node (node (lf 417827) (lf 1135014320964337722) (lf 417827) (lf 417827)) (node (lf 6241787979) (lf 1135002771930857516) (lf 6241787979) (lf 6241787979)) (node (lf 66527500754985) (lf 134148204101727) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408175) (lf 7674692301558441803812) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 1106053) (lf 3244337) (lf 8560172045895129923620) (lf 1106053)) (node (lf 1351717) (lf 123158389325896) (lf 1351717) (lf 1351717)) (node (lf 5033730061) (lf 14227767340) (lf 5033730061) (lf 5033730061)) (node (lf 66528037642281) (lf 9395634188) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 85771370446980) (lf 3211625) (lf 1044942872669356080) (lf 85771370446980)) (node (lf 8633913991695749628042) (lf 1134986279256424464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 1008901980485648430) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175186128) (lf 12348489776) (lf 16175186128) (lf 16175186128))) (node (node (lf 954848893111279762) (lf 107212584894488) (lf 936859780415881290) (lf 954848893111279762)) (node (lf 65424633258023) (lf 1134990677303164952) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354475983000) (lf 981901273039798344) (lf 136354475983000) (lf 136354475983000)) (node (lf 136905775456441) (lf 666609717912698892) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86322065875085) (lf 131952334995500) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 963862685005742120) (lf 516143) (lf 516143)) (node (lf 12986944728738600452128) (lf 1004423672578670604) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067553) (lf 8560027921910960783380) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 882796790993518630) (lf 1409392645)) (node (lf 56628003266567) (lf 1080981571400237142) (lf 56628003266567) (lf 56628003266567)) (node (lf 12249124504285802430476) (lf 1008908577555300396) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1117024664621465768) (lf 101165002326036) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 26939175854093) (lf 3408249) (lf 127550597431344) (lf 26939175854093)) (node (lf 59926672416781) (lf 1008885487811231760) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995510293) (lf 136351656640566) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 107764488110136) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 107212853280796) (lf 1098992666073202768) (lf 14429642899)) (node (lf 31339772715033) (lf 9298275989428408090648) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 1080987063388209230) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 6789167508031340363788) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615890572) (lf 12215148598) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 117659019165736) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 990882084351082532) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 7748515297854340235284) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 801734199408476202) (lf 11208351879)) (node (lf 57727112241189) (lf 8855121781696298680336) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434513) (lf 1117009263874179116) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194605) (lf 103365099356196) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812111379) (lf 3441023) (lf 7453376426261984362564) (lf 1812111379)) (node (lf 131403384971407) (lf 9297915701458217795608) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416725) (lf 14227767374) (lf 16443416725) (lf 16443416725)) (node (lf 139104664461525) (lf 134153572876356) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416458905) (lf 92369916067880) (lf 12416458905) (lf 12416458905)) (node (lf 32439015923739) (lf 1134992876326191132) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321693) (lf 14966669354) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419804) (lf 7231952416195958210572) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269911) (lf 14631329882) (lf 1269911) (lf 1269911)) (node (lf 56630151012359) (lf 954855485617061928) (lf 56630151012359) (lf 56630151012359)) (node (lf 7315693605) (lf 122609103093808) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 1044916484659019796) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11476885643) (lf 3359067) (lf 1044928579286925354) (lf 11476885643)) (node (lf 101166412513444) (lf 8043537100045640073232) (lf 101166412513444) (lf 101166412513444)) (node (lf 131956429430928) (lf 102266258800686) (lf 131956429430928) (lf 131956429430928)) (node (lf 1080995317913796782) (lf 114360350015526) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 107212048023568) (lf 990899677409542212) (lf 1220629)) (node (lf 11215841098488869093392) (lf 102264782405656) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577650839) (lf 131956025983066) (lf 16577650839) (lf 16577650839)) (node (lf 16712130743) (lf 134154378182736) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 1597484) (lf 14698373275) (lf 14698373275)) (node (lf 1126003273486450858) (lf 981870486714122268) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1135030266232520916) (lf 14967079004) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056863) (lf 7674755338759085572108) (lf 1056863) (lf 1056863))) (node (node (lf 1319069) (lf 107214598111286) (lf 1319069) (lf 1319069)) (node (lf 6107553867) (lf 9298239969427482083368) (lf 6107553867) (lf 6107553867)) (node (lf 16040927463) (lf 1044946171204460618) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 846766893926055972) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3326259) (lf 8117477209723059650596) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 116561319460942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241787973) (lf 16107044908) (lf 6241787973) (lf 6241787973)) (node (lf 108807751456828358694338600) (lf 108861046964236) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140973575) (lf 3408241) (lf 945866977925742640) (lf 1140973575)) (node (lf 59926672416811) (lf 102264245534736) (lf 59926672416811) (lf 59926672416811)) (node (lf 8043744303020015894674) (lf 1135002771931119662) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986913395) (lf 13556596784) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 1116999920173121560) (lf 9002956974950468698186) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 1116976278525296664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978131) (lf 1135023662652096584) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712114361) (lf 6789140486433576091660) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521223348365) (lf 11677319203) (lf 88521223348365) (lf 88521223348365)) (node (lf 12617973920) (lf 1134999473395957800) (lf 12617973920) (lf 12617973920)) (node (lf 15101305041) (lf 1004413777510744084) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 765693307761541140) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 9002893904764476096550) (lf 4630683653)) (node (lf 96218610196615) (lf 1080987066810892384) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 117653516124204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 111060607123476) (lf 7315742795) (lf 7315742795))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 7748515314347014651954) (lf 82209907429036952849072140)) (node (lf 59927477723149) (lf 9298140877041540218896) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832804051) (lf 116560715481146) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 127555697705016) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 981891931620196380) (lf 1044956067077619804) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 6715371533333206204444) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057755) (lf 9298239993616737894484) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 801717702841729036) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 589859) (lf 778273) (lf 778273)) (node (lf 5704818693) (lf 136350717116456) (lf 5704818693) (lf 5704818693)) (node (lf 1925283) (lf 1099000915631702052) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 9002893894868871446548) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3342673) (lf 846770195682263082) (lf 13356032135)) (node (lf 31339370061861) (lf 702640709660016656) (lf 31339370061861) (lf 31339370061861)) (node (lf 7584096337) (lf 1117010363385823276) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 114360215797796) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 878285499884830736) (lf 7748542345840383574084) (lf 5570256915)) (node (lf 130853629149326) (lf 83567715909656) (lf 130853629149326) (lf 130853629149326)) (node (lf 134704470204565) (lf 16107044942) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004498644) (lf 120959567364166) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1946378251) (lf 954870334661230632) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 8855220867485170778140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 13154115652) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245789) (lf 7231970430594467725324) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826967) (lf 15033983072) (lf 1826967) (lf 1826967)) (node (lf 117661100425350) (lf 1134999473396236328) (lf 117661100425350) (lf 117661100425350)) (node (lf 16443580645) (lf 7248535600) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 6936723459416915230756) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1946263563) (lf 3318163) (lf 882806686598234160) (lf 1946263563)) (node (lf 127555698237606) (lf 783705503087034384) (lf 127555698237606) (lf 127555698237606)) (node (lf 50033618231379) (lf 117659421818926) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186161) (lf 11408900138) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10182981046451145187346) (lf 1008913528579162128) (lf 1098986069003436100) (lf 10182981046451145187346)) (node (lf 1466419) (lf 117657945423896) (lf 1466419) (lf 1466419)) (node (lf 14430150809) (lf 136354475212896) (lf 14430150809) (lf 14430150809)) (node (lf 16577650871) (lf 134154512400466) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237069845) (lf 4832198691) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548349) (lf 981870486714171420) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 1826924) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974959) (lf 9002920912068589207564) (lf 974959) (lf 974959))) (node (node (lf 15100813465) (lf 1135014320695902262) (lf 15100813465) (lf 15100813465)) (node (lf 58829979607051) (lf 95662343831596) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911047) (lf 1004423677276291154) (lf 16040911047) (lf 16040911047)) (node (lf 3457321) (lf 1044925280483147812) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 936838889694953508) (lf 1597575)) (node (lf 92370051022980) (lf 131952334995534) (lf 92370051022980) (lf 92370051022980)) (node (lf 6241787917) (lf 100060793061420) (lf 6241787917) (lf 6241787917)) (node (lf 136905372803301) (lf 120955675049996) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301985295) (lf 3506545) (lf 990906273405468720) (lf 5301985295)) (node (lf 33538124898317) (lf 117657408552976) (lf 33538124898317) (lf 33538124898317)) (node (lf 1744981) (lf 102266795671606) (lf 1744981) (lf 1744981)) (node (lf 8255332403) (lf 15570108464) (lf 8255332403) (lf 8255332403))) (node (node (lf 5838675991) (lf 107212853051420) (lf 1044946171472969802) (lf 5838675991)) (node (lf 101717107859607) (lf 8855419023669752184856) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 1117015860944044104) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615731) (lf 7674584201973245181964) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386137229) (lf 878301994572759086) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 8264925063722461151272) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 122605479493652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 936830091722620948) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 9002947947960004640806) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 1117024662070427760) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6510223439) (lf 136347495497772) (lf 6510223439) (lf 6510223439)) (node (lf 16040943787) (lf 127553281785876) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817677) (lf 3391869) (lf 8560226100085774745656) (lf 114909770817677)) (node (lf 1433647) (lf 702645109585575960) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 136351925076026) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724918087124272316500) (lf 12617351228) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1261025489527685140) (lf 107213658357800) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136901614297257) (lf 10469343260) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294557) (lf 9396019212) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 909804095509233676) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 1335374) (lf 188431) (lf 188431)) (node (lf 116561454579844) (lf 9297978760649094119464) (lf 116561454579844) (lf 116561454579844)) (node (lf 8929278100447367282850) (lf 1004413778718703654) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 9002920916466635718676) (lf 3408153) (lf 3408153)))) (node (node (node (lf 5033271307) (lf 3391829) (lf 891806191956049962) (lf 5033271307)) (node (lf 10920724719606218145828) (lf 7822122127965194256400) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 53331750363153) (lf 1135026961187029036) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584210991) (lf 11006738468) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 878297594512916496) (lf 9002920942854914785348) (lf 12013707411)) (node (lf 62125695688749) (lf 1008889885857513496) (lf 62125695688749) (lf 62125695688749)) (node (lf 12617996332616565440534) (lf 123159530176596) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147479) (lf 120959835799626) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 1080956280485314600) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 10469621788) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977949) (lf 13556768842) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105000128732) (lf 846753703007846412) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 2214830105) (lf 16107724912) (lf 2214830105) (lf 2214830105)) (node (lf 57729259987013) (lf 9150539916047970631720) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1004413780731969604) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 6936741473815424745508) (lf 3178789) (lf 3178789)))) (node (node (node (lf 3020038157) (lf 3473761) (lf 882808885621522480) (lf 3020038157)) (node (lf 90068884478223274941366282) (lf 79169669398544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 136351119769646) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991999184944) (lf 107763548586026) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 86321931657363) (lf 878294296514854936) (lf 936857581392625734) (lf 86321931657363)) (node (lf 837769598262853778) (lf 136349643374616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950549) (lf 138555109113976) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259515496) (lf 15570141288) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51131384569877) (lf 13086867500) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 9298239962830412316700) (lf 68723570745373) (lf 68723570745373)) (node (lf 778331) (lf 738667311078342668) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 9002947933666353479692) (lf 2056431) (lf 2056431))) (node (node (lf 303139) (lf 981891933633462330) (lf 303139) (lf 303139)) (node (lf 128656485138570) (lf 1008901980485435436) (lf 128656485138570) (lf 128656485138570)) (node (lf 15503777959) (lf 1044956066809110620) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 828752498637864996) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1044925280752042020) (lf 1335443)) (node (lf 125355399856260) (lf 1008922877850550356) (lf 125355399856260) (lf 125355399856260)) (node (lf 7315431437) (lf 1080963973643681836) (lf 7315431437) (lf 7315431437)) (node (lf 1117024664621465828) (lf 90169885884436) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745222795) (lf 3309941) (lf 1098993765584617520) (lf 11745222795)) (node (lf 26941055082509) (lf 136349106503696) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135158341) (lf 117659958689846) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 111062620389426) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893319) (lf 10940022812) (lf 945870278205522000) (lf 10268893319)) (node (lf 1107986675685277846) (lf 9150593950447406153752) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029675210) (lf 981902372551442510) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332411) (lf 9002749775282748817420) (lf 8255332411) (lf 8255332411))) (node (node (lf 6936696433977169445004) (lf 963877534318641198) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 102265856147496) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1004393987374891044) (lf 1876163) (lf 1876163)) (node (lf 3457287) (lf 81371108605972) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1105927) (lf 3490125) (lf 936842186350526506) (lf 1105927)) (node (lf 8486322024707295297670) (lf 684626311150501904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434569) (lf 123151745400876) (lf 62127843434569) (lf 62127843434569)) (node (lf 1126030764498567338) (lf 93469494558756) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 114359947894926) (lf 3539325) (lf 1044936275868319800) (lf 114359947894926)) (node (lf 91277957943850287122137102) (lf 92369177608216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443482325) (lf 15033172040) (lf 16443482325) (lf 16443482325)) (node (lf 139104664576213) (lf 115461874925636) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715094462613) (lf 11274838056) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614182553) (lf 981870486713892892) (lf 136901614182553) (lf 136901614182553)) (node (lf 6510321749) (lf 14966489108) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558125) (lf 1044912086343614476) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319067) (lf 14227767363) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1008898681950765096) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1044957720237375526) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 8117513229723985657876) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11476770955) (lf 3424599) (lf 936842188229836842) (lf 11476770955)) (node (lf 101716168335525) (lf 6420223621556246741008) (lf 101716168335525) (lf 101716168335525)) (node (lf 132506252353681) (lf 1117024657037197356) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 101166210285606) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 13087408144) (lf 9002947964452679057476) (lf 12013756563)) (node (lf 26941055115281) (lf 95667712540696) (lf 26941055115281) (lf 26941055115281)) (node (lf 16577650899) (lf 119861129461846) (lf 16577650899) (lf 16577650899)) (node (lf 7986667575) (lf 115462680232016) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 107214061027372) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 131951865233436) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218709) (lf 14093639762) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104597278908) (lf 8117450174931155845132) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 6509830169) (lf 16644595832) (lf 6509830169) (lf 6509830169)) (node (lf 1477224663142154308) (lf 8855419032465845207080) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7047274535) (lf 122608700719172) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 8560054952304818077732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 702640716170477700) (lf 3162467) (lf 909834881834975280) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 981863889644126224) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 118211795902611) (lf 837765193034842158) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279994892218925104) (lf 120957688315946) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117108257235077) (lf 13087473688) (lf 9003002008747719229510) (lf 117108257235077)) (node (lf 8929061901273685835922) (lf 8264979098121896673304) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354475983060) (lf 117653516173384) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710125199416) (lf 666609713886167052) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85837127663781805736280084) (lf 117660831105068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 819747494782402600) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 1004403881369075724) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 9003001976861882023948) (lf 1958111) (lf 1958111))) (node (node (lf 1351843) (lf 13086867528) (lf 1351843) (lf 1351843)) (node (lf 7315529803) (lf 12214255660) (lf 7315529803) (lf 7315529803)) (node (lf 66528037642341) (lf 81373255860236) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440943) (lf 846766897147379748) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p33939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec444f42c98f020b240e95293809e17dc1e952918142027c01143b1872e0ec2947c00f0b3e0222946c5a7002e08ea83ccf9b20f205cc79e528b813a462a944c4a321c14a1e3c58579250611bc4338869118622e4438885d0b1206ac26c52858f16150c93a81db10fa05fc3e5c8210f954a0e0aa872508de1442940c1eb029149fe39683668b1b15d42c6527d8b0215f427f527b8bda189293cc65f0cba16da93bc875115322ac45452758aea076c2a185889d673acc93a817702f237fa93ace3502e6385a759ce291c1605d47595273880a107c7b752298bb248a2938cfc521d21284896526f8eea1d5a6f0c397005e03c491583b09b3b36746fa84a11bc149b68458fa10942427a935d1c724be16da934c5a7002e08f2933c1bf038e05223fbc81f0fed49960e281cf0291498e2c0857d0a0549862bf85810919497e2fa85f10f010bc60fe82f0a4bb078c0a4525b854a0abc78652598e5a0da2248c3a50921495e1d085eb07a1432e86590d70852437a41cc2010bda08e23fdc8390ff5495604882bea4a71cb41b552518c7a01ac142524f83ce0e2a10fc1ff0bae087a792cf251e5a3ca41478f569e5b44e41458f2c9e4b3c9479982991e8149362df860ea493199433185b684f307ec02a8278a43b33cc674921d19ed3dae7b592491ebe10147be52499ed649242018f62a49707fc12f831f047d49262048f6b9eda3dac20d8f5aa48f105c209840121a1491601c8102a48739ac74c824b1ded49063c28748a47f1a74350836ca47b102c20390e6a47707ec02c8278a46307fc918482990de20a291cc5d70d9548de065802d0946466c8cad19501e11ec643787b0a46b00d410b5233865a1ada918c035043d48be3aa922d897e1b32915c82b0f67207c3d95229807a0222913c41b083a386a912c5a30b4a1ce28abc5f722ad488e0fa838ea44307d41c8521f8cae0e1c16e8091057948763c2871b0c8614e43a5867b243722dc45c888ea433027405e521786fe0e4290ac6570c8a19ea909c5750f1a116c2c5521183e20e42907c5c70c6207ec02a91a904ee48363fa87d6a41720243d65209a3ce1e02903c1f323c548163838780a407016413b480991622022900c6470c86317210ec1ff007208728ffd1ff0b96171c87751ffa012170c80551fd81c61252186c385061947ee2e98088a3f30e8402483d2a3ef00d404451f580c20fd28f9c15d02b20fd28f8c5810256008c0ab81d2a3df230c3fd51ed8aea162c0be91eb90e647a645c87c2a3cf1ca439385b6a3cb07c48f1c09d017d086e31a8666811307fc10d4085810a0024044423b840208ea8eec06107ed455e1009156a11b4264202908ca20f0ccc1c94f679ece43748ee90cc9ecf3d9c20384051ee93d9e883841f1ecd3b5675e8ee5080a3b528f0c1b3015d03060f880c0a3bf054c28951dd881a10147ae51db8cae088c15f51d980c20fe28ebc72f0902148a8eacebd23a73b9420f8e12a3a3474486e841d1ee9474620d84211eb9473e7b99121083e436243cc87b10f147360f880bea3971c940aa834ea3931cd48e3c65d0f0147162bf87370f010ee601d83b8a38707d41c951c18d56038c17d51bf813a069e0f880b8834b06940df81a6a37b12ac06480f2a377170410851b98bca010c1e551b78cc21a1a8dac16b0add46ce0fb87d7042146c63968780a35f216c46187b4a35b167c2cc83d0a3571d0425486b8a35307dc01482ad0425469e1ac81d29113228c44451a58316074a8d1c7430d714686377812d063d467e00e80090771467625180cb01e5466e2e58212a333076c0de85890f9a230c438519781e646563ee87af91161eba380c7010f01464e08b86d70276464637e918f8f7a21ec457518d83860704168877b0641462e33082d0a3130e1408a86d9061e1bf48c3c811118622928c2c72b0a4504362e98218820f04340058106a30346048c1c2a1053e386a8c0ce01054e395a8bfc05f00fd45f63828780a2f30e8c8bc517b8bda098c18b804b047945e631e806b07ed45de06a80d303a545d60ff825f042d45ce0268022a29308148a447eb8256074a3cdc79b0fd520be437882e9073230c446482d916220e23c8c791105920f644a883c87770e7c1dd47f591621fd2443c4092109214e09181d28f2f1e5c42947938f26221a405c797101545c61cf84c5076d22ce1cf85d907711f9645987e4877717541dd44cf873e17441dc43bb899e0eea8b7c7890df145b6262916b873e0eea8b2d1651e26174478d47e391621f8a8b4c39f0771459e0ff821ea2cb174c2ec8f60a2c7077c2ba84510b164586059915f90ee1e9e44a87a6a2bb079403e81a08257049c0958022824b04a40928022890715fc04d80230906148c290863907ed047608f811d0045456e395815d0a45456632580770849455e027823ca2ab0de48a9c1e707211b4606b82fa8d9b1b442ce86cca2a3453c79282ad2089453e150829f05123cb27e9cf0d1fe20a6c7e94f1fa0423fcc1538f1ea29b0ab41508f42a17f19cc33890bea297106c770514981ae1a8417d514782b205741fc420f83ee083a8a2d145155634542288aa8955711242268435155545162259143889e10e46805141808e44fe02581d2877b00dc1de513d8066042a89dd13b1c3e00a46ff513b804e00b47005139855e0a9414c8f24a26f0a6415282ab1fa5) (ReplayFast.packedGroup 6 0x1ee441a87ed10ce47a444e813b027a043c0d881b9022e031408980eb01da06046718cdb0dde144427483bf07be1c5c3f7874904ba1a3c2fc860910fe33cc32786848fdf0dbc38b874b054e3042301c6032452330c5d78af716c2075c67b92df2436041c66d80ed1f3604f47ca858f0f763e5c3f783db04b9486e9148cc3175e2bdc67b8e9506de4b7421981d70aa633a40a9871b24362a7c03a818101661e9c3e352dfa4522ebc57b81d706de394454f92db0b264b7466d80ed027a1edc8f4818500da030296ec1d706de13ac2a98ce319d2045c0a9871b02761ed43db886723d221ec0c083e5080201b47b352db88be33cc95ac2e11821394692d8bae8c072bdc5b081d719ee4b6c67787870a924b0443a88710f72219c09d813d0362045c06280ed19c6336c2888e5319b648bc25e8e5087bf27744ec85490f0e112403783e107be1e3c301841f11361adc3a64e519cb23944724869108ee172442892b48a2311b423d8ce90e36144296dcb6119ee154457b8b6119ee4b6c0838cdb01da387a96dcaf703ae13ac671811702761ed44338e530b1e12f42a98e4f1c9233a438d83fb10f5486e219845f19e633443c286090c86195433a921b0e954b6608b8ce2a5af227444252d58e964b4e44e88729053484c8af80b08fa320a43e847f78fee1f4a968c87f10e14b3e3ce8870a59b079c1c9516183c2114403b91610b154b2e00287d0a593394c0ce80771c014b1e0f68392a58b06f444152c3815e19ec3d5c7ab11314abe2e4929ca50f222c2cb5283872607c4935ca9f24b70b7c6085255812602c2925c54519dd48f63c392378a924b0290ac49f1f29483e70f84a31cb1480e7038e99053639ba8f6c6610599477e16982e105be31dc679928b153d476e07186ab05f947463dc813a8f87076c3e151cf840249aa241c0990905471e925823aa33315d48cc51bd84024aba8ddc6d7250d46ae0ed91ec9e5b0a8c79645898f1616228cdc785242946262e191aa919b172c8d148cb85b6476a464c32b2311231e8e891ce918b15dc94148c3881a48f245cc729238d22de155925a91630e1c92a48ab83ee48da451c2ad241d2256319920290f715dc8ef486f805a466a435c1f72375208601791bc841707dc10542bd870e0af213bc1fb04ed0fc61cd83f08b1715d42c543cb87320f2a187c385061d08ae0fc822a845307e411442bf870e0afa185c38506150c261c2830885830e1c160421183ee0842106c1f70419084e0fb821285e707f41794477873a11da23ac39d08e9144e2bb8512885f15ec21747cd90421f3240bc821102d200e41088028fe720843f947bf90421efa3d5c8210f5506f643d81bc8f9321ec3e4483f90f620fa424c87b109120de43d886a8f5321ec3d4481f90f620da3dec87b0f791f8640f87e0901f207c407400590de00123ccc8950f31224e44a8892908f225442347ef912a1fba42fc8ab10bd20d64558834913b22e445b4869917221a242bc8b910ad20ee45c883a903722e440d47f991721fe243fc8c310fd1e76461879c90cf230c433485b9186216a420c8c31081206646188189023230c408488b91162272426c8a31099201e45188068fab22c43ea478f91621e3a428c8b110a11dce4648772918323343b94885918a1dca441c8cb0ee52206463877290ff23043b945979102165a3eac87f0b2d1f4e44285968fa3220c2cb41bd8fa606f23e7c7d103791f363ea81bc8f3f1f3c0de479d8f9a06f2022c79d00891e663cf8044800b1e6400247958f2a00123c7c78f00090d361c1834c869f0e0c1a7435187060d42288c5770a2113662bc84d889af15e426b44db8af2136a216c57b085910c62bd843088f30e7423c52c18aea16222c2c5750b09161e2ba8586a30b15fc8c243bd873e0ef291ac1ff2469484e0f09212a47718cc91d521983e248628f9c3a323e547d61d191f4a3fb1aac8fe51d9874647628d4c5c72351472e1c191ca821b07fc08651dd874647728dcc39923710ee61cf83b8a3af15fc8eb5293806e45a28b6c5d122d9456e2ae915aa2eb00e48ba5171807645c210bc1ff042d08660ff821884ff080c13f428384060a0a140c2030501147e2bf851e876f0e7c1db43b5873e0ed21fac3a307e90fce1d183f28da30814368448d874a123211ec201047908e61008238847f080411f428584060a1217bc20505ed0bee10282fa892b0e9424a448f874a123a11bc201046d13a62c084e885ff081417f42f9840a0be217ec20505f90a1e101828687a70e841e943d187420f421e6c3a107990f3e1d083ce87ef0e8c1fb43f987460fe2249c3a50925149e2bf85268a4715fc29145218afe1482292c57f0a49451e1d191468b2715f42c9526987424a4a930c3a524c1494610192508b6b16d4934521783ce485a8e0c20523814afe01b84cea2f708048bd43bb80760eea95ec5cf0d954aee3308688a4170324178920b01e54ae605f804704751f0e2ba858910e622e43e1838302a246640c0808b00da02e295bcc77013a074a95ac89b0d6d4ace09c92b190ea1ee645587b8a55f08dc11e85f1059d4ab633082cea55700bc1d852a981e648ac1d852a78b4a1b2a3f6c8ab0fd9218e43d8862902722ac40952a5808e074a951ccf325431984342529f83d602fa94ec6b7076220a444f529b8192378294cc4c1020d4a5e0f68390a52b)) (q (ReplayFast.packedGroup 6 0x1e492d81d90af6024c05987a10f461e748f481810a9a336c27c84eb25b22bda972c5ed04754b8e608864b25b642628acccf722b24adc74881b922b24b6c6085159975e4adc0dc845f153e330c668809322b22d840f48c1100ee0b7c05687a50f720e4c192858f1d2a152c66d84f909d62bdc67181dd25c3045c09d515986de15440ec807501561e8c8f4883b0302052c0a9815119d232dc39b8c110c96456421383e5075214942a98cdaa5bf338c2758cdaa5bb07a42b18592a5b72ebc16992c9a36e31da95bccc3086a334295ac655085d483e0a9853d0e36144a8cdc8371179223e2258cc284af095c33d45118e3a466c32b8275111a47bc40c8511057920fe0b387370a491ea6076817e837320fc0dc867f86fe2d820dccbaf19e64ad466186090896304432380790cf2225c3d481b9153e076405941b998220dec65b836f175e33cc95a8647198618242258679111e1fe4158827518ee09cc44691ef03720b3c3328627214d19e633f87650cf120fe5d78cf319861824225836f19ee1e1432192b50cfe225c4478879107e22749648b61241e33bc2a2874b0e3a0de465b520f99862ebc679844b0c1233dc95a86430f0a19fc44b8879107e223c44e92c916c21ea4448883506de07a4907874b0ed64adc90e520f8a52152c2c98cdb09f22bdc90783e3153e10740ee80b2a59333cc67b86430f0a112c1b785510e961c543b5871d243a32dc0b38c1100f2109c21283a907ca336c292855319de076c2c552b78aae428a0dcc08b013a31dc32b827505790316062837f03714a8e04e82cea43747ac0c04e5198ee19de04e92ac83732d840dc8cef1986151c0dc8cef16c219dc06248338b9e1892418c151030119de0ed86770892161a33bc1db06de21cc8f4837b182232dc0a880790301108e030808687c3104479a425d830247ac2c541b996c20f840dc84f9243506e60f780c5175e0dbc12e8a9f03b2496c33b8593198613e42198cdb03721e8c8f4883b00ea0ea40c084230296054c1f28ce90fe31cac292467783b21554674807502a606043e387a719861134059425d83de2ebc1b78cc304ba164c27c84f30866117c66d8ce319e633441d48609256a19541e083dd106220cc41a884123d22244218842d0cf206b40d9840d03010976062855f19b6330c1d48baf0cee09747209229246a422484084191e6909765d780c50cee157c66d8cc30752155467481ef0866117c6798cd10c120f9c1c98c11064a01e412e8423107e1fc233bd2b519e6117c8db867687c32d845d78e5107c22a7c5d7925b1c8248d403a8e06a437153466d43e18a5207cc2c9843308be330c6798cd10a9a182495a865519b613ac67183c107c220c441a8841112210b420486789ca32d8457b92a3153e2ebc062921b1ca23a5290dcaf716c2157c0838cdb01da486a951c1f3175e03141b7924b2546164c22f8cf3256a3a52951c1d70abe155466d8ce901da054c09e817f250747a43db524b864a0e4a90dca9f16c201d4608808505be3bfa12bc7f30b19031612b8cf72496095c29480c5198633dc0f48593175e483c54f8c1105be390410c85d71d361d0474c520f8866117c6798cd10f0a182432a854b0c86336c33a84eb1122338c41a8f96a1e310d41f383c121e1408e2c7915c9f2f0f041f0451183660d4212bccf70a2233bc3c380c518223e5c0f18cc3175e0e4c1928331194e408c54f845703c20b7c2c588750fda095c12e82230bf218249518c76a0473e5c06281e307260cc41bc90231822078c5d789df13b6062c03e819d00f6047491a8da91fda0b4c95b5023994e32dc6088baf237e02e463b809b01320b4c13a8223046e09fc8114511818a30447cb81e3198633dc5d78393241e486c19281e30a21483e16f82d3153e31dc96d91e49f2f03140f38cf71f2e33bc3c38af703be4b04439889d10e2206443a87ed0f7203141b78379182232dc38e874b07262bdc5d78325068204ec08781b1022e0d3c1a88ce305de0a3c377825704420c8a7cbc0c51822330c5d78393064a0d047cb920f24372a7c9648e952452158474583a919b5483e6618baf018a33dc288c5110b2646960ce80c09f2f30442be82df23be0b4c54f831718ee4b6c04e91a5243106e62198898818b06e406292c68fe721e444b468f8f5602c20dccb6119ee15440dc460390821e820dcccc3175e2bdc5b081d7018a33dc94181b919de1e1c96088770f4e0e4c0f88f968373470c062cb6119ee03140dc85490a9e33bc27c8cda837303141988ca707122d846618cf7175e06e4677878703b6180c91a868f258221c443b91ef0f4e1fcc7cbca9f08ae226603a80b28fe746fc05c8c770116088c66887ef8cb60afa347d235175e394454f91bf0cef31dc1698c108c072d840dc8cef03b633dc3c38baf06de4b0443987f91822390416f82d305c22a7c63b8cf3013a46fc33082cf00da09cc32582b287bf17ac31241b9818a06e491483df028a13e43668cdb1d163a6c2558e228a23117c6798cd10f0a1824321865504ba19dc3f9889887bf48d45d78e51153e4b6c06041b99c820cc46538325028a13cc67184f902361b7c70f8baf0d9a336c72c920f0956392426c8865102e0c3c1258e5501d717441da40c587120c945b08cf7068215446618baf15ee2d840eb8cf706de180c67785750f0e4b0443a887110e6) (q (ReplayFast.packedGroup 6 0x462c13192a0a2b34bb457b80c5071a0cbc6538115070a0c941c881bf0a8e02448ac8cf723a2054c0a88ce9196e1cac92c9253238245e429351d18aea07643ce88710b0d456665381150f0e135a86ec5490f0e162a6e6c0910161338e06285290a621d743958ce893bf1ddc1b5483d82a2053e38e8350818b4adc671814f107a0794062836f06fe0de49768cf7182232dc57b871d1b9a06742c989df19dd373641e8ce30181214e2c0885299c720f43e0845f19de03140a7836f06fe0de49768cf7182232dc57b8cdb8e3a277e0ef91de907b2a7c0dc8a9f13be20f2661c5f92541277e06292ed15ee470c1978ca7022a0774608832500ee456241eca9f107a33ba4edc0fb01ee008a447c4bd09fd20f60f0814f06de0dfc1bc91e119ed1f06679888f0f811f1e0f48593033a48623e0c7c7153e33cc41e814f18220b5c63b809d018a1f049768af703d20e4c1978ca7022a0dfc67b8379196e1c741c187850afa277c4ed8cc319a215ec32a91bf031601ec03e81d30256338c1e086df1102223642f84da90cb06748df483d829e1f040f48cf3018a0dbc1bf8379072633dc65b832f0f0a190c6e68dcf0e3a329c6688655243a19ec2ab888d214621fc2a586df25bd1f1e67987c7029e1f040f480c5182201dc976839315ee0c9419781dd194e04548e880b28f8f0b8c60847c199e6053c67792eb06fe33dc6778cf30c8615143c6814f06de0de465b871d0e9622f443c858489af0784215c58d256204ea1e3c3e5085d0ad6039921e829f4adc0a792d9078e33bc66181f3018a0ad4679845f0b26157c2aa868b0d0e336c67486190cba0ea406083b523ba4bcc66842b598222d840a792d9078e33bc03c8cc303e6191c15a85930abe3dd466d83a921ba109601b83b6856b0f1c67792d919a219540a78c110c8e2d8403c836f198603141bd92ed238632dc57b8325065e075c6538115056a0b5c63b809d25f610942a6853b19b633a4275872b19c60f0436f84db10c221944238817085a0c3c1f282210a4a0b2c168816525fd10960eb92fb02a20e0c2bd81810f8a1f043e387b910be219c3ce883d0272276421280ed19d20f942158cdb0e56147c275846d09ae338a97dc1510a5215540c08ce90f82219c4ec42b5818a0f1c67792ed15ee470c1978ca7022a2d841928cd11822191c03c836f1986163c74a854d19b613ac67183c10dbe136c42e886110ca1fe44498817056a19e418782070bf2088413543c7878e053c5b081db18220dbc1bd8cb702a2151c03c92fa84bb151c03c825ca6070b2c16892ff8cc60a1296cca9f03724bfc6778b6118222a7c03980c525da470c57b8325065e4b6408a8ca6a6031ee43d252ff953e11440a78a9f16c2304403981d906de151c1bd8cb725fb054497dc18125f347a44398586a5ef1f8441552f5a2be163290fc2e3012209d4057921f23de1e82979c3e721994bc60f5926b13bb07340a449d98e4a0f9c28948bf812e10c20a7ccf716c222fc67792b7182215243c381db06de27744ec858b10e647a441d889d00f2192c21381850e9a00bc2e4814ea5df1cdc29352ed83da0ce41c952eb88aa330a974c5270a4a11ec2b852e787821b7c971c11b09b54b6e0a8854903b621cc8f48075030149ae0f580b8917f4adc5b080c5117e304403c81f523860c9419c832f15ee329c08a926b153e4b660eb9159a2b247468e887a4a4d733dc608864b08be49aa96ac00b05f549ae343868b236e426432e826318ee40d405f82b901320a0c82f519b806602028acccd1012602aa45fccf719e6190c95b80c506de30441c081f507260cbc8ac88bf21320b5c9038c76a2b32d846088079153e02141718f40917f2d84668882d19d21cdc0b3858f0a4a148c8bc91c106d920b632187850aa2054c38d83e70e96466c28947a38f8a19fe3dc813887e31d2c104c7cb117d06e62268cc2818b082433f87a319de151c0ed92b703720824062836f06f6304465b807902a206043e087c723d220643d388730b161d841a88273051209d463b8661059e022c04e80af153d0f1e2248cc2841333dc10492b725c606e20a7c78703b615242c58873113a20ec8f48871108201e432591df084e06040c284250e9a1dac38c871b0e2e06cc0a6814f09561adc44d882d0faa1e3c1f883c708610ac6141836c84131e8c6778cf706de10cc8ac8209153e07841588b6106f247866088cb70e3a477e3c385450c96394696a858a85631e8c67781e10f0e0dbc2a4858b10e621dc8f487a7056201cc60842b1a3c20602104c4330f4633bc3c381b906de330c668854504122d841bc8c11196e192c38e874b117a22d443c88190b1606a41a8827304ea3942104c7a319de15140628787175e0dbc4ee89d903b6162c4388873108247a43fc883b113a304410480790c960604158874b084e10943a681b30c661dac38b83a908621adc1e19286a2b32ebc9358433018a1e8c6778cf70f0e0dbc0f883930a8a45641bc8c11196e0a24150871d0e9622f445a88791032162c0d48350a2b31e8c6778cf70a8a2ebc0dc80c50486093c3c3836f16c2076c2c5887510e6204c8f4889d18220e0403c91df05a60a840c08c770e9606c40a986610ed233a48e2830f0632329a3d1d2b7037230443d192db1d211e8e8ac837f16c20dec65b81510706304495b81b9175e0dbc22f8a9f19a2) (ReplayFast.packedGroup 6 0x38729e9c7d9041d4f4677d8e59055a301a9e7c1310a014f363218d0aa79738dc77c8ef70b724f2c70c53c781e21adc23b8131278d4f2e72a93c98d22032c0fb82ad115621bc09887d70fba214444584770d6e4f1e26986f30a094f168ca91a880d301a4035836aa7871bbc99953c18b3616641e893bf80220fda9dec03104254eee0148e0c8fcb006404347d98fca1f629dcc87f276f229437e53b58032020a9d9c70f245d4ec6068869908f1203e179880f0fa54ebe2608ce8a75b166c2d586c8a75705ac8ce53a98022020a9d3c00b274b006404051a389461a448d152c38c864b0a9d1c2ad041d4e86385861ea73f12cc24847f78c661fdc91d539d8b3248c29c6c281271a09fa9cdc117265e463e8c78138a53712ac94d539780624e5c1085399800e004c08453978fb21e4c9264899913208429cac58f08d508363eb820ca727002c8b553918b460fda8b1c86309b534062e0916310d52aae1a7923a954f15ec04b81bc95472a8c5558d0108762a9a9c7c5f7009e08fa9c6c5a3002208fa9c5c01101014e2626e83d2a70f14548ec53858baa0ed21dec5d509920ef28b6c03b22d94e0e444864ca46700f42ec916a901b1a4c064938305e2203440487b1113648cc0785383864e0ca407892950d6d4e0635082f8a6ff173c367537d833244f29bdc05f04fd4de60ba80f2a49b0f5c2ee924ca6ef17ac1e9537581b204229b9c2130d6e4dc644587dca6df16740058088a617195c985536d87061c7443f44898b4a0f44244536b840608041664489891213a29b4c61d0d091a9635486a4a6cf1c743a5420b805a082a9b2c07503b206029b1c1f308be164a9b0c6bf0d8e49228f0c09723c14d7e3bd8684a6bb1b5c08b84daa60b078404993050b191d96049886110b6211c43884310eca4d329adc1ed071545ce0e980dd22e54d660b387370a454bee3c392faa6af026404d8022a6ab054438e834ea6a707d42c953518dda0c8a882c52d07ce10dc882534f83b221c443b879d0f4e05b4055534d83c2115c2c6534b8dbe046c187534983e24d1e19d8392a68b4554981534386ee09d441e4c2986ee0dd461453418a92060299fc1170dae136299bd31b010d0fc61ba83f090fb3a1c75782511c89205e2c69339102e21f2900d3372402316299ec1db02a614c490dd21b25814cae195932aa677206441e53398656045436c830e9e373c6c15682a71fdd3c6e79f82a11e353f967f28f3105423c3a7f2c2ad054e3f927fbcf4b053e3fda7c0d01f214e0a7c7c05337a402192c6995335a66a315c2988b46a66b14bc2a48b3e82c34944101852700ce058414285ad00454cce09684e89ca31c6c728533183be04ea997c6d70df14cb608a811718354cae08a932081c33dac46190d1083e444a06ec0e101ba074a994c47b0a0d2dd62a285470a5a2dd2993c2a720394c962a2854715754c8e27084d0a6431e2c215c1df08554c7e0038011010d4c7619791c2a637056c0e953198aae164a98bc15b06d54c567f38f33052640ea8acc11b22b14c4e30f826c817b0a0c031805f01792a8e21b845108922a8a97ac15b24b118a635086ce8c4f189c2cc8628a59f43743e7d15f015d08d6050823505a11e8e3e780ae8f3f078497a80b08cff15d408b92cf0b1905ee0a8838303b21e8c0bd80a70cfe1e7a983d30702c20bda983d1c1260e0be2988c63b05094c3e2328592a61b1c6c3a5530b85ba19ea984c7a303094c1e3548522a60b10bc97fc84710ed4b4e2a081df25f549062a0871d24824b4c90952fba5824b4c3a452f7892a1342728c7871ca14b6e168822f046a0d02964d29105a14a0e1d283a30a41494e0db80b0a2b31b7c1864cf78026040a679d28302f522363c281d90c8a01cc961484b911a21123e6c7cd109533be1978392841308240c047fd90361ff21f8c1510e3a0fc40c04ce9828a041a54fc2090e9106e611085f904dd031606281b924222a7a671c1e90b25334696992c084b7072405f41b98372096a65bd08d2101329e2cd85ab0d9d30462eb8218975f085c10c80090b360a0a12dd2db04b52d867718e4f048e399a57bc0ed02f9226697b83b084b7494c54f8b6118220314679839103da2bdc0df838d244233bc2ba915904b6338c43a8871102622649648841064a03141c3809105b22ebc1978ca7022a1e740a9815119d232dc39b836905de470418685270ede0f942178cd091334564062922119de338c43b87a71131338e86e8cf719c6161a608cb61153e096c608807305c6021479c52f390b64bae438858ca5bf163c74a48cb80fa47c23cac11302220bc44058794829f05440a747fb8cae232c3fd867a82af055c0ac802284b7096c96dc1f1018a0e420a7c375029d4b6608a813a8f9f1e9c3e752b790d2210a09ec58d256204f292dc4f30211096e12d9253818a454a90fc407211148763748780a4330f9c8f0c65b085d1a963528780857b196c15e51d18072459a8b1c60f0f261f628acc0c503c248846774c778f1e1f5c109425b84b60314910425ba2c645645d78b6119de151c54f807503b203141c8838d03860c948e88c772316088492d825a99870dd496d425b81661e943f68cc304b5474616c80b30f4e21dc2c35163a2b22ebc5b08cef0a8e2a7c03a80c519e60b943c69163252e2bda8acccef08d62d8454f80c507220e340e1915918ee)))) (q (q (ReplayFast.packedGroup 6 0x162a36ac0cb0d224b2a32cc77f0d09162693b85848a271fcc33e439d879e0f34003859922d10aee06c849484f307141c842138b0215fc10942698d3e4982113c19f0ad1084e06c848e82e30e948fe416d8a8a1be493b92c0812b07b419e839280df08040ff8268808b15d42a086b50b1249dc37c404181ba4e7a002d3cb27be0114002803d0076387c0658691092e0094004806f1c9a0fe4285847910aa1ecc020406f807a089a020d19d02ea4f82002c04527be1a449e58497004a07dc2e5809500de37fc10982ef00820014149886f0fae1f7c3ee87f510a21ec44458479233a1ae435b816d02ea1e0c38d874b117a22d441b88191556144a020c691092e009400491a927ba1f5c0ba885108f2142c1fc84bd081a3b5a002c025012a4f7c2e593cb092e01bc6ff81f70d220e7413c886f11561f5c3ef87dd10a21ec4445847908ee467435c86b70aee045c0b8816d02ea1e0c38d86d70e9622ec45e885f106e136c2898057000a01040de84bd1ac509e61098025012a4f7c2e593cb092e01bc6ff8045006e00ec00482bb04f21ec48ce8799050a0d4c25e8eb284f3172c3ef93e727a23ada109c025012a4f7c9e5806f0012084c156827905770ab43d74279897a3bca109c0250b96125c6ff81f70d2221bc45587d70fbe1f743f1880910a21ec4445847908ee467435c86b70aee045c0b8816d02ea1c6c3c186d7019e0bcc17883830656464c09d87b51022206442d879d10fe4d2c41e84db0576178412381fd808608a2067c4bd1d4501be04a93df0b96011434893cb092e00ec012800900de0a7c711406f84261f5c42884790a160fe4717850d00dd025602293df2796002401d86910196034471285cb004a025410987dd1116125c2e586b91c721d04037409585520a4c71493d11c4101169ef93cb0076033c02280cb1c5e102c037c4bd1c6901169e593df019e1a4424b803d0076009400380451c3e38bc0fb85cb00ae02543eb806e812b168c315839d10a21f543c7847709a60f249ed406fa35238e2022d3cb27be033c01e806f27be4f2c02281fd0c561a4424b8025073a172c6ff809523524f749e287d70fba05c440488510faa222c17982f108f211dc35c86b70e4a046c19585770e7e04ec36e933b0f6902569ef85cb279601140fe862b0d22125c012839d0daa21bc45587d70fbe1f7440488510faa1ec444582f108ee467435c86b7065602540b887830bba464a022c7970cb2172c01e804504f2033c2d1862b0d22125c1d98025073a215445087d308ee1adc37980950bba0f243d682110482189477b47ad8fae1e3c02b8eda812b001c2d184d307a6033c764840b01291e5e32c803d008a09e43f0886f0dab0a7c74c4659807a033c037427983ee395a022c0cf007a01140fb806f844e3932022c5c30c561a441ce804500de1f52022c045004a170c8d185ab007a002c3eb81191c7e390c3cb8e46844f102c9f04119855a21ba037c025019e168c3488497007a001c1ce885108ee134c1e9806f0f1e0f2476487ad012b12f4767406f80ae393403793dc808b00942e191a30c561a4424b839d03f60a6c04a80450fa9025614d81fb0fae21bc04a404580aa07ec3fa8279008a09da067c03d019e395c04ac03d27c501161ce88510f1e11e423b8119012a089c1e491cb10360112067d3e505de009401d84970c7a18ac348839d03ee172c73f93e70196033c3eb87dd1a7a34ec71c8e210fea1f5444582ad119a228c13c86b90d6e196438e87830daa221440d834ea7cb00ec9f28e7f01a2032c7124e7f892e172c00380250d2218f49f387dd11161adc35c878303ee18ac1ce87d70faa21442d1847908ee15dc269871b07a64fa421086dd0f3312f473f46dd8dba07dc02a88a30f1e0e1c32c8119012a089c1e487990ee54fa67418ed300aa0f243c753e7a352084c1498e82a7cb00f472b93e388424f8625e8e52a7bf009401d8e3b019600f472c93cb092e3bec9ee8175097a3bd26ffc2a91bfd4f768cb91a88f5b128c34880cb02ea14348ce847910a21eb29edc3d31c594f663bd8682a7a30d4c14253cb87660ed276ec72b0a3d37fe0b9919704251ebe0fb84a30d22032c0ba919d0f5a1ebc42887dd08f221bc285850d05263b6c74185fd8c7a0fe21d9c037007a00ec004859b0baa0ecc2e885fd1bfe128c77d8e1d081a0fdc76e53c98b1e11826ffce391bfe166c20683f71c5d051e0a393ab8286074a8dac56702ba15c2320c5090dca14022fec00b00124f2c2fe86408f2f0d4c17e46418b3a166c71c8e1f1c7637fc34891a90fae1f743fa88511116233471486411c4a4ec428583f9081a38ba320c2fd06860d4c9ec8e208bfb166c2dc8599004a002400380cb27a21a442fe8e571c02190442a88510f66226c72b8691233a1ae48c4816b0e76394c2b8858f0832393a320c4790a160fe42068e4c8bfb1a44065839d03ee4eac70d85fd08ee11e4269850b07a60fe47078e110bba18bc28685971c2e222c3d786b9233a1cec8da45fd83ee21543cb88510fc2226c435886f0d721adc2fe86410b2d4eae0fb93ab10aa1ecc3f0919d00f221ba9d5d3c903ee1a44065839d08ee11e4269850b07a60fe47698edb0bba1434779840107d63b942cb858f0f5e4eac2b451a3a34605cc44f87b123394f66318829b04f14f5e188823ca7ab1cb43ac53d1a7a2) (ReplayFast.packedGroup 6 0x1e2c99e426d8bbe09b2001c0031a9609a612a8d48800735141eb85bf0bbe17e400182b1018600bc1d888250f2618343368d4880073514001826884db183433682111b4109a61eb85bf1b0e350a001cd45018634fc00180311a85000e24c849707ae16fc1cc85df0afe09a4136879108e21f5400183cb08de2712238c5810afe11c42398cde84db15f42bf87d70422364c6d442698c5618bc2b58d5882e335141cc85df039e1df42fc8171044e0ac469f8d7b1b3e468c0fb85c11b7609a43bc87af1b660c8412991491b621a641368db50b2e08446e087d71be61f52136c5f902e20ac46cf8d3f044e35ec8d18dbb04d21de43d78db304a61dfc2bf93e127b60ef46db8db90d0636f46e0826d0a1a19ac5ef47799b86127c24d8db51d6636f2134c5f902e234fc1138d7b0562367c8d18dbb0b8207dc6a283990bbe09a46e186910ef236d41eb85970762208c3ea8df31b811de66e191a31b761de42bf84c527c23acc6db8dbd1b821d5c69542698bf205c41588d9f1a7e1ebc6d98253098e1dfc9ed8db90d063704136866b17a905c66a280c302e2202c6da85bf07ae37841348dc319fa030c6a2880b1b6a0f5c2fc85970b7e0ec44128793039e1df409892630de61c3c9268db306420c9c64e426999fa030c6a2880b1b6a0f5c2fc85970b7e0ec4413888b04d236ec0b886911bc21adc09891749b3b00248b34cfd818635144058db507ae17e42cb85bf0762209c445882b0f6609a46dd8cfd1b7a12fc6e186910afa471a67ec80b1b6a15fc2018db723ea37042108d7a901717e49ed880b097a36f46dc83fd1b6e4f846bd84191b81202e0618d451bba36e41ec88a31b6e10a467e4269818635142fc8e471b6a16fc2cb83d71c8e36d42c0857f074a47f46d881710afa09a42598dc30d26378489e929c84d3391c6da85810afa13fc13492610de6370c346929c82e316042bf80cb019236ec0b88db08b2f00bc01882b11b3d10e60fb886f241a2252061cdf901850fa621c8bca818737bc6a88da50b8207dc6f7849701ce35141cc85df0afa16042bf84ab1b3a370c1d291fd091e49846e980c30032004c2d2868d0b560fe46f583e905e20c0411e824123664e5a1f4c80b07d2165a6d2cdef0bf237d46fc8dd91b4a12ac6d74dd9892e039c2c0857f26e237642558d9d26de370a6ecc4970b0215fc6da8dd926df097c247936f24c14dc624b80e726e137e66fa849727c937d66f784a11aa137be6fa84970b3a49842ea8df91bdd37d624b85810afe37d49c98df99ac2128c9ee8d729beb4f9c24b80e71c8637be6fa8df9094637ba6fac4a9093a37d29f3c4970b0215fc9c9d393091d4dc62be85810efa49943898502a3671bcc27f51758de6498a89ec6f30262141a6f9c62b0c5e15ac6db4ddd8bf24f6a6e8c1972335371e30586b697c72f8c21e8bcc9b2f4dc41084d93833215a22efc5df0bba35162c08d5524d235126c7c1f7101e1f5400091b29b1b091c6a24d87806222626bac05f050534ce0cb913c8f5f1c3c3d74d3184a235223d7c145098e498a1ddc3bb1a7d0fae18882f887d315fc1f583e9199515ae2bf91d885630ac469f42bb833215f42bf84c10ad10ac615882bb033215f42bf856909820ac215dc2b1044e35d426082bb0f3215ac0cd8ce88ad71de42be857f0eb2159a15dc1c50ad50ac66c787af1b1e089c15d87991a6209e43bf877903a2072c0cb9231246a45d416883810b361674976832f248a1b4400c82b09a63361c6c587410f2e3632649c2fb06d90aee6c7877f0d0a1e648ba91d10b36167415d8d6703a21dfc168857d0afe0fcc6998c931a6214b49004d319bd214346f94c9398ae34c416b8c929a67371c2048dd096ef34cc5bb4d8f9b26365c1138d750afe47d42048d8e9ac712cc1344227844e34fa25cc4b904d1089e6b782271ac6107c6a84d63898a228a699cd310a6234ca113cddd1a7e13049f78de927d21de46b18759044e4f9a9f4c57d0afe4fa29f7c40d1ab14fb606b8102a7d700a42e0829f04a2083a2b5c56b07214fa60cd8568a7cf101c6ef456b833615f42bf84cd0ad512ee1ed8d5c842712ec10953dd8afa15fc26493dd044d37766ee8d3ea73f4e7c09c4de58b020e726eecde51bba131473f53e38f6a04ea3e6c7cd085d4e7e3df88c0857716042bf82ba9cff1df473f939e9bcb4f8c72183bb1bbb37949f384071bb94f9e2058de4a7cb09a46b047f38fe619ea6f2cde5083a375a721ce43273d4f8e2638d930816363a9dec5cd27794f862bf91f4a7bf22a44404227877a15f40e281cb0afe0eec11353dd8eaa159a3d6c6910f5a4672759c4bd1d654f6e3bf93d18afa1a1423053c58172118a9cfc57d0b02140299dc1df0f164b0494ad2770df9471e2bf919d0d7222ce0b588b2a3531a4c35c51a3896a084a767c59b05093ace3bc857d0afe159c2b4819d0eb139fe0a2871324f934ae28687411a55391e258857f0b02123c930859d2725390e932870f24f938be005848e9c5312f41da4e258b0215fc1fa83f3003216ac24a4dff8022471a6b1c57d0afe159a69dc74318252aae2bf85fd80d617f22b5c7550ad5233635082fc91671cec2b6403d807a22ca451c57f07ea0fcc004859b22d520f645486fc906f175c91847af8ef21e5c3ab47ada52a1ae23ccc1c507250af604b82bc8f2f00e410f46dd8a26)) (q (ReplayFast.packedGroup 6 0x2f9e5c58a6d971a18145c0415f858a199a034c5f90b3629b40af8a75054a0a3c034917517ce3f5a034c15f14da29d415282a70b361ddc2ec82151e2a30a40348e611ea210147a74c29854a0a9c6148f5308223d3a614cc2900be020c04382831feb02740f280be9e2b0a3c15282a70b36382c34a8e74868b0d14800840d1e250d1620f84051e29057e53685f90b36057c1a285d71ffe45d41458fe117cf017c14182c504d50d160af8a6d0bf2166c3bb8759068a3ffc8ba85db05163f8434a8ff904d50d1610a834517ce398475b8eb38546386a5f3ceb7232e19cc77243458b363adc151828b1d061a5470d415f94da17e45f3834502be09aa1f5c05f0105057e2ce859b0b321ddc759831105f6004c0af823f058a0daa1a2cbe70bf209ac7ff859d0b36390c7f083eb1fea0d146004ff98eee00dc89e8c2897cf166c2ec85d7042a3adc607867317ce3b940348e611d8a3b6c2038e1a9f9f06fc0e480b89e4743bc88c84071f0539862ce859b0eee1dfc614805f0506021c04182c702b602dc7304be78eee1d645f34e6186d24c6c18980db05f530a61b5931702c6021a5f3cc1318020dd48a98b3694db29b4614866d17ce092c60782a5051e3f3c7c08fd697cf166c3bb8be717161d648ba82a5051e17547fc8fd7080a1a540348ffa985329b472b40698eee01a41fb4be797ce2e2a536c7770bae1d642ec8a6d0cda39841528b7d18c230a41258743234640bc20f92351e453986536866d0eee175c3ac8a75054e2f9c1258e611f0248d47924be78c962f9a53ac66d181d29b63bb85d70eb229d475b8a6d05c2465a536d19722a629b253aceb716fa17e492187770bae1d645be91a314e946ce08b842aa34716742cd87771f023acc1b5831101be0bea8cbccf506ee454c5af5175a2ea0a941518f1ca2eb3c441538ffe9f03166c2cc8f8094db0b8c1c881f114da0ddc526515b8072085a8a4c1e501710bc606482f0a27b0b146ba50dd914a1be2614d15318513d4e7a982a505463dd27a9cf53054e43127c0c2c504763b3600882829d671ddc1b38369058a394603382829c870b141404a758722454c61482e503e2293c53a8375150d358e16d8c3498532d0c6148c608907072424140419ac601023fbc39b0fed04f60ef813c8cff077c33f4df981424b6a6fac63507f101163c180449be714bc728476588821d926f7c445260937ae78d8f809bbb076c9a04dd98f0e4b4a6e9c1dd25b114461b9851089af115c26b47c181be1f023c9c1db0f251e460f087908b2f14c42cb4dc980524e8a6e2c02d042111c62df8470823307dc08c4aa7870e2a9a6e1c097243127660aa89d88f8f1f1c9104dc18f16232213bc29b04ed08ce09482328f5b1bbc3d64dbf877a3aca6dec031277536ee1ba93549b7307a498c4db783b6437244ac1fb112921be0fb886e9b6b15fc8ad417182e236fa4d8c9b7139610f44d84db3815238026d8c2d905aa24d26d7c00d001e49e26d4c5d9246136963368b8a89ab128c26a4da390fa093c12a8e5484ef015431882769b4314541fc4d9fa60609fa085c19b0215364e8bb810a9aff179c2f487809a6b156c69a4d7d8db20c326bdc2670ba609ba6bcc05f00b60b3a6a2c58b25fe10c269ac47b1a5705742914cfd864e4cc25e8c5a70b3e187a5e3ceeb07b23b32244c04d079d049e0098127091127162f783d0929b01240e9423384660c8244cc1e50136074a413c4a509563f0a405c82710163af41ec8ec2904f202c75c482594e230142228c0c9017202c77183d71d95202e1ed83d51da11f3e92f823d023e4a923e0c1cb0f5f1a9417e47ad89664cca3c9c53125811e4616e809108b61f3c90947798c8a1e1433d47218126111c32a84308d2b017c14246838eee1d5a307c1e325e201f403d860d823a05222cbc1530ad515ce0ed817e8ad7076c0c0450f8f164cba26ac02d0f590bc634982f088e71e2c0ef92f3267d11c61eb92aa87770b9405842798d421b2a134c02d232e0842001c0031aa2130c061c3bb01ce390a001cd450bf216fc1eb800308e209e4134847304a613546d18d79044e009c0b980c301964aa226acd4507ae16fc2fc84d488e709a423880031a8a0f5c2df85f908e6135615880c3005e032c1d8882b0f66353426a8d3888e7000c2874269800609a4239850f9a8a0f5c2df85f91a72350c11380270a1d11ce1348471000635141eb85bf0bbe17e415880c3005e032c1d8882b104a1ecc3c9860f1a721bcc91793791acd09a6134827988e609046a5870f04f248bc3d78d3f005e35141eb85bf01860ec441587b308e2032c0018c111a8609446be93791b9111ce0018d4507ae16fc2fc8473006215ac6bf822701860ec441587e127d637122b5c473006235141eb85bf0f5e34fc287c0c3113111ce0018d3908e6352a26ac17301e511ce6a18d4507ae177c2df85f9044e009c06183b1104a1e4c307860d104611c406586af02e20e6412f8d3508e6135425f841d1acd13563c485810ae62f1c5e8865509aa4f7c997447390a21a5423c850f0e42359c3ea84bf1299000e00184719ac63582001c0031add09b62eb8470800705c4001826d0bae00d4238c25f011109b600187af1a7e00bc6a283d70b7e030c1d888250f2620ac3f087b301961c3c036827906de17e43bf86850afa15fc079826d0f82181c6738ced0797) (q (ReplayFast.packedGroup 6 0xb845304a5f95160b8c16b82e114bd3f662838f178f5a0d0233ad017054e3c5a10ac34b00d2166c10a867527d20e249fe8ffc868b0d146ba93a51fb1505663482d719814fa69f482150cea3c5413185d11ea24794230858f22f24002a00d257000e5002644d41317820b4c644541385ae0b845ca501d82ce0db2808c03726f1346e3258d1aa00340048089009080640729f4c0690696085433a83891ffa166c926869500be0de472b91910b36176c9d993e8a823013c11d540f9c7a092c72a4be397c62f029edc04b27b54ff66ba924ca32300dc0434675842a0d2c33a80689f0f3e1c3368f889fc31b648c88dd28ceb119433a4f1d9fc20a3478e5333a02e3f6c15386951e2d36ce04f93328ceb19d47278db3155b2ab42208cce9b6745149a98aa9222636ca94ec2a7051e3c2a7edd017051e3f6a556c4351559493672b828f1c7d19d69b88711064a189c1978674a3f31ddc94e51b98db2011210ac21500d20d2c2cd859927fa0e248dc93411ffa199c01a9235016a097c92682caa37311948dc4d3b839234ec1654b9982ce05741c04a8b973229ac1698a8a97330b5416f8b98a3730e242e985d923f2097c8dc540d809a13941e951b98b3616648dc8666a3f3174c2ec8599042e001c8fc9402a8170d5417e540397820b7c55453fd88c201a41a585d90ba608549fe825f255611a4a015409953a0b5463a54038b320e2454e82d518ea46e634b880b19811a5e8dc8696a7fb174c2ec8599042e48d400392d527cb4ff49f28aa8a7fb0b7c5e093e588d247e61e8880a8d2f1dfc1e991f900224f9210ac06906964ff410a825f064a166c2cc940307120cbc33a86971ff9501e23092aa915b32fc5aa83cb197919d6171864f151a2a440628a930db21e24302843f0dfa22b444986470ce946e63bf84e5138a004405091b8a80b2a345208a911536031436c81df0f1a18148e3540380d20d2c19d93fc9f933eac4138fc8a803118404380c0a7ff02740f28461017d4ff617082e3042e001c91a85d30bb216641c48ffd14c60f44232880aa7f707cc23053f9a2f6074a1a5c34b181d4fde3c593df83be16321a5c34b27be4aa48e1914508d2393a3e7c7770efe1f3c417823ca7eb062c03f4a5d94ba0b6c1728a6ea43300cc90c53f3822a10aa9f7cb7d05b62fa29f3c643168d4f7e9ef806907120d2c9f793e6a7e31b645ff53ef9ffa4aac2e88e570b3611842c793e9a3ba4002955c59b0b324aaa9f3ce5708ca19c472753e5809a46e698191a7059520be00393788fd31fa441791b8a7c3181406247e78fce08a29efc34b1cae19b472a53dd85722dea9edc31704794eee38785daa773190c61c4a5d94ba0b745bd5371a77219c49b853b9a03e19cc80b53a5880a39329d1c58f0ead1f9e3f3880705cd4e5e25e8424a727013c1e8537980ba062c04353718cda40529b7cb8105ca29da9aac5070a1212c49e14a75970629d45c053418b36166490386669a770d64033930298530d641424a7587822e1a1a5c34b181d29b63c591c6869729d453685d30bae1dec1a5871323860e4c95481c103da30a4338877b24c64d0469d9304a68311a485b5261947e0b9455e434b94da29d42e985d900d2166c1c4834b1ffa3b0c8ee84051db11a5e9308666869730a419783390676097c19285d30bb203147348acb03f23b0c1cb85b90cde193c5388bff03ba3014049834a8c5b190c609434b8af6045436c83850dfa232445788a50f7a21240de881110fe04e439080c71afa18b434b85e50696203a99bc19b020d4cce02f82caa6334acc2c653178782136a614d23518514c261bd82fc98532df416d82e517d246fc5384a7594ea29b65368c28a60b0314565832b17fd4bce1c992f183ce021296dc77f032e4b668bb8102a5ab07c47fe52d3839a02e2536ca6d181d4aae8f28666a53b157c3ab4a6d94da4a72954c1f107254a762eb85d30ef61c4c0628efb0dea3ac294ac72525a1498e5f482dd14e129b6536833b245d49867a8924d8d2a017c1bc8086a45f03143028c02a433065c9d28102a3fb075c9845113833a0212817c0dd09292a161f3911294db31848179235237e29b41728607150940be2cc85d3042e001c199823d24862df2630c59b0b32199a034c069205e31841c651c7a52a163269dc22d0641318669d8c60a3470b945274ffd8b36166405c809d0ccd3ad625f85089a77175c2e78e5498c31ddc3ac8d3b1ffa0a9463087770eb234ec7fe8eb5054a0c94338866f067648841c8832f03aa468c6318c5d184620f641e858ca01f1b6437e5001a01e40142049000a01f101420d900e907b21d436c883c9d6b0a9475a8c61a346318275ac2a51d6a468e3a18e589ffb34ec7fe904da09a45d28cbd257000e013499b504d8722454c0f880849ffb303c3388ffd1eab48841c881f108d53ad690891a29a771ddc3ac859d0b36174c8e38d3b054e0a941478f55232e413269dc7770eb23ad469d91fca41b49dc2c651fd8ba63be28e3c5d3238e0a9c15292351ea9471e2e9839103e23ad477c87432346318275ac5d31d69468e5c782e5150d465e02f86950eee0e448a9832f037e07c403f92d506d13fee3c48ffaa27b1b649dc502f80d230a472b4ffb8db23fe633a86fd115222427a9c56108d13d4604e82ca9e9f21dc44986749e2b1c443134c298ba63bda034c0690719) (ReplayFast.packedGroup 6 0x4a1e3c6858499e7075c67981389ff31e247fc5197875215340768fa8a3074a1c35c50f78aaa1492764c813061d2aa60db8430950b181482b47d980f20f2a106c6051d91081e1e090f680d301a410682890542081c5548a85232e07c48c1839126520adc12085b90b32174413187d8a68334ec0e95329840e4f9413352db9b664d14043519780d2083414f82890542166c7418d751c3545de8bb812ea3074f9413547d98d2e1f62823c03325b53d3e4168cbc8fb339ac7628ed300621f62765c6d906561bf2764c78d1e9e163275cc54b0e9939ee3c684550855316e73d8c2118b604543c6842a9cf73034732d32b17fd08361068c0e8f37173c2e88ec684e7083c3ed880705d908363cd827308662aa41068c609cc33bdc76c840d1c312cfe73282b91cf5083604e820d167d1f4e99485088f374aa4554460d8b42167c306427395522a1403480c1268209cc76592a884e709cc21f8455187d09ce6198443185508362cd8069150a2aa476591dd016e02d410682630ba2173c12081f70b721dfc15b8f511b661a5413991971d92398c75d8ec71d720e6c31781fd0bca1f8c3cd87d30fae1a4c1078e9d004a0d4c7304ec98062083c3eb87e31d9207f42028e649d93101476442738b3608341318f510d2a09cc6d982b71d9602dc05a85d1048216e43bf90471d8a00c410787d70fc607f48cb8ed29d97083413182410b36166433393410ba216e415b8db327fe50047658ebd1cce00c49e981fc841b166c2cc820d056e199a556ced9080a3b0c01b83b7081212f47784895897a45c42588fc3019644a2106c20704d609042cd85b90b324e4c8ee820d1aea2fbc44a8e831da63bdc76d83d71d8a17548b88efb087238e2106c59b23ba08842dc82c5041a22563368e811db222543fa87d7041e00c40168ec322e238da106c59b23ba16e48238edb112a1fd41064aa980d22aa4103918115591f660fe87d90421419e096832085d30ba41074aad80d22a145548aad181d0ba63ed880705d12ab68c18aac9a07485c3664aad88ca2ab48338d02a20b130499b50678ce217448ea4d03955a174412085b91b7a083c3eb87e31a0609042cd85990cce11a415b9221238607d413186971da607f47354d039c363b94054844b14ed2ab612082070b3616e42cc826b155a19b468187d70fea386433382b7058a09dc7404aad955a19cc77b50578f1223227c7c031042108a61e283c304513726833905507ae415a681cdc91c312ab62328ee495532a14034859b1f1e44141508aa908ca2ab47724aa985120a842328d03155202148aa843b0d2a417a882cf8f181d411e74182c51cd53e3e7c782a1010a485c3164721982e306c1e087209f1f09042ce859b0b72441414482e3010a05ac8a99155242e079c0ce81970d2a0e4c7c79063065e0be482380c91542152c134510588ca02148a981e7033a062c2cd87770b2647742928c0b181a44146025383a7061f6a9f2c2c51d054eee0f0858d22bf457c05541fd8bca07f296ac84908612a168d18a8525a94aae3da8763222f20441874f818b1e3dac461911721a6106c8884bcd81be502a59fc0b927f60302542c069167e0a841448a8504863e02542d1a303e20e440348b3f05120a8414e859b0b321ddca0394230cce477495593bb0d2a0d641bd93e516662a145e653e58b3647745d18b2d176220b49f38ba8a7774f947a8418583e20e4403d818b03092f7e38893ba950b163c2928a8517bd08260a9820926192a1629d8a84a7cf163c2924f819d063e0473553e59f023a0a59fd1a300d2166c2cc8b7d04a2090ca038667181e508c0f883912552166c2cc8b3f06f61a548ee94251ea2001c004800b27ca08f40b483330aaa189c7788ed908123bda59fd42303e20e441b792a90b3616641c091dd27ce2cfaa12c08726f2017c9f28f50a7cf304c3168c051cd620b49f2816718152cfe59e93e71cd63b6c9f283e702ce2cfaa11c1f10722166c2cc807b031606143335407a80e468a0d4cb990a4906160f892a9013a4f949a24183830606a40c25421805a083a559cab3150505fe0d8817ea83f0a74150829f1ead4f963bb877f0ef64f6c16451a395062acc54182e1216f0b945384a8395062eb2824c8131af937fe2a48db723d60612559cc0f05be2a72541cb7d05c62982531cb8105c6298a526ca4d05c2468a526ca4d05c62ca252eca5f14ba2e2c54182d917f129ae02789c4948f2a2c171941e8697134c28342158a12141c25784e880d308541a580690b3616643bd942107264aa40e081ed148e35ec53585d31e3a0b14721828306a6004418f823e94d735ec3bd82710bae1c4c53590491566507c116940895670b8c16b8a8b045a2a22545c0c514820cac5464a6b8b3616643bd82c51bfe390a523ca470ba64602523d1812552470c2cc85d90bae119c3bd92a9072607b43898a47238642dc10b800727c9291e5458a4705be2eb2523ca6b15660cb45234dff86a637fc1415049a8463d2c1469048a8470a9c1478f26a8430854978c39325524bc2a0fc0c5194a0cac57a50bf818a2a6c54c83cb14a542de85f90b90cda42daa0ec04b04794a761248e3c9e3b4a7478e541b8c9637ca589cb1307822c32a0cd3b30bb6505e25e83b6a7eb01749fa53fd80c2020a9f4d1db06454e960ac816307013ff616b82e1282618145cd4a8b85c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4d8c2cc866103e6117c95c816d0c9e2e345fd8c41070e025c61b8c3d0ba2174c21a8b45188e31561d49003048640aa5a2c57b09d6154c2b08c4f18aa2d1408b83e702a61f360eb87cc861301a4184816d018a2cfe30b868a861305b41f883092692031256bcd75106b0a0c03180b886132b2c2cd83f100d24aa4184821700120fdc3308283000e27142cc823b03e248d405c81cd0bb205b4219877b106a0c941998c0d1cb225be08a8bfe906b2fec10a8b3f11863daa184c64f0b7201a4330816d08660fc495483090b3225bc55e8adb15ae1514199878704722b3403486611592088c2198bdf0b0a0e9c43a883507c6464e1288e3ca29f09447ecc2431cd125be1f881f1242216643bf896f07a25034003804903a63be69bc80b892df01a41f892a9064a1a0439d85e30db625ba72cc787085525be034868116fa17544b78ef904a239624b7c0690cc2166411c868108662df4921873f181a1fde9f98bfe8db70ccc9aa45e38bb62f7c7ec86cc86130c945678c3317de25bc6158c37170215d43c381df0a8a0e1c04b83330b16351460a887510e20454111881323de21043ce830f06120b0421783470bc61b6c3fb50bf8e3240de112880ea067032c1344273896213a20b6c06902da18641f8827308be30f27e8c435180930f6345806884e709cc59ecf17181909ce0b683f125520cbc6068e65159505b661e80690d16174c2e885cf0bf21e0c1f880a50cc219a42cd85b90b32484495481f102da0dbc1928593257214a459e82730dfe229c44e874d08320ffc20890d723ba3d9259ec593064a1e0c3a585530ac213ac1f98c0315962cf476a4c3d87e201a422f816c967b10d459e8c3d03ae464a625cfd120651d2e35a8c0682db0fc4034864f24224aa41b7816d0d1617e456583250f0630342a281df258221d44388873106a22a4420889d0dfa2df43b4874b180611249908c4b036e10142178c04a033076c41e4273a1be406481b8031048609ca78bcc05087a300a730cb83087a2e020b6c3f1255201a490886610b36193c2198681159605b491a821700120fdc5be8c030c1639820b6c16d0bb630341d387830a8a161443a883516fa300c625c60b07c505b6192836f0f061bcc39d86af0d9a05b45c48bf7187e30cc04b88610c16312c37f8f17115e0efc96a416d8f0615140ef92fb0ed205b2819d015048640ca7e8c25104963f4275cc7830d6a3ae278ed14f1e3937fe2c78ef49bb31b1c8fc4cdb83be011435a87691bb10fc69dd83f1152610d45484473a7261d321f8d45700d251b4062946f28ce0e1c9dd94570eee193c1f8931d24420dbc5498a8d0af61b642399155242e2a3c550871d0f06192c43f8773116a211c9b391e11b8614a41f281a9153111ce9dd945700d20fc4520931d151a0454a338a93012e15ec910946f070e1864330859b0c9e021452981d700f211cc550837b0d160a04547914f02a23c743e685d90b1e0f947b5447380f2192c2a8868b0b1e3df21f8d46f27760fc48a99155242e0dbc5478aa11482336c54d43f1a8de519c9dd945700d202145208a53153651b43bb83f103be516c03c8547154221cc8f48831151e0deca0f87590bae45d21f8c64b0f062a4c54d8a5303be15146db807906ee0fc443890bf1bfe2a3c420816701da478454a83e50a4e11b423d8473152d51c68c786f8a8df4eec538546d8c3251a2a35c6d926d9519e9dd80690cc22a229ddd3bb05aa01a43309467087631aaa34c33b23865192a33d3bb05aa01a43308adf28ce07749dd82d528ae01a43308c6b18e6024c98e91c300ee02ac63283252602374aa33c06928ae18642c1946588c61a2aa2dc78b0b192cee03a8b3aa7774eec21d8c04a7774eec56550dda6da43729ddd45b0122515c32781dd27763014606857b263a470c5ff83250676031436c8dd30f6a1eec3d380ab00ea2cdc8aa92171802304c3c1936ca8c71ed46e953bba8b60244a2b80692776079c1c99347065e518673280c4a777186459b9461018a1e2c03a93baa8c350c419d85d704e1517e00c8013014551769598586a8b701a43308be8a8af515c034866128a551660968322a8af01a43309450a8ab149c2578570a5f34be42b95453a8a60b7c1698a88a8a7298416a8b90a0c3418415c9036a8a329c45be82d917d1513e52782d91669498654382d917f928f693082e105c628f2a26cae91ff62b92a25c11b09b1512621f8ffaa88f11547fd50b79b664c0a599d0b71505296652c8b32a88b2d7c0768cd8a8872cdc0768c06a8830324407543fa4c647ae16b82e315112d0e199871294b32d0c16f8a589c4347ac9604e1f9c3e0a24710543d96a203b464e4fd5981a205c5ff4f27a7de0b8416b8b908d2f29ac34b4f0f9faa3c3c1448f269fab0a7c1468fd4a8774cac652543999c213ac66c5437975a50d61698c74a817502c0e94ffb8c0a3fea9b7d36f05c2298aa19cc0909d6301aa18c77b06761c4a106c455041907f63f481fca85f0b8c548542d997603b46558c9902a250ae08a8cf29097212c218486187824f4ca148861035a211c2185429822e4f4ca13d1af027550961d484eb1709508e07384d0a80f0ea42a68f5ea7a7045c9e95401836246aa9ffcee304a2393a9fdc1151af920c60ed837110614f9e3c58816a7a70f0436b84daa7272274453481783be205a994c78d0b19) (ReplayFast.packedGroup 6 0x32c25f6c52917da30fc6138c5317ef276495b8dc297db14a45d9c1df0b0e21c44208bb29697141c2578b4a976730146e18c0a96970cbc0968c3d27852d161d580c708660fc45978cc508f64844678893b8a0e0dbc3bb81df127634d4675852d0b0e21c44208dc319a524ee0ef8b630a8e01e42c3887110e621048f485970302334c675814b1276478223dc7770c9e1dec6318c5d18861e2c0ef858d10ea21c442f884127a6370c45f91e118a2315c1df83e508f6149c59ac1c709d12cbe1f880690d0210cc1d5838725520c94908836f03e219842cd8777168a485c1bd82810a124d2419986c10eae14a45a582d3166a48d405c808b175615d40ef858710e221cc8f48b2f022a1e745cf815116592cbe5d98b2f00f220c25a5d443181a077ca2e858703620454439816d16712d161f883ab018e14249a48c13135f0b4c5d847d998720b4c5e2477383e24aa43bd837b068204b461e93e909d10eae0348661108a166c034866107e248441d585d30d021f641bd877317d1264e15089ae8fb301a433080c718f10eae034868b00d219841f880c724220eac219845f17d24aa4192836f0eee1f649a483330d8a13b46348993242e1d5c294855918e6077c2c3887510e61ee48f48b4500f2165c6384b4596562d2c08a8cfc9327323c64a8c7d1922045497391af26611f66034866107e2031c90883ab08be2fa41b7877718f2485c36387570ab203146398b490fb231c21d5c0690d160fc4034845f0a124d240348661018e0fc4908843308be0eac4c992a90b361ddc284870f18da0ea463c921706f61d5c0838281166a176491a8b4517bf03b45a44b459f5a0a9c7804b359e3a2f7c01b94189327321c6418c8d03be14fc90b837b0b0e2d3463f887300f247a441843ab86de2fdc5fe8bf303be485c1bd853f0b0e2cd4a218bed10e605440b6d1e90ae5031e034816d018e0eac16989930c322afa159c11b05652bbe5748aeb15de2b9421a8b01812e1c6e08d85e28757031c1d5806888e71c6c2394207a0060a2414f820720a11c6e150871a840f35d47ae40c780d20fc4063845f167e081a4d9c2d317422e8c4238b9d174e1fe604b81150bc50ace21a85e2840f01a41f880c725524d8c908845f02da19842cd85990c9e264c2fc86190ba6031429482b30c960b4c192836f08e6210c5d08ba3108e13ac1e68207174d0ace19293b30a5226cc150828f0ff20aca4d9c32506de1fe423949afa0be0a2480b47f9908a1fe2159c2b31e3d11ce3c184730dfd264e1f88069018e263e22f868a909710d46634847974210d45d1484598d210d463548438d6a2e923fcc6b518d231ac636886109d631ba36dc0ed19e517ee3308b90842310dc2248b00818f01a40638b4504210eae3308ade842301a436d80c700d22cfc03480c702da08441d582d3168a2eaa1d5c66118e508461f88069018e05b42fd8b450a8a192c16981df0f0e48441b785b90c9e2e8c04b84371a8a477c2c583990e2e1c64439883b17420f0c108868b0ba6405a108c1f7053e1f5421387d7075608423b4ccd126cd17ee1f892a9064a01a4908836f018e05b405286610cd216e463584370ed209042fd8c688ed315143c381df0cc248441b78c6b086e162c43a88a923be1da432592a9064a07c42cc92b90d1617e42e986fd206a405c1218b9a8ee70a0499982890542417a38dcf1f051e0ace6ba8fe2818f0acc57982b307e24aa419280c7065e4d24034843302da198432785750f0e192c2a280c515d22b7c5758ae5012e1b642c2887510e221cc454884126da20ec807843115ce0f5c8aa842700f22ad2159c3f125520c94034921106de031c1979349048210cc0b6873b0cc216e43bb864f1096192c06289cd18e633346518783070e15ec08a86d90a0e14244c788451086211c40987f90ee64ce46be871b0e3a1c6415c82250e2e363c67282b31a6a01e45ae498fa3c2370c1f28ce5127f2e6423d8526909716e4034866107e205b42199211018e4d24954832f10960c941b782410e76029433487770f0e077c2c685070a1221c442085fb0c9637cc062932b193632848f08b99127711ec1f285268bf7077c3c3858d10ea22a4175880523be1da438b8719018a263c4c986fd0bf61f52425d2a9064a31a465f836f0c9e077c32591df0ed21c5c38c854503be1e1c2c6887510e6204c44e9367018a32e464c89b3135e025c08a8817061a351498c85e52881031e06380690db705b43308309957e0b4c56f40c787e205b41848069086619849548333064a031c1698c731cb2045463240c780d22e843308b91018e2eaa2f1c3c10dbe212a063c38725520c94908836f066610cc2dc864f0aea1e1c0ef858d10ea21c4439881310822274325854523be4d9c3b487170e3224fc49d8ba3173a025c21881150f3a0f0c98c830d018e203a184c0c500d219840b683f124224aa418481f10d021cec2ce85990a0e0d04623812d0c1630f436d85e3246a38641538ef6988f4aa41a0836f03e21cec2ce85990ef6141c284812d187a1b6c9e182150bc612d423d92351f9e06845d48b2d0fb22eaa61ec77f0ef650441e8832300260124a054bc397860b4c645430997420b4c634416d87e201a4184816d08be2d1630c868a82db0c240b68b4500d20fc422f8b3f15b52d1603483f10612117c5a2861718792d161f880690612)) (q (ReplayFast.packedGroup 6 0x1e3422a818515b24bb41208663056e193c3bd8aff064a2b845688adb159a181436c900f238e22bc45281ad03560784424881108620c3c1e283c30fcd2bfe976839300de07044c184e9074a142423e85b695c3115456c8ae095e30bdc3564ae1864a316a56cc32f19de2616116918c93070f44003822f22ce099a4bcc817037306e480748f991f223ec2db497592ea25dc2db493f930626142db486192f225ec2db47f9831a021a3e6c6df02361ddc3bd885f10261f3237dc1df01da4acc93a41858df624fc3328c030df64aa40f8893b07221a5c57081850ff213dc3308ad9157a1824568843f064a01a41a08adb158e1e2456986d70dfa22bc40f8f968ff31fe40c28ae109ee301403486fb0c9e300c9548325030a2bc421f886101892bc649d866503e20e4434b92a906822b1c6044ae38dae216c9db41858cc2303c37d8c0300d22df456586090cca198431181f1072219948df8af1030a510a570c7f918061bec9548ae106662b2c5718c0c95e302740f891bf208e38da571d2a9064a25bc73d4ae18cca1bec0f883910d2e24ec9548069068214242838ac7a7860e9423e9248936711f428446fb8cc21bea4d7c44101261c6a4c9c6050c162e2a49fd2a9066207c41c8809d0cca1dfc8df87cf8f9e34ec9d5493b840608047a84843a8862b2a3fcc661181d1f3626c915908da0bbc35646ff830a46fa37dcb33181d162637f87630df50d1646a88d30b6d0b664c98fda840f1e1c3e640c78146074a034c0c700d2198416c85890ff207b41c8837b25da166ca29834505a631cc63484f908be31b4422868b075217442e98206868b4bb4a29859b05022eac5c88b9f26c6117c13a88470aaa1a2c82f83f30ba2174c15083448ff3031c04a80c50aea031c0f683910b120dec90b82d906de0e4c19892ed0c9e1e2c3fc838705a62e8c5ce8b2d173e025c0ed815104ea2e8421e858d10e247bc40c879d05820c141a647f98f16031c0f68589242e0e4c198832500d219843fc8c6b18ca2d2436c81db18d2182c21e91c68ff34bb45c84589818e0254062858905b2031c0f6839306620c94034866110860b4c6358c6518f231cc63486d90f06182c279900f0ff231ba421c58905b201a43308599018e4bb40f68393066208e404a859b28a62eac5c88bb126c6117c27c922d017a210c42390608ff322bc1e0811b22c516260638095018a15d416c80c703da0e4c198832500d21984327878b0b120b4c6348c6b18ca31e4305843d0db2403c8e388a503b64db45a4915518cd17ee9b688b48b131e2c2ba80c703da0e4c198832500d24bb432785fb17422e8c5d88b9d012e10f436c8589165a45545cf936d10e21f362a285848b1310f43c5864f0a92076c0228d45174a0f042778ba685b301a4330858905b2031c0f6859925da0e4c19882390b360f8ca288c03181a2fa46028bff26c6117c11185551fa20fcc60583e720610f8e9768b7c85b3031c04a80c5018e162416c84f918190b660348661018e4bb404a81ed07260cc42c483250d9a0f8c6018c0d18262df43a582d900d219842cc80c725da07b41c983310472166c3e682231cd91f365398c1708be10d405e906087c72dec5f88bf317d62ff45f7860b07521e0c21a900f115e207c1f14589818e4bb40f6839306620c9404a8589242e03142c18b3d0f16300c5be8bff166e182c80c4589818e02540628583167a031c0f6839306620c94976878b1806304c5be8bff0c1615142c4900e885f513c59443f194f60b645c243aba4c22e3a063c0c707e21ddc36387570ab214a43ac8dd900d20eac330864f06f61f345818b0b15c22c5457f809707ce10d44ec92b7085d1f36063877707e21b1c3ac87570aca1564294836f0ff20eac108877395e22ad40ed87cc87e3031c03483f10cc216742cc87771276117c0f9868b0b9e185c30c87590ee6141249dc06907e21fe41d5866115be0b4c55f93490a11031e03483f10ff20eac06386610eee2b8c58882d3158e484430c93490d162c9c219845f16421e2c284850712761614438884123c2370c1f2893f163524ee992852d1a6a2c6a3fcc3ab15951f6621e81db0a864be23e6c58710e601e48f4859688f7018c14143ab87e201a423d845f167e01a41f8847b08be4d8c0f892110cc216742cc83ab0abe1a2c28286190ee74ae43b943ab80d219841f880c7075611ec9b1845f03e2166c2cc868b0ba218642e992b90fb21f342758553079a0fcc3fc82d3179e2f6c8788be08ff3310c21a8ed48f9b26bc6218b8f189210d462a45e3998a10d4669447b80d2178c59f85e300d20fc490881f10cc216742cc847b0d16186495c87730a0d11ee063847b0f9a346421a8d288f9b112421b8d0488f7031c67880c707560fc4662850908f624ec90845e387560fc49549211018e1ddc3278433165e2d149a483330d8a13b42f1921706f61d5c2ac87cd0eee193c2f187570a5226cc5d945e38fb2178c1698bdb179e1fe45db45e398864cb46118c51012e178a5a2cb53075616642ce80690cc20fc49088433165e2d1490b837b0eee1b1c3ab8559255207c43278b4b0f9b0e1c6668ca3196633945ae857b012e04540a883e70f992d4e1d583f1242210cc5978b45242e0dec3bb86c70eae15640ef85290b0e21cc8f4887110ce2fb41b780c5187a2d4c5ab89d916b530f603c88310796) (q (ReplayFast.packedGroup 6 0x12b63c18be9180a30045ff83870af61c7436c92d70e9111b6367842f8b4a1d2a0bfc6f90b7a05320bdc1b9061a01a40bd817f181e197432f91f90d7e29ca0bfc17b061a303c0dc91c3064a05fc24b832508be1a2c2fc8c051826300ca198783159905fe6028a71180613ac3b28c08829b1b6408a83870f06075c408879d10fe4ce46be814d217d05ee59b81b9238610bc1979221288625e41b7832503ae05ec9b1845f0a52030403681830f8a1ee44b7813882f706e48e1842f065e48840bf944306f60dbc1928c0517fe3004538857b022a05ea217c1b9030a25e432f806928a20fc622f86250d1505fe0dc81f512f2197c32e9221061a0614034810728861b342ff838102fe0d0c052845f017a3e441f8824105da20143fa923b1f6e477406043f1a572086456993dd1f1905fe0dc9221070217fc3669443020e25e48e18325030a01a40bf832f085e293c5a38b3903ba0fc2217cd991b3619743bb877b03ae10bc3df8a8717fa31246118091022a04e43da87b710221e7442b8d7d0296054c177836d18ae1ab4141806b0a4a11b429484ac8f7f075c3c183ab17fd10be32f865d131a25a41f8c7830757045436c947082ff06e491083810bfe1b34a21897906de470c19281850eee1dec1a0842f07e20eac0eb87830a9e4e6c646895d05ea1ab423684ad10b21f2c3df817e92bb197c32e818500d20d144ae9278991b0e941d093c312fd0efe3bb877f0ef649e48e78203040a0efa645c2f524f10c7618f831d025208ea1b3c2f506ce39441b44c7d82c60a0a0dccacb0372031262dc1cd017d06e60dc8c0c95a73e2c1218f8c936704b423e832328224f0a0dccb3d037239924b4c96b12d249e20dccf1703710efe5698322837306e4954878b03be0c940c280690c9e516c438884112f2197432f8c0517d229cc8d988bf077e30224c6c98b131a16da1dfc3bf13664f0a4bcc30d181d20960ef945b24ee25e23ecc46d0fb106e60628c0d159629c462d838d072607040df81d5061a01a40dc930518fa303a0dccc55061a0e341c981d5181e07040df806918fa20940dc927728b531fe1bd8c1298fb197c32e836f0ef60c7c17783c518fa1e2c3bb864f180a20946008def28b60f9443885271032472c60549798f1625e20dcc78b104a2ffc0dc8fd498fb0bd45394c5b830a2b2ca2883250f160cbc5ff8a71022a135c6014c55830a5142623c1bf072125766d8895c87e30fc45f9430d830a0c347938c3da5da2b2a5e7c0ed0752465c2c78fa4965f052c8cc430d861a2cbc0c293491e4d1fae3bf80b900fa062c03d87ea95a7071c1b64ad18d7e1d5a186c185061a1694334874b8b56199a392c1df008917ee0769470861b03141868b2f03e20e449548325179e01a43278725242e455436585fb0ac22b4c9a945fb8f120dbc3278bff182630043168c070db21d2c2a593671bfa17ea392c789061a2cbc95483250e4a125c601922f28662b34602472580d22cbc1868ad103e20e441bd878925520c945e7864f0d9e510c341855517fe2cdc6008c0b070a045436c81d70aee1c949cf4ad1965e4aa41928bcf0c9e2b4461dc44b18051f0e2258ffa8bff1d2c609430d979e0c340628c0d0f12455490b864f0aea077c227858d10e22ffc609946b18010c360628bcf061a3032081c03302050c363c48b2f03e20e441b792a9064a06143278b37061a0dec5ff8c01022a151c3e1430d966e0dbc1c083431826077c2ba87890a922ffc5f4896112ca4b045db8385022a1b6443a887101d2204c454887f061e0c3437e87170e3208942ff880e97db0804102831c97b718dc6ba4589a4ee16225e7c185165e2cfc7934bb783ae4b0443a88730f7247a40bfc17f02712ece2f3862096a74d5c0e94b4b87a24f0a5a2c5e70c3d2cfe19792a896670bd418f4b2f830a50fa58dc58d0f9a21d23b2c1dd28511d8e04983c10eca10c426d88410ec64baa58ac7830d6a1be20c2c661030a303a588c32523852b8e2a180ed0b0e28fe9588136878704b451f93c28453003c00e8086830b06141e1822915c307d49a34adb890234aa56ac55f23f210b42c984c30746003c00e80871f0129f61d490eb21b6163c872842108123d848ee90d2845308a406247e38aa6475a114c3c314fa24ec0c28ad923860c94114864f1806259c2258ad1085b4d848fc4229830a4bb45658a7d014a0adc0c2824105ce20143f183c323860c9456c92ed0cc21994034861f0c9e08a41da842d242e1f1c569c43315a32ffc601862d1ff510b60839443180618141d48faa84531e2415b864f185a306461d8605150a10fc80782291ff622bc40f884907ba10142164acd95c64f4a53ecc03078606149768ad9018a18143c48acb23860c945388fe117fd1f3645487cd0d5e4cba539c96712c616da51fc6ab0645260e24086ac8fcf48c413547d98d5e1ab2390d23101810f1610283a50d5616da1e1cc0d1806061456c92ed0cc61994034864f08aa0f0c9a49347067607044c183c515a22b3447c8a3f01261c8438d8ad28e431e34327877b09d2121456a83e71bdd0f169a381d526921e3422a858d10ea21c442f8841078a1c8453c8a7325ce29f2390c72118124b9c60243c5a68e07543c684550b1a21d43dc833b071a0dbc0f384ed288604dc0d88115182e2ce43ec8c188787061497685070cc219940348c030c3e) (ReplayFast.packedGroup 6 0x1b3417083250c9e2afc56c8b4515d2218457c43c78352198457a81a9008a0b8c520420d87ce43d20d4c0c503aa1984034864f041a20940f3921722aa0e4c192884713a6275c6678cf5196a49242bd878307061c740d4869715b2329436c936d110222943e68b15287106a690b91530cc233d48aa8cb50e3a0e0c3c18ccf0af61ddc32786ff153a32940ee80930db204544418849037a055467385571b7206a421983c6904b08343308665008a215c412893b1982275c6678b5f12ba13ac1e68ce1085a0f0467a85510c9647942c790fc92bb19845af8ccf198201a40838cd9076a05ea412c85723860c949108661041a011437f882509d62a746608ccf0eca3382412c32506de25741bd882492bb0c943f34857841a0754423c66119d9209665a8a9d194a2d7ca22815100e650aa3f3cca516be33d466c87c58f06215a37fcad915651b6e150829f1e0d0f0e7c582a11f9508363308663008a01a45a287c50786455434b91bf041a48c434a924d0542209234bc6650dfd0f0e3e281f107220dbc9548325127601a43308b4503aa01141e183410d2e0dec36d8605108e2b543f348478c0a01a43308b45008a193c083844b108e50f43238ffa8db732fc64c8b55195626d408a8151085a01e436d8cba8fcf18140f8839106f64aa4192893b0f1225743f38a8492bb27b49b087770ef633e44f68acd249233ec48bc12708fa2bc2431c6471ff1211e02280691f8e0a841538f8724623c1234bc3c30f8a07c41c8836f25520c9449d80690cc22d14022864f07021a5c42388630896191c30287891ff613ac64d8acd193d218e30287890d9a21846548b6319ba045480781d701da463a430c6050c8a44d435a8c9d2892331a423c789193233145aa89b51972492442b8cbb105a211c65e485783ae03b435a83aa908f154c24093588d2f0f0c3e292a9064a0754022864f197e328c666886319e10f0e3e292a9064a07c41c8893b00d219845a2804505c207543318665167e1a5c1e1885710c20ed45d08847174a181453e48618f1210b4563894912a2245c4a543c380d208643328697127619845a28789008a0b843bd8ba112822e8c5d8860524922b343228ba7203e0f0c412c28927c91f1602282e30c9e20940f3921707260c943e28ad912b920960ea8861104a470c192922106de0114171864f12d20dec46f8a8d15222a4c46d8a53151e045421f8ffb02a20a9c2168cf301da2a524b4c1d510c220948e18325008a0b8c327895d951a2a4454988631541245e3028acc90c710fc3228ffa90c301143308ad9030921660768ba490af01141708baa904b01141718a9a83ab20940ea47e7844208363f391be83ab0834330804503aa2c8c1718a4883ab19841068af50f1619842c19145041a01a45a286630cca0114327877b05c628f45228ad90c0a290c36c850715fe0c94a2391c70c8a076c0ea420d818a0834412d1e50b0620563308460902300d48bf420d8cc208343e28ad90b064514a1d47c58cc20614022420d8cc2160c234914503be01a45a2804505c6083456c858315165012106c04505c201a43278a63041a0a8410c93708f7f477429347b7858a46323b1cfe51fed1d2e162836c868b1bec0d883448e37156c56d434581da4a12186c32b1049075652592171475061654182e1156501be5268a58808b011404a804512f20c340c2806900dd05ee21a8bce823727141e284e880df187432f865d0c9e4d249a38ae12862075403786bd09da23e41a2893f12ea1c6c3a5817b022e1d8a037c33b071a0dbc037934703ce07040df943115c24d2428087b710c2046c49f47b78ef61aec34f838109d248fc76683d0823723e41a2871b0b6e046c48b430d808a025462a92a9061a31544bc8045181a117c388868a8e9725d421e871b92e625c42db430d959631549548069008a08640c289790cbe0c3411c83250e222df42c1871b167a312a38dc43317d22ffc08a822308564aac998430d866601120bdc97f12fa49e20b6c43d07821c6c2c6411b8a8603b40ee84570b0e2b8c43981b102d90116186817b008a13bc6278c41030a2fec0f6839325da0c941988b8d1842088c36f811b269620544319317186d1c6e97f88be8bff00541e84541812e10f438d430d808a05ec27c818502f64bb40f6839306620c3432f823900d20864022864f09de18941e685ff0e961edc2a08b8916f62e0c7308b008f6f2e1c5fa860b044639a23a5cc1716fe306c1e0860b1da117fe60a8bef1702088c8c98e688a83182c7ec8e54861b0c3462c878b030a0c345fc817b25da2e2c0f683930662307c1118325008a13bc61a8c4d13264d2c8c3900e895b1ddc9d14045808a05ec4bc865f00d24bb4312898f030a05ec9769450861708040ff826683730784222858c808b03140bd81ed0726011490b85ff22aa301c1c8836f06620c940c2864f0372304c2a084ac837330fc60e8c5d184e15ec36c878321b901160bd8c0725da07b41c981850722193c59b8331064a30345f48c0516fa2ffc2ba878b24ea076c1c3809704461b6443a8871008a204c8f7887f18fe0c2c1608349180105ee56580c5037205ec3a584970ac20c348e18325181e4d8c5388c0528661d94601474b837205ec4bc92210e964d8c22f91a48e9705ec90b8c13037205ec90b85ff24420dbc8aa81850c9e315498e8c070a96)))) (q (q (ReplayFast.packedGroup 6 0x272c66689cd1392273c65181d70af6025c93c86d9022a1a340fe83ab0df222bc45288a7154e053444e816f0c921d320fec9cb139e49e43468115199a025c2bd81d71392273432786b3029a4f8a0dec04505a62cfc5d5417f808a0b5454d40e9819a0f1c67640cd81d21e2c0dc83c7035205fc32e865f037a4aa4908832506de03341c081fd04ba32a46628cd305d7045421e842a84bb197c32e878b03be15d41c3804500d21ddc3278cdb05d6097417a89a7135626c436c871d25a2163212ec78b0aea26a44dc89ad04ba26d217ac78b0aea16dc38d8545258221c4439889d05ea32c4a358ca085eb1e2c325930c85d71e2c2ba8c9d195e331c65d825d8db210f49b692ea83fb06a41e381b901d205fc32e865f037a033402282d3167e2ec459f921106de077c5cf8ba30e3a10dc8ef40cd83520f1c0bf865d0cbe06f4908836f25520c9402282d300d21ddc327915503fa2d8c1a1878b03be15d41c38cdb16b22d5c5a8891f1242247449180970db204542db868d04ba4b0443a8871102622a443f879d26724fec80786f90e32033411285bd101d0976294852f16b6059c240852283fb455459f8b2c837b011416a80690eee193c0fe825d064a514c1978aa10f16077c2ba82d5070e294c5478a8d1526236c46f871d0db204548dc80970b6e220c54a81bd0e36055454c425d87260e340f3838083fb0b548aa8a5282ff011416983870dfe2d7c8aa8bad167e33d43c581df0aea193c65a8ca50e3a1b6443f88710a8a4b02074c16b0f1601140dc82d3070e0f1c0d480690eee05fc0f892a907220c941c0817d01d219740fe825d05d633746698ca9012e04541798ceb02ce120429391dd22f20fdc6ce8f1c85e714c40a9919885d71e2c0b58381008a0dbc0ef8549258221d44388873102621048f4889d05d60bcc0a58ddd00da3f3a179c77715ae0db417782f327f6326a179c2ef23824fec650852707ca10dc8f042eb8a921e2c1e582a7261909763bb825d0cba0bac93c425d870e080c10289a713c209744db42eb870e007401089e3135226e414182fb04bb152408a8097165e0db20fec65f064a1e2c0ef87770ef60cbc4a08bb1127a2e942a4927925820bd443a89b310be22a45d3850f0fb24cfa074c16b03e20e441c0834306de4aa4192878b03be15d41c3864f13aa274467a8bad0a922cfc9608bb7194a21d443880e90db2045440988a910fe1be499c8d7d0e2e1c64359903682ff05ac02282d5078e06a4034877b281205fc1928a8b071a2fb4a2988df070207f493c417f8f16077c2ba804505aa01a43278aa128a6236c46f8a9311b223742a49279012e4b04346887510e222a440c9343151e07f454686d902fe403a0fec77b065e0bd41c981c1063d06e60d48c730372485c0d481fd169108ce1958c6483fb06a41e381b903fa31ac6328437265507f63c581df008a07f4908836f06f631ac6338151086e09720fecc750cbe19743c580690ef610b4197823307260e340e0837b063e0f145448c6b18ce1114049838302a22d2c33f8c6e837306a463981a9078e06e40fe8c75008a01a42848c7903be197c32e81f107220dbc3bb8991132a31ac5a485b70e3631c421b941a83fb06e40f8839125520f1c0d48c7503fa05ac1b78325014a0f1c0d4806907020d0412082eb100a2024639834303ae1e2c63c8991132a31942a49279022a4b045db868d10ea03a4179904883fb07c41c892a9064a2cfc6398c7903ae01140be8c6d0f16197c0b580690ef615244c88995258207f493c88750f7226cc9708c6e83730f1c0d481b9064a0cac1c6839303ce07040228069281231943bd8bed063e07f64ca8c8b070106e61e381a90d2e07f46398c7915121e2c2ba864f1692455463286d918d6319c0dc936d10e107f634b804500d207f4a0446fb8a9238846ee41fd98e6514c1208a8918f21e2c0eb864f0a9231944c8899518d64b0408a9279088a024c43a84d70f9a205c0fe8d448d2f1f0c34b80450df6079c1c987c7865e514a37dc04500d21dec48d89190df649e41978393071a070459983808f871bfc0b5804500d21deca29832f07260e345f681c107020c7c1a982f51b5e49e48b3801d00fe3c3a37fd40900891bee52882df16551a5e5a78a5d03ce33ba216d453008905f63c5817c878f03140d4943f008a10b459f92a9064a0b5c3278647078d10b60d48f26878f31943e18c68841b18dc140417d83be150c1a280ed24ea1bec1518873036247a40be41d586563fea0d4c1d50cc2198c332804500d21ddc0d4842d242e0f1c49d86ff0d2e24345868b1d164a4924275856115b62c141e68b13162e0fcc325820c8d2f031402283c7085a079c1c98325035207543278af30f8e10cc323869715b2513237fc66103521f8c57a442d8352198457a83c703e224ec0d481d50cc201a437f87e315e6157c5a28593085a47e426183a3120a243c11486051f011f8e06280690cc207540d48af30cc62d141da8ae915da18142258a7c8dff011417083c703e20e441b7893b0352075403486ff104a211c4878b0f15722c9c924882d0fc62c62423c3c7008a06a417092a9064a193c55f8ad9108e191457487c315c9211e3278b0715fa181422586d910c51f8e5cc87e2904b4aa4192864f163e2c2c5628b2115b2191457d944916051bfe062804503520f1c03492a90cc2) (ReplayFast.packedGroup 6 0x46e0d48139242202f41bd820d00d20334022845f0e420b64574843515d502f60628139167e033405e811b22aa2be43278af3042215d43c1820710e22b94a358ae6823702f40d48139167e03340228af925520c943278af30c9608449928783040e2ba455a887315d62b7c57281db00f220ec04b86d9238e35141eb8426817b02f40d48139167e033432784eb15de2b7a05ec50900d206a409c81f10cba011422f80bd0a0a089408d417f837e096a066c1b9008a06f416983c7019a2eb2074c72105b103360749217019903a60bf80e9019a06e409c81a900d21ddc2af8b450eae12cc26180690eee1d740228b3f06f608340fe9167246200247e785231bea3dac14682a71186416a0fec0450eee1dfc135925f03f903a6074817f837205fc06240e98352033409c81f307220dec10692a9064a2cfc03481b9078e01143bb80e90b1e11b43ab40e986de07cca2287210b263c74294806d194a04548fe8b5e819b06e402281bd05a60f1c5d681b9027206a40f88391167e03a48aa820d0566033409c81a9008a01a43bb877f04ba15845a282c11e3a09ac05a818b24be44fc11f42c1a2ce48c417542b38566033606680c4856706a40749155041a04e40f8839100d206e40228b4504ba0acc2d685af0272011403485050b1e0b0478e916705d747447e7915c858302d43f542b380d2011412e86670be209ac8b3923123a23f3c811425d8e4209742c940e9818a04e40f8839107024aa41928b3f00d206e40d480450eee03a41598b4505d6168c2d5863703fa097c16042eb967e07c41c880690eee1dfc33385a50be20b0414183590022006403181d309d604ba160c26b22ce48c40058fcf19250ace0dc83c70fcd09760ce8f1c83fb3c74135931f047d06e60dc80c48237117c0f99211070202fc32e865f0eee1dec0e481cd0136046c1b641b98372485c32f813900d203a422f868b0c4a04e407481b9029a01a402281a924220dec10692a908be1c8478e806d05b2041c1b78325167e0974a16884b01da387a093c77f0ef649e4095812716a506e60fe81b90cba04e40d4804500d207c4074845f26c602f42b0872105b209765ab843516a907f60dc865d008a04e40d4806903e203a422f80bd044a07f45b14225a6c6117c908819d0e423c720fed2a924224d8c9d985290cba117c1b78325008a01a439081fd0d1617e423941fd8d6a2d620dcc65d0cbe04e40d4804500d203340f9845f26c602f429481b907e2154c275868b0bf24aa4908832504ca0dbc78e82d900da178c0eb80450f0607f4325820883fb32f46658acd19bd06f61e381a918ea031409c80e908be1974034868b03e206a405e92a90cbe01141f88265108a0b620dcc16b027203a422f865d00d248449b181f1035202f432f80450eee15bc1c08b990e420db478e83c50f7d05362af9362827304e4022814d05aa29020a6c1a915be04e60a68139018905f6325816b00f215440428f7d0b1e3dd20bdc01107a105360a680c482db150ca2e414da42e0f1c0d4804500d203a4910837b041a5024042814d020e0ed40b682d5108a2d246368bcf18d105b65298a95152605ec548414d808a01a42af9353095a3c7435f8daf22cd04e607491c3064a06a4022864f02720b543e38aa115262a343c1857b012e1b640a68a950f8a2c5452988a522aa4db4547414d95222a4c32784eb05662a5a09cc0e923860c940d480450c9e1f1c09c915518ce2a2463c8c6518d61e0c36c857b26da518a09cc1a901d2470c02287c7064a2a2463c8c6518d62d243e28c6d09d631a43b28c6e81d3011432781b9070e0b4c066873b242e06f49549211064a0dbc1bd80e916ba33344e689c9175632cc0eb857b012e2cfc13a815119460454553879d103a1ed41a881390ec203b40a640e9819a06f4908837b25520c940bf9217008a06e416980690f1607f459f80e916a22d5c1758b5481d3193c12e82750f16077c2ba873b070e1ddc3bd817d02a208940b686d902de0b044db89b9199649e42ac930701d10b0608a81df0aea0e1c04b879d0f6a4cc20b6c7770c9e1dec64c8c9b1352269c0b69279193e1afc48b4225993a26ec4df8225198d09763c58cad192e0bac65541fd8f16077c5cf8b2d00f2151c7108830837b01140dc82d5153605fc06692170e7601140dc82d50352193c2ba81df0f1606f40fe837b14a62a2c0be825c83fb485c02282d514a60e3419281bd0f16077c2ba873b008a0b54327817d03fa097646c88dd15262a3c546827502a2089608a814c83fb0e440df865d070e1ddc1b5925915262a34141806b2382025c08a852705e62a620ded217008a0b5416980690c9e1dec0de87c707260e340e0836f063e0c845498a53151e0bbc110809704ea054416087fd069906f632e877706f60e341b3832f11a20efa0bfc0cd008a06e41e381a90dfe33b4908837b25520c9490b873b05a6193c2ba81df0f162d7c4ea8bad13a232d40be8b3f04ea05446528115029a333a0b7c575252a1e4a0a6c6d9070e025c5538801115e220c160900f0df21c7c39182250b7a460a074c6bf1305033607481b9019a05fc908836f25520c941c3804500d21ddc32781bd029a45544e58ccd19e2273c6598ca30af61e0c93c82750e3a1b644428881103622a41a88b1502aa335c38d8ce4829b0e04678834306de0c94327878316ba)) (q (ReplayFast.packedGroup 6 0x29f606580c9215d29ce2f393a082f305d40bc8f9289ab172c26a451185ae1442532c52b23750a4e78e829282bf18dc0af45c58b9a1712531c72b21ed22fe32d88be94bb18dc7214a598dde419a528c5f72821293631a91dc94970df497a4a49874245ca522c2e524a91fee1c387fa8f2b04543ca4a43a0de0f5c8384a3f9ece1006200841108320ffc7ad4a3d947a28fc20884191e8d28fe7a4841f216528f685c90b508263d2a4eac3a313aa0b4a4ddc1f30b251ff60ef8a3e855f0abc3fe42939fa626ec8a882931e8126de2f385d10c450abe15789b6947718d41f944019476100420990d494773d8c1fd8f6c93ab006c92442af855e0a641558f0a936f26dc78882951e5126de15689b6923b112c22484351a4d0a5e78482971f991f8e48e87e324d90fa65f1844f07d1274e4e98fa1094a3e524e9c4a9094e422a4e8cbc71dbd273634080c09397027405c49798be208e23ecc78d0fb124664bc891893931184060415f8be2057a4dfc1eb0172027456b49bb9fa60a548a8416d83b603b40b649b785360abc7eb49b385360ab471f42479dee395c1238e6a8ccf17bc33349b19c1e0f5c70c49a78c161824696498f8c0a1e24566429185520a44790498d80864b2a4c1c11d250125e68a7940e84a7172c855424d84a6395471e824d1c89094e4bc8253048a39a24bcc9791d5d25fe76a83fb08223b6a2e2c5c50b7e407a2e0c5c10b8e1734875497d8be208ea4bcc2471cbd016602181f900b24b2a4bac9751c5638cc24f8e3a92eb25d425584a11ddd25d676384a31d7d25be14a88aa8873422483f908b207a10e47ca49199d2e246472049699d2e094c720495d9d2a3a2c490c4031d1d247693684a30956420a3f2c00b0fc924661238e5c922f1a4435c490f9d32390414a8e6e91bb3a2c74883d51d19236e84c8295207d23669e1850691873a4474b83db1d15229e02480be910b3a5c74683d71d15220e28484ff024613a2440c55f0b2521fe73b8e8107b639f2431c2c50449218601784ab255d19fe355867e90af17148ff481d83b6095a33ac67505423dd414f8674901f20744074439852a10e2425cfef20860a5485348479e3a0112416c3ff082241fa412d03d052a3fa240ed137208a0a447f8481ba0760a6c83e4817852e44e4822480fa07641f414a8fe6900b076c97e42738a1209cc28342578f1a095a3fecf57209e0a4c7ff47f9801a006c0434257889e191c12b47f3a652181428947eb8c0a19f23f3cfbf093e3ea23f1d2151f311f663f985868f9f075c57b47cda4fe31f492c47c78382073405d447f8a1211fc28347c5897a48ca287c78b241a143a3e1c5590ead1efe7b580e11186108420e90d48f5313840974773a3b64f0a115c04304551da62a787a88e9b1e0c91b47238c864d9a390c271062e09aa21bc55f1bb210dc93c471fa1be163c874471ba24e163c899471983c2516a38bc89d0e8d1bfe3bf83bf254a08fa34bd15f0b151a369d381028cff038c24946498aaa1d5a2f1c1e10f16115c8e345bd837e164a0c1c7c9030514be006801b0101136e1c981c1064111ce3398dc088db001c9c544378eee2b42175c2eb085b10dc22489fe885715243b443f18c8644ca1e3c3c70ce619b477243c79dc619c477b4051813601421dfc04b03510eae2e78b4486cf17445a243518bde0f321a6c1c125a50c260d4826a85eb070462d42f38b1e4392177c7770efe35fc5a2859b0ccd0bae50a8435140d06a63bb877f03510b4e31a83f68583017402d81d2824f114421b8a6482374d1404240bd817a046c093806903da0e4c10c839102860acc0dc804485671dfc16282c7268109769b7940284b7485c04242118efe083423d91a6824f049c08d842c809301241e841fd8dae0f0455484da827301743fc4127817a049c0f5811b0efe07f4332809d027202e20fec0bd03d6046c022806904b647dc12e81fd0b46084212ec11b00d2197c1f8425b83d6011403480b90132086412d413984ba4aa2093c0690236049c33480bd043204e4034811b0cd22ecc02282e105ae02f43278ffd28262e6c5cb845525520cc41928b931ff60a3c1508f1b17b63f7a12ec39106621f3a12dcf1d044b18dc1414127824e02f409c8045023650da0fec1fd0089084656b81b883fb199c31b81b9a49a0a241508e82824f01a408d865f0c4a198405e8045043207f49088bc30cba197c33081eb00d22b5c0dc8127079907f60fe81230cc2484403482190cba07ac022877b15ae049c27481b904ba1a2c034836f043219840f580451e3a01b405a885303164de41088daf0796121465e41278cbe07ac1d083d1000e004400a809b1df2049a0fec65f079a19849548331242201a410c865d03d6011456b81b903fa089412e868b064a19840f5804500d21dfc2198f1d016a050c0e99379031636bc12d821084bb2efc1698c8684b71e2c0ed8b1a844b2ed41698c7a84232cc41698b4c8373011403481b883fb2eec1698c84837b019c0e941b983724a4c78e41b9a49a0a241508dc88353497c11f4139813a118494f411ba5da02f2066c187010d02f605e8045019a06a4074cadf05ae2bd205ec045019a06a418480cd02362bcc03480cd02722cfc908836f017a0dec0dc81a90422083490b80450eee1dec074868103fa459c0058daf05ee1afc3568683090214a43b941b98a12) (q (ReplayFast.packedGroup 6 0x1e020dac1db243506be21985790ece06ec0d781b50aee15ec3b6877107b21abc39785531a3e135427984f11612348c5878b6f0bf60c949a9836924461d546924b0f8af6154c2bb872f0af2347c27884eb07b210cc5874b138bd60f32587d2dd0d99154e2a9843326a61cba2a9c72f07b215ec2bc8553270a2c3c278870b162633fa587c72f0aaa154c5874b19a5da18921c5c1f107152c5e2e7861e953f0ccc927420b841600b406491948a9f22ec4548b1486d303b42a7947106de0c94911416782ce1cdc1b44769867a4d6a2a7c54f153e1da2587c6cd07b1298e2e786c890d74f34687484f86563f82426c1c90a4d1d1639585268e67059c977472f8aea15ec66645bd8aaa16f453146e98e5e1ccc2db46738b96126c3a2891683df07bc2c94671807645aa26ac57b0aee15d469084eb1a3911762f486e90b6d0f66587845d1ada0f645878415083245a401b8d84899700dc030808088bb38a41eccd71161e11746b683d90ba235a21ecc3d90b32132c33583b7000e354c9c48d5e899717642dc83b3076e132ca0b84d48cd712c46af44d5892e1a4423a885510a21f8444d841509aa13146c844d5805a21aa265d417082a369a22ecb0f08ba1744265867108661a2c33584d48ce3132c2e884331b9e1a2c33984d58af215d46888d1509d61092265c5d9099636b420c8d76899734dc42684191b9d117658785d108ba36242e884191bf5117658785d90ba236ac6fd859b1ae211740b5841507fe37dc6f39387033206746f88d951baa1d0c26a445d961e00dc2ec85d11b5637ec6b8857b0aea372c33882a1162e0204052845d109e1f844378d95082a37dc2658424962f01841ff8de6909b15ec2ba867327d602a442644758aee15e434884749627353c1ed8d6890d7371c4354b0f9a9e10446b6484d88ba21343ed4b0d8f1a162a400c09710012c1e2aa935294fb1b9c3c0430f8da61dec187822105a1013e0278a7c95fb185c30885b695f71b943894af180164ed2575c00d0036020a573d141047d03be07792a095bb2aec538807914a52aee03a8077166d2a4e03b8b3a94fb17dc1e848af9caa39241eb8e4a903f19848c587c995f60b323dec5a30b3618923cdc6a505f11a7666282e9197510e62e5937282a7278c17489c081df2b9c8e187110d3a1e6c910866103ea15f49b180ef0b3617442e9861902a60dfc8aa8439050a027c9d28765a7f2462a21cd22106fe166c0be859923860c9415b82cd059e028411e83310f7e065c800843918262ec455082df1cde0a5474c4439a002031435a8439180650cc6028acb0eca29c221cc64b0f7a1f242019055051210e23e4d0630512428a3ded05b0512424a1eec011013e08f48c541538cc203bc2cd817d02a50ba635a80c482fb45e457f83f682a703bc2e8936302a503be57e91c326c61c442fc869d0cc24dac2be8aef15e2462c8bc8af70392073404f82e90b4a16ac2d8862525da29f428291d70d4603bc1d384d115ae466c3df4153810a1efa077d3530a0a125c2be92210d3a462c04f8b0726c60dbc8e18325050a0de404280ef07ba054c3de817d00ee294a0bec7bd00e605f20a9c43302a650ca0bec43302fa29c21eec08507ba2a843e480730f7b3c6479e82a11ef90f765b68a5b16e62de45b88765157503be21980ef07ba05f43de40ef81de1f242a88b368f93314461c8c4315ba1d9463147bd8a722d6a1eecceb0a762d8a0a9c0c50f061b5c37e88af0f921ef440f815307ba2a4c1e08aea82a732f45aa8a9102a64d92549c11707822b345494adba14642442068f3c8d471a9c351878094fb1ba43c086a709d10ba62be92210d3a19848e18af10e222bbc8c5809f15ee45e49b1879b056e2c343c08d7f0c4a090419786f109d6137c1da895d05d233a44bac1970f7d0ba633489750f7e40042e58085010605ac8aa802505f20ba41508adb1f5a29f41344adb95b63bca586d2210cc2470c578871115de462c04f8b0b86b64c42583c37b24de22e4142469da442470c330857d0d364a8438685cf0d392bfe04f82ce8f371e6c9504afb813e0a123cdcefb15f61e6c76392bf076a45a470e800509623bba57dcae715f52bf692b85eb0092013c8c54afb88363bd257bc26502192bce2f6823c95e30b34167804704c617b4577833304791a7636586cf0ea21e046bf84eb0c4a0cbc378469b8d3a1a6c3c04aef84c649ea573c58f236d2b8e0ec837700e6060256dc4031db52b5e07c810125211fbe04b87ee95ab16042bf8cc9199611bc66346e18dc61b842db4ad383e60e4a568d1c30a0d2b360ee813a958b1e345624ac78f12116c562887510ee22a444986f70ede19f2562c1e108b6163255cc37f24212a5e54b8bb8956b17cc3c04ab39afe187a554c14523852a9e934835105a1251e4428946912318145d647eb8f121faa400c65b23c2200415f41fd8caa1e24302867d1122225c42f81fc953704840a44973840216a42d081ff262507f642481fc8bff16a42ff497192e225cc01149d393a6421485284ab1f352a6618880e4935f19544d74a9797ae18145ea4a8fa10a426c2508f9a951318e41f94a879d2a10247474a7f8eee1a123f9c78908aa1fca527c6170c22479a400c849100103d6309861923cd000e0018d6a81df293c543853d14fd000607a800101dd2a0e1c981c323151b763c681db0db9) (ReplayFast.packedGroup 6 0xb7c41e89231372275c223890b12820b94424889713ae26e432a801d001e259c3bc89e30ac620c2424c447012614a443c884924264ad44e78557184d242e46f89d71372111c0f385b10b3e485c9a389e30d96259c1718645213242ac7a981529063119c0418830907b0c0449185ad03ce45541c9881f18ae16d21ddc1dd07750b7e09d82df18a920c61cf83a3147d0b7e16f8923107a20c247dc319047920f64d4833111fd20c62cf800f22ce00742d6924f033a0de4142829312d62f2c47d462183ce4d1a16fc8df07420e9449189b91352079c9e18ad91386250416f910701890b7e0ee832d285226d209dcc550c42259c46f883101de04ec4e7816b003a003c03f8529137201cc0ec839f0746111441e82df1e6e3cd42028f40907b0e8c1d2895b06ee36dc43991e91676165c4a2873312a504ee41880ef11be01cc0b5801d001e01fc0ec852915b24bb409d883d143627fc1bb878708ae1bec0d98696827728544f6890b144a024c1cf83a1140e110470680ab1c1e0f5c3d28e190f72187409d832b146520f60ec883d012601cc29484450f0e1a5a426c3a3074a27c43998a04907b4bb456c80ef13de28d448884450cc24a849b485f914721e2c195883c9063237c0b5801d001e01fc03989d705c63d0432289e28c4305ac62a88df003a003c62d807f109a259c039862114620b8c703462191be05ac62d801d001e01fc626896702d621346278c67251e01cc0ec8529002e169c63183330c4228dc2c5887310ee47a43d3883113f6308c9eb8919128127ee0ec894513f629144f94c63a51e16c4010801d0b5a0bec6314c678b6200842cf801d0b5a003c56c82fb22ce318e6118285052531360b5801d001e01fc2cf801d0b5a003c1c6837b050a459c625c29312cd213600e85ad109a0e4c1c681c306f60a14956484d8b6200842d6884d15b20bec6118c56909b00742d683a3074a31341c8837b0ea60a14625884d2559313633081c3038a31348c58781063216d2512c3a1074a045408b89ed2786289262dc16b003a003c04088e9873e0e8c3d148e191c24f0c4744c5988d2202a51bcc5914661e3451b4c598f121e2c5184975873e0e8c4ba4a1d83ce0dfc1c741d58caa0752286c39f07460e944e99095214a427c2868a1c98af4a84131881e98ab0074007808317d931464a9853112a9313e222845b1431313600e85ad0eee1cb414282ce9897008400b801d0b5a169c40f828502d208f495681c303a207341c983190591310e1d183a51db93106228843b14292aee49189cf138e031455d83ca987f19843328686984f0f9c4e34c2386f6311c92c4c21832e134260fc55717f930761ba936698371dd4441492d938200841cf800f17f2307449684f3020a306c60f8ec1094238d260fc49d093238aa60ec92726c600741cf800f07420e8c040892907520f047ac90c90816431a60dc39f074a38cc77484a71d7d305e010839f001e0e8c1d289ff140a14cc1f3910b21a212842378fb524b6280a5fec15d25052fe60f4839097eb152c2998a2c97db0e7c1d187be919b23348ed80df23092f8e19986e7063e07048834bd78b321694308883297ab1a9c2464bcf83c64c6a5e5c1ed178f0cc41c9451b8f02146c5dd4bc383e2441a5ddc6a309252e665cc835d24492ede1a092a882f31b640bc4bb582a2151c1b8807903692ece31d835b050d031e16080c696f72dec1c84af5a88a2bd25cdcb0b0f012e5e0ae87388b8b1b7c08b942725c5170634f84928b7717042e290090b76401a5c9c6bb0d8216da372c6e50dde0d025bdc1c305a12de621d8bca96e702641fb4b719af2021a5b7c5cd1b0d2d7e08b942726b92d5e04e82d096a74f2c1db481786de3c947968816916f0dbc45b829d22e922de45b8ff105523d025a8c0450d092a6e3779458952707b454d429ba1820a6c7a64a77952629da5a7c06507e92d362d2859d0c3d033e067841f1d392d2e11e8839008e0b3a1d9d3c122d2001c004939107a1033e1d98421019d2d262e88e288767103421083b2968f145424943b3876a0edc2cd8ea31d3e00241d98da11d412d1619c935a8dbb113c36e4b3b82a20dd40c042098a7a08223b9c773234109de15c82769667000c34d4b2f8b024872595c5a50b3a18920d6c6a505fd02ce3c292c2815b02b40d680b2910f10144434b27810a381a592c4630d1102be16a8091015d2c8e396875c8e471e143914b21a46a46fa58fc1f106f60e4214dc29b209506f613f8063037909161228e86958b0b7432b85138f1a2b1422d8512856b076415a45178a2e123258ec5a30b560bf418e4b1396263e0c7b284111eed19fe33f93c2963726d406289b927a6270a20bc417082a3d8a589cb130826107c8934b13a1de106486f4b0f8c2a186c2db4b09a2ee074a580c77509d126362d485a10c3d1dc62088770914b191c3258d2e8c43169c2cf862090d316641e9485d8b46166c30f43df8ba20f7a419d2790d091e8e51f858f0f7d1dc61d388c70826103c7be476d8e1620ca0d5c65b160105e63c5860b0652088c80791c7114a06ac88b417782f23bfc0bb8f328ecf07e44c6472f8b022c4a362c5cb1b2e245a35ec0cb09461a4423c466588c603bc23245fb82ba07a42ab81a28a6b14d4462457981221e8a2a9c37b24b113560e0839287b321a442e43698d8a1af42db41bb8cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd4062878302a2053450f81db0df601b41a5416f8f060e7c1d183a50d6a445489690e90e92101c250818311790416087816b029a15e42b7884f018a28b40828a350f2621c443389d9143504160a68a2102d600841cf800f02de04144889197141905be0a68a21145a13cc0b78a0c909f15442a68a20885b03143c1810f029a2b4c0a983250e9222ec454842d0df11f2e08789e28af315e40b5801d001e021c4744579821e05341d083a510610d2e0a6810f02d615c45f6410f821e0e946da8923021e1554062834b0f16273a1a5c10f0aaa273c5da896685e726544d4822312810a460a689c082ab1e24427410f8696271c14888970a76043c0aa80c5029a0e7c5e889ff1432283c30283a905e5055608789c7112e14ec1a58291029a0f9c5e8839f07420e8c2c790d121e644441eb8c171401043e00e83430042225c0b58169138e14ec1a5843302aa15dc148857d0706005c22f80ef03ea028c0e9810f0af227645fb886d11ae257c3e5837126c915e6473899d12ee076403a82d50af1225e4e3814d112e14cc4e04897869610cc4e3813b242e246c5fb892882df0e7c1d283a902de43842378a108e330ea4493445189ce1bc21a5c29125ba0e7c1d18229147d0a5e7ae834b1ee10a460628291145626043c58bb5125e2ae447580af815e04ec4d04291818a225c3c582911572259c5da89228523225c062814d0f1604ec4778a65003a003c04184510e324a3c14882968e3305342d8859f07420e948a992ed0ad20e4436781c10eb62c04281445186de0dfc55d88de852f008400b801d001e257c46a8c8d126e11444b5817912e10a46946801d068616b414382911216235c49c86d90bc6266a148c275015e23444708223204a0a4414b40af88a2078438c807710ee1e9c05748ef92f62ed490b892a912f053450f8533068616c42cf801d0b5a169c1d1813b050e268c50a83e717ee31044778ab9127e15a413a905890f311bca25484987420e9436b86d9112d20c660d87cd87460e9429391b50a3d143e2558f6903323eca1a5c49f1eed0abe89590e7093e44ca0b7c39f074614cc1f383a921a10536062814d0f9a273c28784ef140605bc21e8a1082df053428784ef14060e7c1d0899710161f34231850f09de053450882af0f9a273c3c581eb0696288c296858510e221044338dc313b2267c4fa809d02de08a405c450f855e05343e689cf07420e9441893c30a1e23fc1a58433265627ac9fb8871108227a46e1813b1215178e30583290bc5143e157850f074220c41d293c30f9a273c3c5814d06960bac42485f910f24fdc43a88711152210476589eb13d2370c8db890a90f31e2c48489070a5a161443888411b8621e2424c68b0a1f0e841d2883127861f344e78bd11092143c1cf83a11016241499589e690931f342348bd107420e9441893c3002e167c2d3800f027608fc954916704d60d023e8c1df263117762df84710bba1f42418c5070f9b0534157834b073e0e8c2af84eb144628441f38ed71d76106c76d416f8aca0df4591414d82de0abc0a684f9003a003c3e6856501020e7c1d18463147d1f360b78c548a1f143c4248a0a8a1f10f422a8a1882df05bc0a684f9139d0e3e05e868482df1e2c0a681eb0dae0abc1a5813b071e143c90b89c7124626b44ca883102dd0e3e2d880210b5a0dec3e6838f06620bea0a6c14d11fd1e4e3c587928a1f0e0c1c3899886971564621414d8a1e248c1a582af074615542af89c7136a25d446f814d13ae2f44302853b13720f9c888497592ea26e24c7c55f26a5143e15788ff1366143c21992dd05d5143e08b82af0aca134c28789cf136a27b456688df029a275c4c789b893db1ed442d8b1a8a1f045c1cf83a50f16077c28793190d5e508a4d9c32514390abe15789e283f70e841d286d703f520c632d89b8885b0e841d286d70db220c2157c9670b3e003c1579167003a16b409d8283001e021c149414f939e248c216814e86e70cb406242af8b3e003c8b3801d0b5a04ec14185b10d960abc625839f074a067461042af855e0074007921101050abe2cf800f22ce0dcc00e85ad02760a0c157896686e7259c1b98377135a455449149978b3e169c58c40ab8f4202aa427c605109d25d60ee8b112851254e22f8686928b08a43d148e187420e9447041fb8db207ea485c3a1074a265c9e1899e912f288c9e189ea8e2f1c5c4394879827623f2432d309071d212622189fe907b324c1c041cb83961e02418c9a90f2b4f0c4e147798b9a3e3a02bc1f70052015c63b410b8042003c085474592a20f044a545b58b9a083a115c5e50455165e38987750eb107ee4f793c31451053e4f1836f03ae161c43991e90276167c00e85ad001e0e8c1d2814f0e66271c8b3828312ce165c4d98df2829f26b43c3836f03ae161c439889d23d221c440c83950706054497e871d029e36ec2b9806d004e1d240fd80550d26330c3ca91990116069c46f42578cae0b5c12b42df87460e943a2413b85be04ec11491be8aab155462142df85be04ea286c2fb14950b7e0f2809d0b62167c00e85ad073e0e9490b82df17fa4d143bc85b522aa4d1c14286cb254602f48a989750a191de616f8bfd242e16c42cf801d0b5a0e7c1d28bc30d961de41bc8285254625d405e850d89a2054c286477983ca0e4216fc86522a504ee62a88df0276) (ReplayFast.packedGroup 6 0x492c4f189c703ea14f40a7410586f2493a070c0e10a56150c49740e1926214dc51540d186f60e32057c6d90305016602c83a3074a02bc068850b0e6627cc21a884c81a30a4406880af0b62167c0a6810b0d92043c0708153018a0e8c1d2856f02c205bc2098181221e04147b7418187460e9424f850e82df0e7c1d190d70d6a286c21a8a0c82c3042c0a68291015e16c42cf86c9018a0e7c1fd83ff052e1ad48774153886600741cf800f0746491c0b7936319c60fec0408f5e821702bc17580af08664b741cf83a304521002070c2eb015f0a440a680e102a602ba082c4a103323eda057c0af052205342d880210b3e0e7c1d183a50d9e05bc08290cf21ae128c7d1937d02163d6c861816112cd041614880af0b3e16c40a686cf020a05ba0b0c39f07460a8c83f410587460e94082910f09563ecc0b08f69083e4432082c39f0746127c2508fb702c204120b7c39f07460e94868910b093e44520b0c199045103860578291029a16c42cf816102de1b3c070416f873e0e8c1d2816f0b1e434424f910a82df0e7c1d183a5219a127c88140e1874644242c79114815f03441488059018a05342d8859f003a0e7c00783a3074a02bc0b080e10a161ccc2aa8c1f0d9227f435a816f0102117c0c090de81c302bc0b08291018a05342d8859f073e038436482970d6a1c6c202871e82df0e7c103858f03f605ba14bca2d07ce286a070c059015e0a5c07088e90ac608a214bc9f707ce27ca070c0d126c6058400e839f001e0e8c070837d17f10586068829100b2053429485330a9a043c4968c4313ee0df449740af8522053405781538a52054c621810e815f0a4402c83a3074a02bc285873313f20a5c0b08181875221320b0c3a507461ccc02c8db5124a076c16f814b0e5603143c5858510e620ec8f483a507461ccc4928017073e003c4b68161045201e479584270532060214bc3a5015e05341d08830840f43a42038f7e815f0abc4dc8059029a16c42cf83e713ee14d414b80af0e5a0dec10340af818a21243c5858510ea22a41488a2d162a0c9495480ae852f01644fb814d0b62008414b8568815f031447580af1301038604080e0855f28ac1f38a14852f14342b340d181a2275a0fdc40721bd05be1cf83a5052d043e427854b02de24ca068c29100b205342d8859f01a2043c0fd82af188627dc29986cf075d07ee08780d105220164062814d0b62167c36481fb13f90abe294810f01a20a441cf83a5055e1f8c1a1921700b205341cf83a10ad2163c46e89f08687039c062878900b20e942aa8db505be27e4492814b037e072422791ab00da01d405c88e2855f1d541578c4705bd0abe0a692170759043e068814d0b3e0e8c1d28733055e043c1a58343075a18a452543438696043c18083a507461ccc148814d0b620e7c3f183430ad21b44525434b821e0e941d18733052205342d8859f073e1b242b3856f0fc60664474410f874a0e8c3998291029a16c42cf810f0d922fd41d7410f852205342d8859f0d9e1cb41d283a30e660ebc0a9810f0eb50abe068834b055d0ebe1cf83a5214a426c24f908486970e941d1873305220d2c23789c6875b0e7c1d18569075a41fc84984110b1e42321d6c39f075a42241fd858f21310eb61cf83a3105a10142c7908086970e7c1d183a52106423c202909c855f26a41d283a10f2907ee35a8643215503461488059018a05342d8859f073e0e8c1d280d10dae1b64157873306962fd436481fb0d6a190c1d7911921de10b42b3434b81a20e94369814d07420d2c44142af87420e944fa93c313c9034602c83a3074a034415783ad0e6625b21d6c0d1075a05341cf83a3242e08a42b487be855f0b5c171813b11ae2c7c4cc41538a7e14cc51540d1875a03143c48291029a16c42cf83a3074a1b24068873317ea159c1d78a35089e161443a88a9055e19b40a986f6855f0e7c1d282ae875f1ad41f840d18b62167c0a686c9018a1e241488059073e0e8c4fc89fd0a8a1ad4321911921de44cc06885670e2a1f321d6c34b11d20a4402c80c5003a003c91091c306de0c941d689fd22aa021a1d6c643072b153c75c434b80b20d0c09d899905ae25b21a1c10f2441081e367875a821f0e7c1d1837d1289016602c829081a315141fd84050e2e081a02cc7cb0b62167c0a6810f0d920d0c0628021002e00742d68395073e169c1d083a3074a1ad42a5834b05fe04ec143823f00b20534068810f0ae21f2c06286b50b62167c364839f074615e4082cf2324e6435c2068f6481a3031408781050f960d2c4918343004216c417f854b0d6a167c0a686c9002e00742d68395073e169c1d083a3074a04ec143823f0df6016688a912d21d243fc858906520721a6406883ad075e179431980588df70e7c1d1858f147e15e60ce915286971f2c2a580c50d6a04142d8859f029a043c364839f069615e45fe871921d115e61a587cb018a1ad408285b10b3e053408786c90a6a307c1cf83a10746163c4948719219514d61d083a52786053427f442d880a0fec38d434b87420e949e187cb018a1ad43c185b10b3e053408786c91386271c2a5871d073e0e8c1d2846f0a6a438c8878867080a22d43a3418386561c920b7c52917fa2fd2082c10506ea1c74087816b029a15e42b7884f0b62167c36480c5003a003c0b7818311d210b40404183820a)) (q (ReplayFast.packedGroup 6 0x158625880ea84f3173c38682788aab15445ae454f95d607fc101829312c5150603992ce8a6b108484445318e222462297c78d0cf914ae8f48ae2809b01344a6406b80d618f41414517a63e02e2288c07b00fa0472287c45b03c220a223cc0cb08f1138e27181ca8a1b1cac3ac40cd80ba0332285d1dd0e65054e3bd87128157024c08b8153015513d60ee868f0fd508ae3f4822a830717bc55a40d183060342007c00f172513560078bd68907003c964446f801e2c3a1b4c00f06d1117600786e8889f003c22e4447801e20ca222c00f15ad110e00788ca82af003c0ab40f5801e03d221ec00f149d10e600786e0886f003c21b4431801e183a216c00f26ad10ae00789da8853003c9244427801e49e2200c00f24110fc600791f087b3003c8f34125801e049208ec00f02390f0600784828257003c0954023801e008a1d7c00f0b6d0eb60868684853f0a7c78f43a5a2f20fd451d8afe853f0a7c1508f8287471a4c21c43a18eee1a221cfc5a10b5218921bec71125510b7e0ed82de86ef1b642f1434b88661dc2122c24304890d2639587c2868b173c53942b3856608421a1c0310b690c1e3538516860b0cc454942ff89864e12179c05f161506be0d78d5a85d7078434b42df8f0e10aa15ac2db0ff50abe1d3897e842318dc10842a38f160d12020c69f00810a660eb874c852f17c437f42918656374a143c10b1c8109d62d985a10e1a1b2a0c0c8db1fd5006e00d9217030108a62d085a90c4506060c08962842b14c443d4181840a080c00d927f042a1fe40c0421f88123b0200dd21113c2454c48f896306ee006a03fc33b0719006e00d800d22a601fc0c040b3932208041018f51016508564b189ab06e2247a0fdc1ff040224620ecc1c3072502ce0ec8991016607ec23341d983b224f44c8936b0406080416581c30eee1dfc8f681ff0b424d1c559826a840f0d241828307258907ee100820323d907664c88201040647b44c8893b03f6081c0ec88f1088a285a103c5a10b5209040ff82010c462d820fdc991127602cc51788ed05ca3a440ecc0b303f6076447641fb8166116c2238a1283b3110c472419983fe168410085a90c461c44133418387b22312059c20304022644165936b0386022c32791ed127616cc0ff85a113aa060c297930f0332157c1498987122a234c022898b00ea076422980b2833300342d0916b132224ec100820323da4dac16581c30b6627540c1852f147e264449d8201040647b416581c30b1e4c3a0c1c4650b4200342c9856122d62bac51f418183fe080c0c081831e220a347eb418385120a7c794418183fe080c98a417789c60f4a09ac1dd026905be623836482c307a42b081a082a70f04420885b08621dbc98b414d801e260a0a5c02f0b92203209dc7030f01043e00787310e6a2bf2082c5e50ecd01660bb90788043149c290872b0ae1007609686ef0429005e79b907f083e424a007c01d0482167c2d380170cd2188c0078059139e26d427b80210c12163c082401d801e01644e78ae11281003e00e813b001e005c4da88df132a1824562401d801e04ec0878017003a01641cf83a1136a237c4a08995158a0cec521410f802e237c16e8994801f043c120813b251a003a087c05926922502082c39f074a3bac7618ef109322702070c5c9076102263c687d0802f275c0708059067604ec02c80e10c3a041400b85a7047e09ba007c0590b3e003c04492a881c3005c07081050b4e08f4087814d00b1043e00e839f07463a9c75584051d61038600b81050b4e08f44ac894301c223444a4810f0882252a087c949003a01640a988f7022a2b340ee87b910ea043c4aa84f112a21d142e2410f803a160c72c858712b614a490b8c4318a2244a070d28b12720e844a58059073e2524070845f10161c4408740e19292058447b81151296025c32d857b070a007402c89552662077c21e85411cb21ed43dc895112b61e7443a84ed1572052c2c3894f05be03820b0c94b0cb6016427a84fd12a215044aa414f8cb615020a6c59f001e022638880891231041602c83330209043e00e83a107463aa475584291d59041602c86e7001e053408789890c3a04140a7410f80b204ec087414d80b204ec0a6810fa51a1354087414d827601649a4816102a60e841d293c3003a01641cf861d121a289c4d288f31416045c0ee809105aa2b343dd8ea71d521e9c0a6416180b21b9c0078713020b087c13840d18dbe21e2010c39f0742202a00ec059012a00742d8859f0b5a169c47c8181003a24340b0805900424d244678459027623f419280d112060ad428888f5143a2442068c181003a24340b0805900424d244678459027623f4048865702de0c9406881051222223447a418180b2025409d8181251a007447e88f700b205bc00e8325072639740e08223021e24020c0c05902de05841cf83a10c3a22120b7c01d064a01642d8859f0b5a169c09d92a9012a233c47e82d511f1058600e890502a7025402c414f8c3a1c4a085c2451cb9008609d928d001e0c9402c859f0726070408782f3011238f472e824f1281007609d801d021601642d8802105fa2f8a00ec995021626a400b85a7047e00842d882ff003a16b4143814f135a09d44b3414f9ce20c0c72d414d87aa02c2085c32502160e32087c6e70641042e1d283a30e660c9406881051246) (q (ReplayFast.packedGroup 6 0x1d6e034923082af08f40ab8125039d068e0e481c303451d363ba871287b7393c72483db1ca906560ca818d039d1d2618a86c88e8f00dc1f5474589fe0eba14ec29d20991cd611f84bb02b64c7a397cd750b46017c13f8a5f04d60cbc11f800722aa45fa392c4e5079d1c7e2cc823e853b0a8414e8eb68e374e3c1354719a7b608ec1ea931e8e2b454c0424703867e08fa380c2c101051bfe54a8a4101da294a119c0c504662b7a37dcff3229a42aa32dc65b1bdd1ba678c93271fd91b86150828f1fb90a567f69041052a428a36fc4ed09d21dd43bd86870b01172e2e58dc48daf1d0436246d181b6073a0c0c2d903011b261fe82fa8d2f247434b46b78c720fe228ec51d03951a9e1b182848d4b117429246a38e5605a234fc40b0c491a6ea2994508d33043c0e84697a2863302347c68b257e03021fdccb7105a424c1fd90888ab7229c46e43c18ab60f0205dc42d017505c60f2809d02e202e232cc1c313b909ee0f5809d039d058e13d816313be0b3a319c1d100062712025c04b008e073a2b1c6910ac5009e013817523390386255882124560382314c0190211127e24f849b830e073a24cc62909323f042528fa68933126424d8fae8c531f9c7e246238cc207c4954809d0c4615fc34246238cee4aa4908866106b2019c2ec828525421c1c3de460f86320c5c2ec85ef80ce073a2f2c6e71685178e2f193b91869178e3238d1a809b0fdc1fa86390a45000e001804c8307000c0c1413b800604ea2efc0030f35031e00180c68a37000c28d45dd80062eea2ecc003173517160018b088b7f000c8be41478006051a0dec003037906b600181ac8377000c0dd459f80061eba2c0c003156515fe00187648583000c160457d80061a8a27fc0030d3512ee0018ae68973000c53e449f8006364a23cc0031131102e0018d7e8803000c8d843fd80061a921f7c00314910f56001931a81bb000c06e42c980060b221d8c00311710cfe001925e8577000c902422780061002109c0030e01074e00191c883a3000c3c041cf8006074a0e2c3251b4625a20b8c00300fa01ec08e81e3013a074c5e78157045e42da079c0030d4640ba078c003030e4b62061c003009a0f42029c2231001010e2d2859d0c45000e0298043000635440618d3901e22dbc24b849e81e3010c07980f08187010c07880f300063544061805300862dbc20381711c4a3562001c00307fa359c2be8581111d030e1fe8d67097e15f42c084ff00071bcc061857d0b02000c28040c380a60ff46b38497097e12f425783ef1ae61a446b040038de6014c02180f1064a0ff46b3926509f6084c6b080030e1645b46b98d5102e21a441d840038de6014c02180f1064a1df46b587130006177c0618d0100623542029c0f1064a0ff46b3857d0b02071425f805309fe499438580e7044e127c69c41c581e20c941fe8d670afa16043be81c51bca12f472388830a021c4c8b69264838b0ff46b381d10afa07140e784c11cfe1cbc6aa83d5093e4f120e7cd51008635cc2e580f1064a0ff46b381cf0afa16040e281491a7e1404283840b095e1bcc6b086910d6e22843f0877901e7093c6a440438086350a078c0f107fa359c69c80f31aa212f44518d59081a35ba079c47901e3010c1fe8d670afa15fc6df8d431aa2173401882bb1a7e102c24f84bf095e35cc6b080cb01e21f7c3ee87b111160cfc07940f187fa359c15d8d3f093e12bc6b080cb097e35cc3488dbf1aa2102c0218d43006217346a58779277a12e435c889f0f6203c40988d310b3e35aa25cc3fd1ace010c6a1857d0afe1cec2b6819d0972353224fc3fd1ace36fc6a882bb1a7e102c0218d430afa15fc2b4816b033a353424f87df277a12e614e8d48893f15f42c087b1279e0002205c3fd1ace12ac2508d730972358215dc3fd0576359a1f7c0431a8635441d8c03107dd0cfe45989168007010c6b5840b00050ac62e4929a8087010c3cc41719ae6358424f8d5080a715f42c085c50a01010e1fe8d67008612fc1fe8d67008612e42ec82650562097c0b880531a9207443bf82d10afe35842508ad519aa31b415c8d4715560f9c6ac40438bb2010c2be85810a020cfc93e40439ae6014c2ec82651ad6097c0b882b1092e1dfc19283fd1ace12bc6b0804327a212ea021c691019616fc01783b1008637844308823105621443d98563233a075c5af405380a635422ecc5d9245235422ecc57f08f247d46b784051ab111e669c841f1add11c62d286ce87df35449578d7283f31c44577405387fa1f146b34043808607e406583990afe11c42ee88230c5621443c7847900a60fbc1fc8d588b8b0ff425f8d668b6f006414245b5800e33da2d8c19b275d169e003823a87ab35741ea8d508b3f15f42c087110a0d16162e591a8881708846c68d4287fb0ff42bf858507e50ff6205857d08c20ff2205c77f0d0a16c42bf859f07e6102c95f85a71bd116c62bf859f07e61024201865908164afc6ef45af8aaa33c22d6c0072751167e2c2840b0b3e169c6f484031bbd169e20d84091bad0ff61fe84150812378a1fecde907fa37b22cfc59b0b5e16ac95f84468817167c6c5840b1bd1167e21084091b0516162cd857f23ea0fd48cf85851bbe10846c04585883610746c5457b876e0ed400391ac815707740554579832645fa2b3c5d923a1158e06584a108ed) (ReplayFast.packedGroup 6 0x1f3408d83db114e0a242d18d7510fd148e0f8811b051609ac1389349271e0ce405e87cd0b8a0dec90b938d263e1f94332823f0bea0cfc10487510e56387c29187350ee204bc23084eb1a160b5c641473583024d4c34b45c5823609ac9c787cd269209c419c828b040207c43ca80b50e6a0e0403d807d031606740e784bb009604ac2cc85a50d96171239ac0bd023607c4145836f06f21cd42fa91c50f951e5608d826b271e1f3414581f102fe02fc25d850b030a06043ca8381244a36e434b479585160dbc1bc87370f951dc60ec82c102d11d6e3cc82a70af11d1e0f281a08cc7166c8b4460d8ea61cac54487be8a170cfc25d425d809a1efa104c75303a106160e1818483b302dc05a81ce830b11ec2d184ba8237046c0c286610cee18320c2c11b03b2142c12e8209059a0b2c05e81c3220e06140dc42098236076402782088a17046c0ec8b21037108260dc92290549061610c82170b3201a4003823d0599011e023823c8237046c0f68bc70412046c04a80bd0d0a07640c2828b05e6017c08d8095017a076404e811d0ee20b4208dc28b0cc6142c05e8685023646fc0ec81848a172f8c2f291070a160d4c0f387510701198e08d8209a37e076414592a104ba4604914866322ae082469d81e704321b862cc80c28cc71b842bcc9b11c190826104838106b6085c242c0070dd908d600183ce84130dec10b821900123b3a08dc1d905160bcc08d8209246a142c05e8685046a1d1c242450ba20e0ccc3db84b889170e24307420982360a2c04e81f1178602f4168860f2551046e0ec820902360b1c3428184890b076412e86ed0f99046e2bc820900be046a104c28b0af234ec179805f00da076415b80b306de02740f8928b16420b449a290b7039e24643bd80690cc60dec214863325261f345e08ac1178a2cc43c2864503ae08245de850b090a122c98f812e8af30a2c0ec82c3058a455c3428795246a15e401b87cd04b915e68bf85790eb51e56161828b05e607640f8875b0ee34c7c320475b86f2062c34a81cf0b465072399c5710ada12bc399411d856e02cc0c5807d02391b86153879924524602337c2170432001c3b846658fca040a320c33f047918360778b248a47148c25484a721de0a8480545238dc211163d791328873129c24c42e3893212ac938429b8e620eba13ec5ab050908be32084d109be141a0ecd2a10f6a09f40ec82e315b2200431081e7242e09bc05e822f059e10e414d865910610a6e05e82cf013e0adc0598797088a10ac3cd8a47053510e605e82cf013e0a2c01a9231032e18345238eb1051e39ca171c09d25461d6c8a442a58f2a0a3c3cc41d984fa1ed415b80b305162004137823103b24d1c0df81c3059e01a40a98429054a48fc1c041d9817a076416742a5856e02cc05e8663001f003c0a9427d8f6a09f41458379007a1f0c8df8665238609bc3be8469054909f6332826f0cca1ed401e8ad9051620ac40882e30bae459c0048b0b25da0b148e182b701660a2c4118a4703a210e413e838108d245143aa88c685c71ed456c86651056204411891c3007a0b8c33781ed02925034291466fa386208c5238afb24d2148e62c877c85c71ed456c86651056204416291c3007a0a2c8e892ed0b364914416801901aa03643ba828506f620c457d929924d2148c17182a710510b8e145836f1c36387470b874116ee0b8c3378a5b15624cf45574831948e208a415c2c5105520b692280190bb120ae8df803516e120a63cc877c8ccb0a2c19d80bd0f6a097c168809f16162d5c19c8df9007a1bb43be866510151f162d187c4904738241538eb08f871f0c918480d81ba1242400c25f067602f416646ed83060f421ebce371c560f5c71646eb8dda1bac1d747b584e21ed48c0467588d2451433a47fb8ea207423dac26b04620cec05e8ad9051635e43da818b06f21fec0dc47fd89be139c0e78359070205a492885590a3d1b6e37f81070db51fee1c482c30bb21a540e785ab08a11ed63da80848fd70b0c234914505b11fa65788083025e0b023f3c63903a11f463fe93de81cb11fc07247cd915e0a843cc47b584d608bc116823105164d248df80bd1af24a8c2ec87cd23221ed23e6c1f1013a0adc059837908861a543e2c5ab0de11ed6135822f237e02740f89349017a4a8c1458d79161609c42ec833923ca08b411882210f8a1f943da8b330de213ac36747cb96aa33146608f4f19711ed62ed87b50702163c93747c588c24792367c6cd0d9e0dec3e1c59b0d291eee45680c48f6b0adc059827d06b20ebc0e78b2f025d1b6e36d8efd054e3e223d7c4ab0952439a3cec019025d17160e785050b8a04bc06e84d08f371e6c54a82e319b11e6e1748cf505c62a823bfc359039d1df6a178cc088e711cc9f346ff8dfe0b8c57a47798e12074214ecd750b3647da145c779053a0a2c91a877c8ef30a7414592350ef10a2e3bf828b0ef91dfe3bc828b853a48c42cd879b1aea0a2c3bf479b853a48c403480351af21e6c041411d823a09ea3cdc29d246201a45ab825f07151d7607a875c833f078c0cf47999dee3b141eb8ed28f2b39dc73c83d71d011e4e21c87128f0301e403b8a54854b013c405428b85160a94741477f9d6e0a3c73a477d9d6e0a9c7054779854a3aca3b8c59904791d9e2fa88fa8ecb01841fb80870b4647cc0e781250975)))) (q (q (ReplayFast.packedGroup 6 0x160424084af1dca0a9c9008b751ee516062b888c6878701a4150861b24610a8697682a100d2148c14583c30cca3c7405e91c304c60b4404f8b0b0816176456c82d501d221742c082850b3a0de437884eb0db5199603482a115ee470a1e1c2a100d2148c14580bd2386098c16682f3081635e42ec8ad901d20b543328dd110ba160434a859d0b9e0de41bd86f109d61bfc3cd83c28ccb098401a86ca8ba70d4c17c85ab0d290a8607480690ba6099416a8469228a0a822e9d2ed0ba6199416a80e90ec6148c56c8a468d970fac16646658ba603a4133828b0cca0de40424665817a148c16a80e900d221743f58695059d174e05e852305aa03a403485d304c24744168865915b21ebc418452385aa03a43ca42d585aa11e60748c3e886b4b3409242d5a5da10d48c0806904c22bdc30e91c30a0e296421a882301d22a2c16a8232886b1e7414587b702490e7e0a28266824b0214074c125237e04940748069051607c495480b915ee1c1c04c8f1d044a1762074c069073e03a4313439f873e03a4311439f873e01a409280e90516030434092a9075a0aec1478f1c873f02f409280e900d21ef40f883ad106a3c7216cc0bd0d0d049603480e9024a025431380e90c46049404a80e900d205a43de8522824b0494954806901d20a2c38880bd1af2027405e834105a24a8c18c85d882af07940c5807d08f2055a092d2a900d21c4409242d780be2f6c2ec412581d204943138068832349ec9a84125a55201a43888191255203a4034828b073e0b5c03d818b00fa0764092834085af064407480691656117c28380b5016e4aa4145931f25ca0d040968a9b179a073a0c8d2a900d21a1c38880bc82d3174c8fb40e9a55203a40c8806881d305a414580e903ab065c33241b98f121bf2074c0e900d24aa40c8c265230103a6074816986724aa2074d349017a01a414592a904c60cbc5ab8191037205a490b807b033a062c03e935301d210cc0ec898d282a04ac06282d905ae31e46328c6b0c8a075216ccc75194a333c0d58ce082d306e40c89349017a01a4954826316ae0cbc145826503e24c7c3f2875b1c3e1b2c275812f05820b641bd88810d6e0d240b481d885b301a40c8934903724aa405e826316ae0994145832f0eb6387c36587e50d924afc0f8838104ea07ec3e182d9086a0b5c42247c389d602d42c780f309a110d616c9415086a333a365caf505ae31b45ef8ade8b9317242e6885720411ade2e787510b0109d62e784ff0d9506e60dc819108c106e69a492a900d2099405e826316ae06440dc869705b106e63ad806883234d2405e806925520a2c0dc819d26c64afc03e818b00f6485c343850703b204ac13a819083734d2405e895300d24d2495480bd0d6e098c5ab937b04ca06e235bc06925524d2405e828b0a0e1424227c6190c260cbc0f88687016a1f943fc86c90d6e0a6c0fd8775089d1ede1bc937b03711ed617a80e48f5f35ec91882668f3b01a43cbc61924611dfe1d786f107620a6c1c040cd83b200cc066475b90ba35d214dc1d103a7074c14d46b785e6017c3fe81d085433b941508e4e889f47d431f844e8c1b1dfc0de444380f6110a23fc47f08590a3e31d828e83f71cdc80e4191a64614220a9c22f03a1046e0c987e881cb0b04043406981ca07ec2a7811b0d6e1834342806902a60cec10c4153884e054c350821922ce09bc0038be3035106260c881888d6f039434281b902362f6c8c0460d871e03921edc0110f390d760c582c1018e001c04142e1800e1c0a147c35b05010a362be8490851304ac28341fb81ca046c14581fb0d0a01a410c8289069a211c108c1f104210a26072868500d2086408d8bdb037107ee0728685269202f2072c11b0f2a0a2c0fd80e503ce046c1bc834d037a0a24153828f1c090a2614581fb01ca079c08d8379069a06f40728e1b051a3a0a0fdc11b0f2a046c14481fb01ca030419786e083f7046c0fd8794854b09fc14080090b36459a144c3db05c250d20fdc0e503e23f3c1a6811b05161adc1bd81bd03f60d7478e41fb81ca07c408d834d05161adc1bd81bd03f600f405c809b0c1a1bb415282888d6f03940f88fcf0d6e0d748c046b785160e0407281f10172026404d80c1023607ec01e846105121d6c37687370d6e1e8a370d1c308c106268e881890dc11e568f594088f270cec3c9473589fe48e21aec11b1912039401e82190b32030c3ad4289823650520fdc1f101723f3c13581850525039608d80e503f6297c19792f283f703940fd8b3f246907ee072811b05161df40fd828906f201ec03e818b033a09fc09281d926a60b6448e8c88851303943be811b0f2a07c4072877d03f61f9408d8c8905124c7c5e180bd05160d7439a4289851202fc01b842c83f702cc0fd82d712ad1e566d183da86bb1d9c11d831703a20b040ec835d0d462e623bec32f04e10396072811b1b524a4c2cd85239aea06e2072c523006a0a2c07293f507d6021404181e7058248c43be8599054a1394397c00307a503961458523006a4de491a81f1023648c42cc84bb04de0ce407281d90b3635d4a0682a528290396918859d246a4d2401a937903e207fc17a80bf058210b40438379033a065c17c935301c9148e291811b14be09c439781b88a47046c2918c890f9a294439ac91907b51716025823687b72e4416b8bac8513) (ReplayFast.packedGroup 6 0x1b6499d4375803610b2171cea7083e3ac216fc75f0a1a15a213dc27b1c22101470d427b883e101c76d4273a4e20b8c9448498840751542b6415781ba1772074c7870e2e162a00ed2a902ae0ce400e815704c64a8407481570676080c00e826304be1df422f8c03009e4d7c3428b51077e09cc4424211887a0aea074c01d03e20844074825f04c61df48f1817f052e1a22108c17f009503a60f89211003a080410887670cee198404e92bb0c1e03a2108d2b925ca0e8419f401d8422007410183e28423055c197821102ae1874309820303e20b7c22f80c1257e09ec60142df8422055c30e85f9064a080c16f8433181a2b2c06281df27e229b216fc21102ae18743098203180607c4347827b85b2156a108c20302ae09ac01e921103e2300c3428b510cbe22140248211017105e61ba82de82af00741018b7c82732b2ca308c0c803b007495440538216391200ec05302ae00740f5824102f217b48bd83d5063249ec59587bd0b9e09ec34081d1027219dc04e857f137e017c35341398bda07ac972809b009649ac38c931f02722e5a13dc1eb02fe09ea1eac05302ae00740f5824115e620e40038011013619dc935808707aa49ea0bcc01d179605e2111ce4f0486399a0bcd28b02ae080c111845f02f1088e029824102ae1ef406082030d1e4774343804507f5014e00e8bcb0482188c0298241003a07ac2e282371f9e001c9bc921080a700745e5824112321a2c3428203008a1ddc2199229251612146158bef182a088c0299029080a409a122c66112f1042e0858245049e397a1abc43d0b7d05e66068b3d17d2300c062817917fd0be61ab82f882af025400e4139800e012c09c93790ebd04a6025823a803b080c1ef865f008a007422f81f30182113c2ad8c02803b0f7c330865f0b4e09042d78681003a484491a8919025225f200ec3df0b5e1a040ab86610cbe19742d382411f9e07c406180b901362dcc4be8919245200722d7c3df040601142d743df8d0a055c2d382410d0e117c908862307be198c2f692e5025304a498f46638a0e1bbc54d812d03a20d5c3e081d887bf1a1434382410b4e07c40ab87bd08be0d3405c83df01362dcc92b801c87bf09041ef85248c7f01ec03e80228c670ffc75d401d803a1efa2eac3570b3d055e5e185a6825307941008011013604a40ab80b8890b48a410b8485110916be59e8e908b4f09045db92a90e22090431185af04062d442d345af8402135411c45a783e2090410185a7123248a491a80b909aa01244428c028b4f080c4b143dd84462ffa1eac5990b360f74a0e83d50509160627f937e8a4f1cac0e845258a0e1bbc1394149829214443e34523867e08e20a7c14f174112be4618ba08923214c39741c5838a21f2241c02f1df911e62928527095e1242222c4a70889113e01b941726c5007600e85068513086410b85990b4d080e144820308f109ee13d92b8873301a4227437d8c760a0218ec3af0dd60ff418e41058732041214ec63b03a10a260608203853a2f0c1448203246a0df4950868509032f6c21a437d86fa0a72108c21113890b5692b8211905e030a101c2890406086410b8599000e08f49458baf05a9080e1498203042111a62ea916884230a9c1a692a104221a12101c289053a080c26a82a7090211a20a7cba7173a2e445d5814f1745120658583dd051d11a634085be85af000c39281ce8597198c141417b851e060c0bd835901850a7614482d7246a0b5416582d7051211a4950829c88d30b2c144834d0c461a14108921085970b2c16b43b1902e01a440d8f2485af10d4234935f07620a2431182d7242111a61d8843505121ef43118d74889f11a4844443580d2243a1e1c5e90de10ec61448293076218dc3de868487630a4c144862303e220d20bdc28104fe168c0bd428985124842153c069116e3f9c79982ad20f90a269a492ed09021a2c22782a70786120422f803526f207fc0ec83b114fe4aa4918859d065e10d403d828887630f0c227803509024de49af803d016e117c41b806d06de01a41d8868523ba1ddc3418633033a22143dd87d30a4d12061e18797089f113c345844f04d60f0c22f8271054e19dc2838481263e1a1419781a88903080403d818b00fa04ac0ec444f889e0f0c23cc68f00d21146343865d23ba0fea227d2a90c2618641e182a708be1a0495f85070a1211e413a844f033a065c228444f889e0e0223cc5090a0e01a490b87f907b22cbc1d7863f23ea156414a80691d32106c234c069104911460c584d109c2076221ac7e510790f0e15382d580d2480a165caf725510a9e153928b0cc24aa41318684854f4aa419782a717b635d416b937b0d0e168c2d5835908a20762153c1f1054e1a141a682b2854f4aa419781f100d60a3c10180690c32184c4e6834d1f9e02e44a981bd08f60de41bd85ab0efe4ba42b68adb16ea16ba129c5c704a50a8679780cf20d90a2e0e6917b05a104960338c2881d31764004801100322bcc241406980d20494074810d230103a607480690e2210d2074c069024a189c23c80e928a6049603482a10e220b54074828b024a470c33a412585421884092428b8786470c01e80690542148c30d8261268e070c1458d9d26050a2e03482a10e16148c13080e905aa4514234854f0c364d1c0e182d108521ddc3bd82cb0c420a2c1a9837b0d5a)) (q (ReplayFast.packedGroup 6 0x3c60df80f088b3116427a45d58eee175238bcc5d18a614f45a046ffa10a3e6c01790688dfb304c59b8549181913a60349263181d02a60548e1681a7034c27446fb80ea29ea163c2c708f5037e06f82f68df314b42a38b5a8def426c7cd84a321491bae25a88d882af138426f81568563421c7ce90a9056241aa272cd0b0c0e3432220c4e50a0d0e8630283a086d7141c3e9844081432a9c05083ce82df05bc1b5873105f5063e27592f68047063c01146df867a0ce431346b9865e12ec13546a38ed61f62346c32f0e350c2619783088cc71e2c37c45338a66341c29d8b648a6714cc2a68b668c53163c13945ef84a23922081cb5708c90356081868d01a603540ec433584d60cd49c745b7a7921d1a116c22d04d5167e2b68e948a834ffc748451b885a49aa26accc108a62a42250c0090c51118e5ac853b19a911263958bd488832cd4290442b8c0e19e2209c15d0a410f6631c91dc879b10ac92e437d831e1c021b6c239067e1cb411c82370b8a0cfc00880130d450d869138ec508423832186c0c5181a2ffc1868aca835b18ec1b085b703590da60f0854080cb073c146806500990d463c5920d0f161bda181c64b0d710be66ba849c85c70f643ac4053a58e014a031c0630bdd0ae6224844d15010a965be80c506522ffa14ec47b0c190a1e06b859e82a710840a9427f879a0f3c2d193be84df1e0453b42498826447c2508fbc846700742a7875c81eb03d43ab422789be146a10ec58f0905014e8e18052830f12fc37540cf803a5192029c053019e0e4c0e1918b04de007434d40cf80a6033c9af8713003a153c26a86850cba0da4007839303ce15c4042848282cb003c200413b8ea204ea007c01d0a9e197432f800e8237021404180110235014e067844100a5049e00e854f0d32167a029c0cf0c3a0e4c0f386170c2200742a7870500a6049c530814b0d021a641138bb1173e2eac1438b2c8297011434341278432042a029c0cf0c3a014c331839303ce0e343858617024e1a042df82f90296397474283031739052e085821d0295049e30e868711ba27141a88165000e16d427687e323f6042c5d24053819e0e4c0f3838d0c2e184400e854f0e0a014c3408699044e0e02029c0cf0c3a007402981271d59014e02992351479052e0a5824882cb13741a8414b9d363a140a58e2282a7107c76040cf830e033c13782e2819f09fc1be8393038206fc1338d7b071a47449668a830c26061c00e85090a0e296414e9167151608cc003800b02ca10bc0228153054a0db415c841f019e01d4731830316710ae670182b91c0910be74583d59c0e107c74c436d9cd60ae4741427f80d20df41338d7b0c2609fc00e9167000e0f520a9c01d0a9e0a6c1bd877504ea054c1b643d588c60f4446e416585f61b243558681138a1b7a0a9c06b051e05940a9437d830e0b8e2838a59085d09fe0c3827f04de0dca13fc48504fe35ec133801d0a9e14242839167000e0e4c34381c1084e27141ea429d803a4bca13fc373030d080e14e8694830f0e4c0f3801d010a0b8c7044165830e15b4399816504fd061e399837d0405008e07c81870006008a32dc0c517462e445d58a610f16196a35fc6bf0d8e0eba375c4ff14c5092674582491cc5093e1278e4e8dbb001c1e94127824e2de453446dba706083a368c60918bd01e670380051d2501de03c807714ad1b2e19f81288643013c19045f381be0bea288c19700361442242c01d08c50a1e661848482af055c0e7410b850e014c085929c8913102c1d7432194b20f3424485f306411ab600e80848d532dbc72046a78bda2d2a347ce991c820ab47034135a60204d233bc04b25c919d6972801316390dce5d0837315d119965be837315950c9e5658b7d064e2ffa331cc9915d20c9c5d0463581be0bf220bc63507a50d2e463834b082e439c20c8f5e86ab0c4c1aa81ce8c6b48940c140b380d202ca2d7c1930316073a24cc599254d10be06285af018a2e741958abe87c70bf4217859e816702cc49a82db130d09ce139849909520f8a2d7c32d0b5d06960d28b368c5b2e0461b86071869188e6d085ab168d055e28e815681bf037c368460b818a182c5d086071981182e30588908a6b0b0c5d644db8c1e0fe2241c4831e6a14d484244838906106c20e8f408907428c20f8f3c802f120c00b44a79f92129c26d460f8c6a1f9a0ddc1bb27b60b22220c6e7088116be1948ae4805300c401444a79f92209c25391308907120c90f8f408b4f059c61191550ad9120e202840d1e6904160e88b57176500ae0158482805300a40168f0080ab1a4c06480550c6204122bfc06917de358c5c0455b88520b4226dd0ed09524392220c33309b50a7e14f86fa852b01a414a40ab888202aa28ac06910950b0e323862c830b01a48b0411d80f60472070c2c3030900be01780e08a1b01a440e414b8956052a21fc06916a107f621f81fc893b01a440742e780d20b9a176c06905d90be635482f8890b076c91e4163813e058a23ec93b0a9d117e28a84b70b360fe400c859d0925015e1cd8056833306644c6444f8a8e1b72022c069008910e67f49089055a3cd2203c41b212d067e00d842b033d06460c8862487c7127421c90e287c30f8c7a083e11e710f8e1f19081083e42621f1c419082642221efc01104750f5623e86de877f4afc01e82708743) (q (ReplayFast.packedGroup 6 0x104066807b00fa02cc00d814c81670104066819d031603dc07e80b301d601ec03e81eb003a19640a688530b6608a44b9880d0e1609cc4de40f78166007436f40cd803a02cc976862704521c440209149069a026404d83cc816702cc02080fd03d6047c066813f01f603dc1af811c827f010492e81490b525032066c11f0166010407e81eb019a03ec07b813f033e04762ff80ba819b033408f80b3023a48d40f5801d012a478c453804f0b4624646ba8514823b047400d8041019a047c059817103d6229c9ce8334823b07ac02080cd023e050c05980fd026200740c585af023a08d4061809509e613742cc85a301fe1a5c9188d7503021e5c198862c823f02cc02080fd03d6033403e811f0616053e07b835e823f051407e811f0e1e1b3490b8040823f025408f8041019a0ce405980fd084a202c03e801b01fa07ac098801d017e478c65d842d0afe1f8c071860b0561047e02080cd067202cc07e8425101600740ce811d0afe274c65d40cd818202ce05980b5008203f40f5814f019a02cc05a804100f601f40f58195029a499c2d48490819b02cc05a804101fa07ac0a780cd016620dc0ca80fd01661094020807b00fa007408f81c50f7605320cac0cd008203f40a0c70f1a05033606680b30082047c05a807b00fa03f40f592350282053e288849e828309340a640cd828602cc02080b5032a051400e80cd09fa1182066c041016603f42128339003a485c0a740b380820d8c07d80f701fa02cc33885a10a3502ce1b180b306c6050406643758eee1d621b1c041003a3f3c2db435f8a22067a185c659253d067e24f8d3306e902ce02080f701f600748a48fcf0a36026404d819f0166066c2414149808207ac0a4411f80820c2c1388431007203dc066835f023e18fa066c04101ee03ec066835f8f8a1f0a082c09905060b1c2d185ab0de20412198c09d066909ee13d8762858317bc745427da4ee06e20a7c14f0c16129a0a7c627029e336466e86431ded057e07583b50e3e09aa0a7ca97134e1392032c67f2341010604a92a900ca07ac0a18041006a0392020d2ed003a189c020817f03d6478c97683310b8a053c48c8b7c829f07ac020817f23c6050c976806501ca00dc0a783310b8a246403484ae829f4bb400e862680834bb40329235003a4bb43138065016a050c0f58331058201043ca9221263e2df448c87670eba46f2020c06502860764198801d25da189c05a814501fa07ac034879509e6163c212931f079e221402089190ece46f40af814e80832ee4598854d13a6010454741cb818a303460583cb166d019603284fd0f3501963cd91c30f3613cc060858f003a4bb4313814503d602e404e834d1f9e03f400e81cb007a085c10c800b18c201943df41cb803a04c407e81eb0172026c04e81cb06be246413e806b0f7d09f600e82930c5a09f21afc1eb017202747e783050b8909f65c08b8516521f04a0341cb879e0edc9c283b5001616642cd8c61051a08ec23d891905261e020ccc2e91825053e0e58363040504962e491fe824330b43238d0a81ff1664238406780ce0d7c13e863481a330946168c15185e034461840fd8f6e048491a80ff0f6e01f407e807b024207fc19c814c824303fc3db807b00fa03f400e8121029a0c2c0cc824c824303fc8a9801d09f60ce43138143029e1edc07f84f903d613bc0c5811d03b208d440586970afe3a4207fc12502421edc0f580ff060a049237cc9c51109049609292968aab155437c4125824a4aa23c4c0691d3103fe07f80e4824b04940f587b709de072411a84f9016a02740a7801d06721b7c91a85c5101624643c441258f6e049402e81468da31d4424c412583d613bc0a3814309f61b4409282b30b4616ac37885d88da30ce43db9235003a13ec31386d1000e46f448c85148da3021c3db462d97ce18b44c986d08f132e545988bc1177e1e245c047c583fe146a3e1c26b0402146a3e0c7c121d6107489747c18842107c87247bb8166251a3dbc4f90f3506ae6018c0518122ffc0d58be8849b0804126893c8f5f1154601414fa55205140a746f996c6151c678429b8df20a6a0a7c03d0f5e030401b817f03d6478c05f84b1028613ec00e814f0482189c48c82010b8a2a64216414f8f5e07ac27791e309f20cc419c814e8f5f13e43ca479d9f9e46fc2e2479b803a27223c0cbe714ea1e023cbd123224a447480a8fbb12de41723cac01d08c11e2632b850c8a2b182c28a8b7c8f03440487c8fb11156403238bd3350e2d1dfe618853918710a6e5ae853b19c900be84490ab20da00bc7cf415982b2451c3e284da850f0a6c143449581e6517c24a477d881e4222319c6331d891dc67ba8fbd02e643122f7c5ef1d851d96752841b1d45087e762821f1d751d8e7628ebb081a38323aec15f0bb11d6e6028be918162fdc60046a98d523a2a1bec08500660df23a3c0c5159630349f38bfe82f3304c6068b3702f2300204bc091012e29e2399c05b01451bfe37f90a48e6307ec18a91c48e5f3a44127c24f1d591c96330897c8aab15142aa40a99dc202a474a40d382124dd4069471b8e36335c2a58cf08e3714fc2a28cdc887301a421c436980d20da22adc47d0ab518de1bd93d481c3072407042c78c6e0b1a1c1c54f003a2822103c383040d0b562f582d48e3308043b244f5816e1dc224fc033093d) (ReplayFast.packedGroup 6 0xe4201dc455011100e601c804100663f3c08393af007600cc00484b504b900e690b810100724d2436680208073007401c80330076022c04380f70c4e246207bcfcf03e202e48df81290b462dcc13d4087811600cc01c803b010e07c405c800b000e454c0cd81090ece03dc3df4109803a485c29a8041068207c41a691bf064a0dbc1bc813f07c60a4c1918b8d171e1b4c1ca408b806600e40f8833322aa1e7409f82930a622df2043c0330202007401c91490116030421991bf242e07c4043833322aa04fc1498c1917e631245c28c450f0a190c15a40878082021c01c803b237e07c4020801d220a0de409f829317e62e1462282db0905007e006801f021100ae5f483dd16f900a6014802a83030984029417f8b1e12149e4417180f62db20b0ca751d19057e77480051c2d055e18c8238829f012c3b3413f869a02e404e81bc823f026c28b40d5a05a09dc829407d832e0352028d3490043014403e8fcf069a07c40e7809900421e6c8b6801d10ba0fdc3d1407d80a21e6c03e9220823b157c3af407d804201f401c91670b3601441a68fcf03e2073c5b98567008244143df407d84d60884028834d1f9e07c4197811f039d01ee2a8853916cd0146908802100820752010d211004201441a68265003a07c49a4832f237e02e43cd885d053a0a4c00e885d16e6026c3d180c10866057c27581aa80a300841318265064a00749a4832f10ba014490b837b0d2a3d4403d801d10ba1a541b7806d008214241a48435039501ee00e8b4d06f6217434a92170fca4afc8ee82ef00f626ec2de8529086a05343ad407b8b1e49bc293818f092618a421a8c0680a300749a4885d00a21e548e691e508f61a5c0c08c1318063b9c77287410239014600e934910ba01448e689bb240e11ec0ce82ef07021f9436481fb0ade13ac21a814d0355014600e934910ba47745a6898d03e202d421982d5257e163c09f807d00f64d1402881ab00d2257209fc58f07021f9441f818f092618a4603846300d23a52072c887083641fa050c76f14d9008605080c101ca485c010412b90d245a2010c0e503ca0e44072819d01423fd4010812b0d1a04fa095c0e500fa008413582010142079405f817f00963fd4197814f06f21c0c0959225078245aa072d211269203920a7c17f03e2479435c40e5865e028417a817f004209ac07281f106f6479435c81bd0a1617d43a9872b02ae09ac1108041003a1a5c0a7415782fe07cc4dd9207052e0822072c0e52421053661d8c0e81cb0cbc1b780a100420e040f891e504d605fc346850b0e6e0bd400e80e5006e202c3e54149851e0acc0e8413f803a202c2f18ee51d8a103c77940cd80d2033207ec57b09d60e72033c31300ce073a050c1f1072203f4010826b03e21a344e580f30bee50340508a6b09c6076207ec32f03e24d1c010826b044203f405c811f81c20a4c0a480c481fb07c41c880b5065e07c49a3802104d610cc120814d01fa047c010832f03e24d1c1358221048201043a38069027e125c4e987e30a0606740ab931f0611053e3a3829b052903f6110812b252603f20a6c32f03e24d1c010826b048205343ca822101fb03140a4806901f9053600e8461006e4de40ec80f3004209ac118832f03e24d1c21291690b3a088402084eb07b61bc40e88863018a10d40a4c041003a2ffc6078acb150a300a07ec88501f904fe44286a8825716642ed90110975047e94980370b324de425d40fd81661aa207dc4091c9903ce3bb82f325450336020801d182a30dc6198acf08e630d2028c07b088604ac02840b38b1e274a010c0212421021e9108508804302cc01a81ff008236a40438021019a13440f8934726a611fc05f40cd8042021c02081f1268e4d4c2844021810e008405992310b3a36a401a825f03fe010400e8433016a02dc06684d101ba0cbc2f9937901e607640b5807b268a04ac1f780fb110a178c01740fb80d206aa079d31f0f520392066c0b3016e021c918859d0b3236a401a81ff268e02dc05a80410a0a4de40ec80c301f604ac139807b15da033403488851975021e01080b32462167401a819d070207c419787b5008202d42f9931f0fca0394043812f00be07ec2b784eb0ad900860598da9006a0084937868301fa134408f80b5016e037490b837b0a4e13d427080f281fb02cc01a80fd023f0bd4082c1f1242e039207ec0b3016e02d401092310b3a166c6d48035008200749bc91dd03b21fc416b80fb04e6485c57680cd00d222142998121214503ee270880c804302cc01a819d0ea600842af808700b647340598035010e097c6d993792462166c6d48041003a076419783db09ce074432780450cce22146018b55003a03ec0eb8cc118d2095c65f40fb80820074582850d1605008601082f5016600d40ce81f101c900863a980b3006a067421192310b3a02dc07293790fca163c2b4802109c211e2059c0b324421e6a059c0b31f9e03ec0b0879a81f700f40f880b9237e0cbc9a380b304be03f407d84d123821e6c2758099070204140fd83f50f450476020801d018a303c6068bff07422b2a07ec1f1017202641a483f50f461e6a07dc0c1003a4f2207bc60f16e502ce9a480b2819b30b4a2183d6816703047e792330082141428481f3017202642c787a304ba2d3c1698487044d010602080fd03d6033403e814f01ee))))) (q (q (q (ReplayFast.packedGroup 6 0x27420acc69d213e42ac5a987e310d5000e0f184f302b208d490b85570006455420b4159846a13cc2ab8aa909fa056c182815882b708d427992170aae056c20b8007282e06343d1423589e6078c13f81c9046909fe0f182d709e6485c0ad815d082e13e400383b704fe1efc02085ac85770aec3de42f9864a4b32177c39125b64de4171c04b0c810a7e00e80510c4d05d60ba8e3880c7018c58541fd8e56102a0cacb8717162e0c0fe8b8c824303145388c03181e2ffc0aa8aca80df1c3c19d871106660dec27b84fd242e041c27887570246112403781212346388a090c10715ea210c0348e9b05c62bb40ca86091d2d01be083806f1c46210c090862905c648a4212829e85c712a437b406f80d201bc61680d10a6e30c216ec1dd01610b6e3e4855a85ab002416942c7a0fa3ccc20f9076855701a47f782ab214d0ad617c82a683a71dd40e941d783ae1a5a050c7f30c0a1154050409f89322c5a045c66123162dec04f808a80cb13b403241a588fa19841ab4059854e01640d2412182423a64687864b1859048615a81211c0e1e6c5528075242e2d9215ad2df056a381c2108e98856b10941688e8a824310947458121056a0b1c168c41b1d310b1e74a855d01090ad66848d070a5a3a5490b8568824300740908e9885630acc168860c855b00ac1a0424b8562092c20f924284970ab448c8241056a092c9148e62856b246412092291d850ac6156891904820ac412592351c050ac648c8241246a3862156c241123248a474582ad006a0f52156c241042e246214dc6910946032c9e3429780ee1bec59b428f8e1a0eaa142c069013a10d403580b51d323a441ff8e8e8503121423542778db2198a139c74f067d05d670d81751de50996340827484c70e1489e425d8eca3a7212bc66d214909560d8887323d21f3a126cec90ffd09261b08ef31d82107c70b4231a3861422114c45f096e45ac004800b0c4504ae76c840d155a386201fd3970452171c0fb8ed9081a1014204862f073643947bd8037046210948b884970962130c44a8fc3225244c4016886f044e1a443eb83ed0faa21443c78477007e134c1e4812b21f508c603490a084533b6420284090452439401e901a845308a476c84051d8508a676c840d080a4e5c8b28e28844f170c34884a30d7a215442887e111360c0c43742238ef61d22014c3a70051082616e80910a1d081e1a38206840319d441c41fb844e0a320c3c70b030d07ce20f8248835b1ddc0d641eda442169a0a1c6c30ead048e395864880572f2c976802b0d0a09140a18919087e3044914865f0246085c00383d3110a3a6c3458095009213e4256869c82874b1c0a1802b26be4a84976929703da07ec27c81f3245210940a4829316f907ce01581fb0d16163c963814300564a8494b81ed003a10fc0f9848283f700ac06741f386ba0212091c02b09e6033a015d297258e07b457b802b02461a1c8db84810526050c1594123812a4bb49638af700561ef40f68681024607960f284348247007409181eba2aa0212091c681258e4a5c57b809525da2cac01587bd179607b414981e506b607441e18123053a03bc024402b812a03145e58bff003a29c49768b7d18060ddc60680ef10721a6c0158e5c83cb0a04142828b00c5075e00e8aa2839b12f49a9414581621eac2974141898e05140a08106808f073418f804683ab41d4839840320dd072e0428197832e454a0dec0690dd23cf415690a28357300c6028a7117fe303c4d78c08834f00dc9fe419f8a5a14e45f2419b80a209c2044c0c5181a0224604419590b22cb20abc775067e055a0c4c03d01ed06062e793a082f71c441c6413f8dce1c4a094c255025104b60ba8b368187064c061412980d2369207cc5cf0e1612fc07c8a62822f196c5d483e71745042600d86150c360b8a080c58927ed03e63a784ff091103de132818081e300742a7843d14fd03962e386da81a7174493d40bb876a0edc2cc86dc805f00bc07286fe81331d5c04c87290e4e11ba04cc74d0ead022e58582c703a10226565878b0112303c04587af2365022e0448c0f0f5e022460786f30cca2b2c1958bff15b22fa419293f710ee1e9c04592a914e1022e0ef82dd1b9902263c58acb0de6045c601801d14e2160c2ba8acb08ae4d343e884d702720c943328ad9259a2fa459b838701224d3a011c0c51596303c6018be9004629c2043c2231d2101262428460807706dc3cf4039865a3962011c0910cae0b7422c401f81e61e7200acba103e2010400a84c1266e0e4200ac01526a607c402080871f9e00548b880410072007c0d38099009a1e8a00fc4b526e900560f88041002a021c00f87090e220ccc01c80e703e20c9402091bf034e07241c8802309da034c083817b03120a4c01d402383e2039c0208501046a131444280690075007e00a80390082141c28483410dd604b400f91bf14a22a6c102808927d9007e02080b501e2076200ac041003a479400a86270a0e1424262880b0882294401c81f100820d0454d820501ae4fb4216849b0175005601c81f100821c4400f84c509da202c1e78015002616d405d80110045007e3848711066600e407381f1064a01049cc85010942007c08383f101a600ec02480690b3219c4461403b8082007455e8b8b16fe2e2408a803a8113010401c81f101f210b405c808780fa) (ReplayFast.packedGroup 6 0x3249d8853b04d1019600c82410066028c1a187db1112173400080050c3a184c06c806504ca1a1a06cc61d0d0208c2051c261000a07ec07b8e53083600ca018c031000a086c0294065803a153c3348064806307ec0188e9480cb1cec0d7862b0c9900c616880328033001400c81fb00d209fa00cc00501ee07ec01980010c2600742a78681035e00640348295214618f42029090800307ec00080691d2a0004019801980d20b42000c00501ee00cc00080190836395a00cc00501ee00040fd8e5280034bb401982410686000406b841b0fae21440fd80050c3a0064268850509a638d477a85631dd1006600080330822106c0fd8ee10066090406c83430002035c20d8669080a1f5c404803103ee001407b8125072e07ec30c861d0c2600742a785f90d0215f41d7862b01ca0064051850700ca38d477a873f0e7a09740a1869307460bc410583250faa23242f081188147137c3078ed6803300742a786130c321a042be83af03f61874284850502be164426f80190026037474a81d10c76028c10d91ec81b300cc30e81fb00020ea424b841b003a153c07a869d1de9035e00281fb04ce0922000c1fb1de60004120803306861f7444587d710a2001477d841d081e38e40ec80d900a6035c1118ee50c32184c00e854f0d020a1a06cc033081e12940fd800501ee1864309801d03b20e7c07180e701b21a0477240e784ce3de2071c67301c64ec429c858481c73d1490c90ac81b300742a784b501b2057a000c24100660d0c3ee888b0fbe1ec40fd8005088a00047798efb1d4a20842a885848003090401983430fba222c3ef87b10fae2144018800501ee04940fd86190c26000407180e722660a6c89540e3803a153c07183c50cba057a073c033048200140fd84451df60624776400181ce07ec00286190c2613441e28065000200cc0fd8ef3080604c2032c6190c2607ec00284d1078a197435580e301ee187400e854f09d6063c22e81d100ca0f0a098c13103f6001430e822f0c1e3b6a000c24100660d0c3ef87b1092e00040fd801d0a9e03d4779855115f205ac27c8554806700140198361000a07ec7604033800a00cc76240d5803a153c334873b0d7e18ac072404d83f609e402682328067001407b821f024a035401981fb048219a4131802d28421f744458ec7041e3b02131c00501ee392210fc01d04b6187413281fb000a087c20a8ec0843f07ec00290d9082a001430e82651d79083e3a091890b2a039206ac00504c500ce00280f7003a083c06a806908720e647ca803307d5083e0fd800501ee40147c290090842099c78940d583f6001407b828d03b2014c0a08ec5024a090410f8dbd041e1f5c3fa80d522f21efa06ac361210a03547af421f806600749fe821e851b00147154267803a072a131c0691d15098600280f71cad07ee130858f0c3a0b6400281fa84c3001430e804905b207ee11883e0831300b4130415f83f60a342ee86a509be1472002d16d0482062426792bf01d6158417f849702be44ec0028e1b1c2a387436b8e00800b00142108eec84c3172c3ef87b10fae214436286bd0a7a46720afd2bf05fe2d242b0815f099d08c616c84508437186430e8aef02860b62102c61d0b010766976801d0396187430c8aef046207648b6861d0c322bbc56884c1090601a4275801d0572013c375830c83b3300c00e81cb04c2060e034868e8287470c024403b85ca116c3c5832d00764c8206dc2ff024502fe14280be816f127491883b080cb0c5418d8266809b0c0c18286a1179a013403281d9016e036c189886480cb1d443aa8305060601044dd80650972098a032c755060626ec020801d060a1d44350820505fa10a40c181430e1e1404190877314b2019419f821b107d060e02085070a121eb40c188a707120c8217ec6c10d8e1422026c2ff0eaa1efc1bd86a1179a1d548ed82fd00320132184c75509050c0e181825b060a1d54350837b2612233400c8309062a136c3df43098612470c14043098eaa0c0c12d834a860b0dec9c043038d420dec17e800b08d10b5e00e854f084d098e28386ef0ff5046608c8262840f046410342c982324d3a161c119118109fe13f90990efa428a13fc27f21021054842427f8822101a126c2c90d9506f60de8695052908a622d842a844f1e34a00816c83d3188404241af8b9e1d12061c18b0185046608c81af02fe08a208cc11905fe353a0f1c5cf04261a7a0aec55702ba07a40d04119823234dc1268d3d03c6109401e81e31ae215dc3358d6d044e3502126d17103c508d6388829e83c7078c6a782299aca106c6b641e382fe06ba08cc1af1ada107c11a8d4f0232078c6b284211ad9078e1148d568233353c0f18d6d1ae2093401e8d5f08ea21543f08421097a13146d381191b2109365a98d5e846b10346b641e383c608d46b6817f083e376a0f1c2351ada3594a0b81e3081a355a0f1c22903c508d66b884a50952353c8b88d3c83c700146af418d849a22c2068c2c3181e192c67a40038006010401584648007000c01584fd25da189a001cdb9000613cc27c80d102b3202c0ad8e2f076d03460ac8069155213cc27c92170efe455418280d082b313f427c921702b20bfc9d683fb23b20f820acc4f309f20564247848d001600642d583b707f20fea0acc02b00062aa427e84f9242e05640adc80b16a6)) (q (ReplayFast.packedGroup 6 0x1c84097404ba442109495f80bb007a09ac0c9818b0096000c01b84eb02361c8411680c6817702ec9108425017613ac9498599245200dc95f8027010a032401683eb27b6092c21a816081771094258939722e24afc04292930b72109424b922902d6485ca32846b228a150406580bb0033067c00c8be08197069c20940c983261c0205dd0131f7240cc88d407b80f614ec0b8407b80f6344a013c0c901b200f472b80271dee094474c402785fe00f406c80c9004e03f40728e570d164e5c06b914503360fa2013c0bb01b2009c25e8b531dd9009e05d80d9004e3bb2064c0dd01d5009e06c803d1cae2d4c262803d092e036417f80270176037493482470191009e06c8e1b05fe03640738b53092e13142698e391df6032c348847710aa1ecc01340e781b23bca05dc4dd096202ea06cc57b01ce12f401e80d91ca5039e1d980d9007a03ea06cc0dd05fe036424b84b1098a12f407280e681db0e240e740e79dbe3b9c01e8ee11c6215040c440e581fa012206cc0d90866073421980d901ba1a2c20a84bd007a0bfc8a2819b005a3a5206ec5d10bd6133c04e800709da4dda06ccb53076e001c1da859907a6137421284191c29035e17f91272242035c24b84b1098a447c0c48fbc81af0ed41db8b530b32001c9c4911e81933bb471c8efb03123bca04ec6250002187a045c1591016056ca0b83b508be1464005859d08f102260f0814480af0244058860323c101367818fa5083e3ef201cc18100021db2016c069005a022c5be402d805a19a48d1802d00d24fbc01c802d0cd201a48df8627246a07145be4039a42200b4022806927de2d5c02092a3013a122c1a0402d80d22df4034802d181e007401c80ef0d3500e601580691596022c062801d00d229c400e869b008a013401c85f90d090136219814a807300ac045804500720dec6118401071a2dec1fe85f506361b94378403980d2304c015808b00d202243c1832d00d2455459b802b0116011409c8c0d0dfa1bbc14c8101007201348e2887510e21acc0db81110226088460587ed10ce0bac907805704b100b60458069008a032459b921701ae007401592cd05f2454c1a0836f06021a1434385f9086603145388c010d36304c56581dd01de1e0c38e8089181a163437281010072336c09e887510e2013435881b10fda20641108259069e00b490540c9819205ac04280c901b2011434280dd00ea022c022810d1c02090c701927b0ba21a1c1b0817f1c2d03760348a7081b303248d140d780d2303a064c069003a303a037c0ed0a86089a00fc1af03c617b4396881e8027004c12587110482092c086810a8027090406b801307120324337801f038e072403786410ef2001c162824501ba13c406c93f5052606aa06ec01f01ae09040098389019201bc3bc82450116010e34b80428193032490b836c81b31e742d7931e80df07240e3877700c60b3a00fc24101ae004c1c482e30b8a007c06c824101ae004c1c485c522ae0374025823d0b320b8c00f87110cde022c07784f1035601bc90b80e3110a4a4c0c140e38bc63a62037c38907021d4c037859281bb090406b801307121714171801f0cde0d6c06e80ef09e210d40d540dd81ae004c1c4824105c6171400f80d981162a8c021c0491d21004e120866f01ae0e4c0e281bf03862bcc41c801301ba03641a982fb255a010a06ec1c523864b349548381034a4514370872e81b320e406c877706b61a9a06cc74b0b7d035e1c6870f071a05ec06b8325072207c48a99221012a022c74d80dd0d0a119c06c40dd8482092c3378a5d048a0dd424e8c1317fe30345658179228a1cfc9f940d7871a1c441c881bf0482092c06b8239046e168c0088013050605ba06bc241049619bc1c881f1037e454c910808b02c6037411e801302de218c364816724b2035c2cf40dd8482092c337839103e2070c8a9922101161b8c2f8833f238a0b3c0d6872d01ae07b474a40d98d12451474840d78e2e3a2472082a9164d032611c85c51732148a01fc03f1ded022e064843f0e2203248e180490295013604591ec808f011c0268ab681ab190407982368193090406492a923861b848a28ee5049e3ab4094810d1dc5032612080c91e2a092a064c0c9048211947aa8389066601143ce80b501aa074407982370b8a062c08f40d58eea055c3b3800705dd03261998241019203540868087107247948d140d58482092c33793fe819301a40a640a38e9e0742032c0010d1501360768ae8808f03b45aa4033800209aa018c01d136e4d241b34029803a0d1411a92a8803315145ee4005803a07a400e85ad003200143878711087e00a401884f703961a1432f866104762214059824b177100c6002801d0e225192014c42509ee0122002c0290062109426184f7000a1c4a018c01d0b5a014c392868500530074578854f0c22185c95f86810b7e1c14029810f0062049c0148047255900c600e854f0eea074c10140298472080418e40198032495c00c89c50d09006600e85ac800b01249ec4001800a03dc00c8183003200040fd80050c3a00a401884828053000400c80d7006607ec00280f70c3a184c120834b04ca00a490b8b3702ea106c20f80d51e3100c605e82048033019405180010062013400c800501b208140198241092e000425983430fae214406b81fb1c7217347798ea51dda) (q (ReplayFast.packedGroup 6 0x17e17c81d4806300742d680450df1007e00e825a803700040b4400d8e22005c00d801f053e4e5400680310e22005c00d801f053e2bdc02a838900be01ac0f581e480d707ac52680690d2a06f4490839880bf00340188069090500c638880170036007c14f862706720cbc090401f8d6e027a00dc001005a008c74580170046000400f802d00363a5200fc02d003a444c217401b805a0b4200bcaf70e2201547aa80230002005c00d82b5024a00b43348e411d323a2c74d8e89277a1d0c3ed88890c9a10143188e8f00d639ba00dc7111eaa0004595802d00461a0400d805501f2017a00bc7111eaa00045958681003a006c57b8055002e173c0a0801f030e07e42ad80310346021200bcf550d020a2c3888001165600b4011801d00aa005c16692ad0d4e07240e18319062209341b280490b1e1d7c241873906fa17ec04240179eaa020c7aa8023000200b400b4083803a1c5203ec14f00f900fe00e803e80fb06ec365406786d236dc0d9852b10e5018e2a1816d04aa161a02dc0851e81014600992a8802f45e400b404f800209c2020c6610cbe0f7c169403f8cc2517a012c02d00d20cec19c8c03018a01a40128a70804302bc565401580020e3a009c013002a48d441b8050802b004c00e8021007e0054071403f8042004c3cd9221237e030457b803d005200fc8ad8c11042e086414480b30246002c2ce824b1772157c0c7403f86120142014c06918050086009879b01822bdc01e8029004215e43cc858f02a500860f880130f36488405c809b15ee07fc1e886ed0b32168c3a882190f260082014c0130f36030401e821d002b00b4022833b0e6a0142009c029002a4d24199801316f9005600a801d169a0a7c95e86b7242100560148015064a00fc027832f04d6088403180670082007402d40678442033400e93e1181d018e0148015007e0c9402780210082142475a84c300bf3a2c1688e94809f00b402f403f803a00fa00ac029003a48840278015007f0904316803e809f007414f86b7051e09d2025c199180d0056025802903e200740608fcf237e163c027802d0c5a00547ce8f3f21420684096404fa44207c4197802104d612ec368850a8097018c020922100fa02d401481f1003a0294192804b00ce0cbc010826b0d5e08840278083159e30d460a8c370db24ce48c3916e810716ec44283d7115e1e64a1087db100e0bb4173866d056e2ab438c83d905c1019e016862d1702421ca12819480c748840149353272e4ecc028802d11862e0202fc041003a2e245c08abd171a2e2c0ef80a08053010401480bb00be02741a0405f817610d4031805f050a00a4020834100ce367c52e848a80cf10d4031828503e2010405d80290682019c00e862700d20d642a981cf062e020a05dc1f1005210d4031828500be0ccc009839105e6174c05d81c705c6367c2a98069003a2eb45d886451d3102ee15885af023e0352031c029086a07c400e82a7069a46fc03182b3053a0aec6f587790c1500a601480c1005207c405f4029805217e4135843503e20cbc07080b900be218c028833b008202ec283922105e6176427f833f0de102ee0f88435067600a419785f904d6038402880b900be218c024922109d613fc3674029a422014419d80691d2e007401486b704e90276199832f003a189c3058069055641ea01bc433006d01660228058810f021c38880d2808f011c65d40819086041c7134079836204cc2b9405b97fe03146079057159501562d1859b013900fe0168e96804b029403484e9005a303c5658ad902aa2ffa011c143001b1c442e8809d0bce2bbc006810305fe0a7c27492bf0ba20ed48b48711013a179c00685a30c4e2bbc08182ff053e11ac0048283007a0a4c24b803f14e2008c03a8003166d0036388800d04ca0092018c02d00b1009600085d1076a00f48b483b9257e00940168059096e01e2012c5d10e22027420591690016175400085eb15de0094004803d07724afc0168b0b1c823a647118e071d3639747468e851cde094c02a400d85fe17448b4800d076a00c402d809d0b4a00c42e883b522d20024006805b013a17a414f8aef00920744396811d09f2168c01e92bf16160b6c14980810002008a040c5d1076a45a4006803100b64afc04e85e9053e2bbc0fe804903a204742d1872d05b6002c2ea84f9068200b40c88a9b00f2070424a40318ba20ed401891f90501016e10884f708c100fe01f84c301d500fe7a180eb048245b425884bd1dfe3cec79e8189007a3c3201bc1cd03ad006601f91c3272e012c01f803708d24afc0139171084a12c400c805b0eea1d340d3852124ce0daa02dc51f1a56132a00cd2bf006e11a401f804b007a0efc0e284250962016c00c80cf228a11ac770405b806e485c9378683099602043898d791dba045a025d2a9007f012c02d80c7006e11a4028801d257e4a4c2cd91dd007d020e12585351d3101761aa8634807f182c01f405b80960074230803700960bd4082804b006e11a4028801d00b60fa401685352131016e01b84690096014491492bf03ae1502025c03d257e02ec02580270106017402d814701921c8419b85248193016c02f8011257e09ac9498599047e4ab46bc846b228a01147484083806e020a063c4f70849012e01e80bb006e4afc910804b274e0204236805d00b6051c21284eb01da) (ReplayFast.packedGroup 6 0x434280170702017c39882ac806300ac000802d00360f941d2802f95962fa4602806703ba10ec02b401ba2f200241498001075a0b5410b4011811e02c2004d2f1000a020a000c0090036013c0048005000200ba004c00900024a82004c03100ca01b4008803d00120a4c033803d005600241498acb00ca000401e91c3067601640048293012e01b4342843305ba1e848f780af044200ca02cc06d00ca10cc02c803d0012470c149802b17e20174564809305ba1e943dc833b065e2fec1488bea80b301b4032801182fe120a004c00100ca00f4342935f044a004400483b704d6131425e81a90b22016439081488023001c00882ca817b1b341748dff1dcd02ee09b86d509b102e6303851326521dbc13e40b580720312057c64f017a0afa036c02d000210fa01cc03900d201b2050c099100901b60078042807300e40168c03181a019c5be81d7001e303c304806d180900e690b8c0d166e026c1b78085001e0dec19d8c0f180200e43c681510a5202640da409b81360cec050409b8142021404d40a1a44200b4042875901e2010a042c08502761c3c1c64085810a1c3c02291c30085021635d86c105ae028404240aba38600c2031c1db00c502a6172822881134bb4016406b8112384a017d221019d009630381b8803b114c02d4015981a1e445f44005800a0036016833b002a0092002c00d01521a2c219802f000a00340548019007e01ac32f8684800b19a4002801d055902a600680190152014c46140a9807e485c071400d807e00640ce800d04fd0156226844b00a901465438e98804b0144012403580a200d204cc05115b900e601c8098813f014414b409780a2025a048c05109d1022e02884d48113014413740858072111a03bc051154101ce0288a8c80cf0144538405d80a229ba02dc051154901560288a9c80a70144232403f80a2021201cc0510a9d007e045830702b5007601f8cc0801f00740078013087e4a8400f8685007200f42eb91670012089418483b080730a4c153837b041900760078013087e00ac00f801d0a9e485c342865f0cba1afc083884315ba3bfa007c07714fe1d5c0bf868a800b32e40158ae900a22a4400291c3064a03bc01f8029060202440078b9503ba02c43d287a10f7247bc42092e10071003e0ee8003000a03bc04891c3066600a405887a123de003c12582210fde31a2007c02300aa3a64745841f080a381c8ee8e8e800b00ac02e8325259a300c0078051000a2da452a8787013d00160288a91007e003c02e8029000601cc0338053000a381a007c05d064a00fc001800f06e63314373805b02c9003e655805d0006014401f832506e6300c6628b5504de001402d813f06e2382c007813a80bb01740018051259a0034a32405d80ba0ccc0148e8680bb32fc0448b6b0056014452a81e10052017455b408980562ba4062807b03b600a402ed3f710ee1e9c02e407b80a22a42023c07516c900fe02380a90002007401492a125da1a2c342864f0cba00c48e1931d03ea4884192817f0112006403d8a91007e024415080c5197231a464c8cc515d232ac1c386d9022a06343c181dd0e3a081c1618803057901ee00c801d00520de4055826f09623cf49ac807a811300a40bf8088808f000400e92ed0d0a519490b8669070600740148437020e09bc04280471dfd02ae0148107008e3bfc7cf84211f3502a6000801d28d101ae0618884809b01342558b1280a72efc581832d1a2d00c60eb804900071a2c001839103ea01aa001c0ab00ca474c01880030156474c01880ab00a6019400e80a914c102ae02980af0169014e77280b9033a0074236868b00ca00640558053236e4b92055c68b0e22006402a91dd015502e63458e13083e2d2475e40918122024c64040a7901600a203cc58b10e647a443a87b900f202e409b80a7059102e617581b30ad502d600c8ebc814b1a8c0744087a17641d433690bc807322fc11587ee80633af401e82411d7a1504043872e802700e40098031071600e60189221007202942354039816a00e42f385a90e1601542d280f905fe02141a540a5802e029205ac0390e16485c24c40a5807217b405240afa2963b92055ced5055e18ca052c2ff00a5028600e854f087a084a03bc01d242e02140009217003a2b740168e0680b71a0400e854f06ad00d666c805b006a1e24603405b812a2bb466c921723860c9419d833300b600b414b8a7b2886306422980ad022a04d202dd21719b201a403b864700b5027e2a28184813b1d843b5867c813704242cb408992ba4774241406d81261954044403f807e177a033c54900cd00fe17b803f01bd01ae00081d7005a3a4202fc01d0a9e1c1c34c4017800200b400b8e9122a6007474c80850832381a02ed253264100d645286431891000e01a921700062ec42a58ba48007014401a8529176214e402e805f09d62ea40ae806d0006298455f8ba1174e02ac5d1405f898a065c016848280bb2ec42a28baa806b2cb401a8551176100d601a8bab00a22cb429d854d0a520174016808502460bfc241405d97a6299c03a8a67177a13e45618bc9015613ac5ec40358a8e2cb2018c70b007212642f485e70ff500be002868a803700bc00d8684805f00f4041801d0cc216b4399801b008a00d49fe91130d5a064c0188af102d620dc0e5805f22ce1674017805d05f5)))) (q (q (ReplayFast.packedGroup 5 0xfc012800d1e7d00962fc81b90ede0034227402382d6125c02192ed00460cbc0404023803a001c0058ae500e601d4037401f80161bcc00e854302d6125c012801f0d9a15c401186f504ae44ca011c49702d6007c2b880250bf2007400581db000e150c58688751152008c8dc8bb100ee01d40318af90672021a00fc00b03b600740038543161a21d4454802904ee1abc0b5849705be0dbc151801e8053002c0ed801d000e2c3443a88a90656007e0218c3d003d009600e800b03b6001c2a18b0d10ea22a436c816b092e1e34021900f06a20c9435786b5004a013c31b836f01423002012c0431825008e36c83290049007e36c83010de6007402182a5004a2df200ec04300610066192935a8017010c606400788a6000403d400383ea0e4c19d802d067a13dc01a9221000a00f4001800700824cdc0594009801e263c0058023242e007c083801d00323af400481f3007e384a004c019005200cc51f8009069500ce90b87e5160e1702014c019242e007c083801d007e009e0268ebc8033002c90b801900d5002e00e83a900023af41da83b701d6009c2ce800b02b6036c249401f83de13cc00e801f0052008c748401f8752011c00f80270065011e1d480eb0067000475e401da42e00cc028801d0896027c709401d8066007402892171c26011c02d4051a42e00fa024c0492241013e50e922305bd010e0348e99005e010c0349217007e381a021d2170131010600183e0807b000c2414013805e3a62004c00902fe004c02083bd007a029c027403d807a01042ac808500c203fc16980430145013e0eb8e908087485c98f81768083485c004817f03ae0264709403d810a0fcc6538565099213342cd85fd001205fc3aa803f007a2cdc59e8e131d7a107c3b8403d8eaa02da000c00100a900de0008cc0806b000401a403380023362018c001181d00be00080d08057000404840238002022a00dc0010c4d005e0008cf4801f000402940098eaa4882003c013182200243aa8007054e092c5be400980023a640098c110a6a381c20f82c0800f0f840a092170eaa0b1c003825f0011001e3aa8273242e001c3b3823b0146488440a40078282001c1368009854e2cdc71181731c0d000e74c80010012000c00c8e068007106400140098032381c2108e9480073a442c7804280030024001868b000200b4007817f00a10026004800f04f5000e01180170005003e00780aa802f00dc075400f80360f94000802d0056003c950802e801f00041f2801b22f200b4015800f23e6079c00b91ed005d005e000804100fa19dc31c817c801f00c4015800122f200b400d83e5001e1984017400f801e) (ReplayFast.packedGroup 4 0x22474c800b00ce007400c921310ee224c4388867000e4bb45be8607013a08541f2801b0255007e005804300ce00740f08007242e304c00f836f005e37ca00fd35b242e0314005804300ce007400c921310ee224c19c8b7d005e02a200cc0190086002c90b801e801b00740038043011200b4006802b0c42008200cc0430032002a010cad90619007e2a28c128033151c59b4015808600845be800b00ce078400e8025002a031401d801f00322b2a00ac025002a010c59b800b003a1e340038769249e2a7c56583250fed0096021800b00520074033921310e6227400a8b3706de485c1bc8c130e463002010c04300ce005459b8497003a002c010836f06fe18841bc8c13009649046004021808600945f48015166e002c310921715b203146098b4500422ffa014c53f0015009600a8043004a485c59b4025804a125c38d4025802a002c00e878d000e010c943887711262cdc033930b242e00ba011c09b06fe2cda00ac023002a02d2011c16b092e002c00e80070a86010c2b88c130c86012200fc02d0049005600f800b0de6150c0b58023064a007402192c70726019c04c8bff0cca261400a4025803a001c021800b00ce02e45be4023803e002c0ed801d000e150c5868875115205ac021802301322df401f8607004a00b4798402582d6)) (q (ReplayFast.packedGroup 3 0x1e349858be9001a2cdc0098acb10e6227443a881303c23074600801100fe4d1c56c836f03863a645ff8df3008a0e1408a8c0b238a01e418740118086003459b80131596002c033801d0032484c43b88930f4e21d442f87b903c20054603896112ca1e34003802d16fa19ec33c80a500220eec056876f0ca6194430081b7011a01c427680bb1811003602180131596002c033801d0032484c43b889303c20054603878d000e05ac0f3800d0046304c9a3802f0cf202942fc86af0bca13b419391b31811004e04a8089002a010c6038067003a002c062801b1816300c3028ac70d5e0d2404480128037031400f8043166e) (q (ReplayFast.packedGroup 2 0x4d4c294922d00023a4491091c30b6200140068007004e03ac05e83c7002d0036000800b2442470c00281cd23a9001e0008e9100d2301a000c007000200da005c043003a002c033801315960034062803b16fa0064003820902722b645f4400d808600e4609802f0086002c033801d0032484c43b8893000e) (ReplayFast.packedGroup 0 0x3c00580030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33939 : (runProg 6 (evenMask 217) (s33939,get4 s33939 0) p33939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h38 h68 h86 h88 h90 h96 h100 h102 h103 h108 h118 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33939 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,Z7249,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4564 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1928 38),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2660,(R (R Z6714 u4 4) u68 68),Z2660,Z2660⟩⟩,⟨⟨(R Z295 u102 102),Z3771,(R Z7524 u88 88),(R Z295 u102 102)⟩,⟨(R Z1071 u86 86),(R Z4795 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2115,(R (R Z5465 u100 100) u103 103),Z2115,Z2115⟩,⟨Z2891,(R (R Z6790 u4 4) u68 68),Z2891,Z2891⟩⟩,⟨⟨Z503,Z4072,Z7795,Z503⟩,⟨Z1341,(R (R Z5013 u100 100) u103 103),Z1341,Z1341⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z5764 u100 100) u103 103),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3099,Z6891,Z3099,Z3099⟩⟩,⟨⟨Z695,(R Z4296 u86 86),Z695,Z695⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5198 u86 86) u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6064,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7034 u118 118),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7292 u118 118),(R u65 Z32 65)⟩,⟨Z917,Z4672,Z917,Z917⟩,⟨(R u38 Z1944 38),(R Z5350 u86 86),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2695,(R (R Z6733 u4 4) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u79 Z343 79),Z3849,(R Z7561 u88 88),(R u79 Z343 79)⟩,⟨Z1089,(R (R Z4825 u26 26) u90 90),Z1089,Z1089⟩,⟨Z2145,(R (R Z5516 u26 26) u90 90),Z2145,Z2145⟩,⟨(R u113 Z2947 113),(R (R Z6812 u4 4) u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4135 u26 26) u90 90),(R Z7828 u118 118),(R u79 Z544 79)⟩,⟨(R Z1392 u95 95),Z5053,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2343,(R Z5828 u103 103),Z2343,Z2343⟩,⟨(R u63 Z3138 63),Z6917,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z719,Z4352,Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6180 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R Z7094 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R Z7407 u88 88),(R u1 Z101 1)⟩,⟨Z970,(R (R Z4737 u26 26) u90 90),Z970,Z970⟩,⟨Z2037,(R (R Z5395 u86 86) u103 103),Z2037,Z2037⟩,⟨Z2762,(R (R (R Z6750 u4 4) u68 68) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3880,(R Z7687 u118 118),(R (R Z405 u68 68) u88 88)⟩,⟨Z1155,(R Z4927 u100 100),Z1155,Z1155⟩,⟨(R u108 Z2175 108),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3002,(R (R Z6844 u4 4) u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4200 u26 26) u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1444 u90 90),(R Z5084 u86 86),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2360,(R (R Z5963 u4 4) u68 68),Z2360,Z2360⟩,⟨Z3194,(R (R Z6957 u88 88) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4396 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,(R Z5274 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2545 49),(R Z6288 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,Z7162,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3721,Z7473,(R u65 Z227 65)⟩,⟨Z1000,(R (R Z4770 u26 26) u90 90),Z1000,Z1000⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5416 u86 86),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u127 Z2841 127),(R (R Z6768 u4 4) u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4000,Z7755,(R u65 Z450 65)⟩,⟨Z1195,Z4962,Z1195,Z1195⟩,⟨(R u108 Z2219 108),(R (R Z5574 u26 26) u90 90),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3045 127),(R (R Z6865 u4 4) u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4257 u26 26) u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R (R Z5113 u26 26) u90 90),Z1491,Z1491⟩,⟨Z2387,(R (R Z6008 u4 4) u68 68),Z2387,Z2387⟩,⟨(R u63 Z3232 63),Z6998,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4418 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5306,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u49 Z2607 49),Z6568,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3496,(R Z7200 u118 118),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R Z7255 u118 118),(R u65 Z20 65)⟩,⟨Z877,(R Z4578 u100 100),Z877,Z877⟩,⟨(R u38 Z1932 38),(R (R (R Z5334 u26 26) u86 86) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2666,(R (R Z6719 u4 4) u68 68),Z2666,Z2666⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3813,(R (R Z7529 u88 88) u118 118),(R (R Z299 u86 86) u102 102)⟩,⟨Z1077,(R (R Z4799 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2125,(R Z5470 u100 100),Z2125,Z2125⟩,⟨(R (R Z2910 u88 88) u128 128),(R (R (R Z6795 u4 4) u68 68) u88 88),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R Z509 u90 90),Z4104,Z7802,(R Z509 u90 90)⟩,⟨Z1362,(R Z5031 u103 103),Z1362,Z1362⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5770 u100 100),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u108 Z3107 108),Z6901,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z703,(R Z4304 u86 86),Z703,Z703⟩,⟨(R u96 Z1644 96),(R Z5204 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2477 u44 44),Z6091,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7051 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R (R Z7318 u88 88) u118 118),(R u1 Z41 1)⟩,⟨Z940,Z4692,Z940,Z940⟩,⟨Z1978,(R Z5360 u86 86),Z1978,Z1978⟩,⟨(R Z2699 u100 100),(R (R Z6737 u4 4) u68 68),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z369,Z3860,(R Z7565 u88 88),Z369⟩,⟨Z1093,(R Z4865 u100 100),Z1093,Z1093⟩,⟨Z2155,(R (R Z5520 u26 26) u90 90),Z2155,Z2155⟩,⟨(R u113 Z2956 113),(R (R Z6820 u4 4) u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4160 u103 103),Z7837,(R u79 Z555 79)⟩,⟨Z1403,(R Z5057 u86 86),Z1403,Z1403⟩,⟨Z2348,(R Z5834 u103 103),Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z6935,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4372 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1723 38),(R (R Z5230 u26 26) u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2533 113),Z6220,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,Z7133,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R Z7432 u118 118),(R u65 Z127 65)⟩,⟨Z975,Z4749,Z975,Z975⟩,⟨(R u38 Z2041 38),(R Z5402 u86 86),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2771,(R (R Z6754 u4 4) u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z414 1),Z3884,Z7737,(R u1 Z414 1)⟩,⟨Z1174,(R Z4937 u86 86),Z1174,Z1174⟩,⟨Z2179,(R (R (R Z5560 u26 26) u90 90) u103 103),Z2179,Z2179⟩,⟨Z3012,(R (R Z6848 u4 4) u68 68),Z3012,Z3012⟩⟩,⟨⟨(R Z612 u68 68),(R Z4216 u100 100),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1465,(R (R Z5088 u26 26) u90 90),Z1465,Z1465⟩,⟨Z2364,(R (R (R Z5976 u4 4) u68 68) u88 88),Z2364,Z2364⟩,⟨Z3200,Z6975,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4405 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1785,(R Z5287 u103 103),Z1785,Z1785⟩,⟨(R u49 Z2549 49),(R Z6388 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7171,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3735,(R Z7497 u88 88),(R u65 Z238 65)⟩,⟨(R Z1018 u88 88),Z4780,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R (R Z5421 u26 26) u90 90) u100 100),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2859,(R (R Z6776 u4 4) u68 68),Z2859,Z2859⟩⟩,⟨⟨Z460,Z4028,Z7765,Z460⟩,⟨(R Z1204 u32 32),(R (R (R Z4969 u26 26) u90 90) u100 100),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2241,(R (R Z5579 u26 26) u90 90),Z2241,Z2241⟩,⟨(R u127 Z3056 127),(R (R Z6870 u4 4) u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,(R Z4262 u86 86),Z669,Z669⟩,⟨(R Z1496 u95 95),(R Z5153 u100 100),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2396 u102 102),(R (R Z6019 u4 4) u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3237 63),Z7010,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4440 u103 103),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1874 38),(R (R (R Z5313 u26 26) u86 86) u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2622 113),(R Z6624 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R Z7205 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7270 u118 118),(R u65 Z24 65)⟩,⟨(R Z888 u26 26),(R Z4628 u103 103),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1936 38),(R (R (R Z5338 u26 26) u86 86) u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2678,(R (R Z6723 u4 4) u68 68),Z2678,Z2678⟩⟩,⟨⟨(R u15 Z308 15),Z3828,(R Z7542 u88 88),(R u15 Z308 15)⟩,⟨Z1081,(R (R (R Z4816 u26 26) u90 90) u100 100),Z1081,Z1081⟩,⟨Z2133,Z5498,Z2133,Z2133⟩,⟨(R u49 Z2920 49),(R (R (R Z6799 u4 4) u68 68) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z513 15),Z4120,Z7812,(R u15 Z513 15)⟩,⟨Z1369,(R Z5035 u103 103),Z1369,Z1369⟩,⟨Z2318,(R Z5776 u100 100),Z2318,Z2318⟩,⟨(R u108 Z3117 108),Z6906,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z709,(R (R Z4314 u26 26) u90 90),Z709,Z709⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R Z5208 u26 26) u90 90),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u108 Z2498 108),Z6155,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3318,Z7081,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,Z7370,(R u1 Z45 1)⟩,⟨Z950,Z4712,Z950,Z950⟩,⟨Z2002,(R (R Z5377 u86 86) u100 100),Z2002,Z2002⟩,⟨(R u49 Z2707 49),(R (R Z6741 u4 4) u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z378 u4 4),Z3866,Z7629,(R Z378 u4 4)⟩,⟨Z1100,Z4900,Z1100,Z1100⟩,⟨(R u108 Z2164 108),(R (R Z5527 u26 26) u90 90),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2966,(R (R (R Z6827 u4 4) u68 68) u118 118),Z2966,Z2966⟩⟩,⟨⟨Z565,Z4176,Z7850,Z565⟩,⟨(R u96 Z1426 96),(R Z5063 u100 100),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2352,Z5867,Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R Z6947 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4382 u26 26) u90 90) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1736,(R (R Z5234 u26 26) u90 90),Z1736,Z1736⟩,⟨(R u113 Z2537 113),Z6244,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z7142,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3697,Z7446,(R Z139 u68 68)⟩,⟨Z983,Z4753,Z983,Z983⟩,⟨(R u38 Z2045 38),(R Z5407 u86 86),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z2808 63),(R (R Z6758 u4 4) u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3984,Z7744,(R u1 Z426 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4944 u86 86) u103 103),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2187,(R (R (R Z5564 u26 26) u90 90) u103 103),Z2187,Z2187⟩,⟨(R Z3017 u90 90),(R (R Z6853 u4 4) u68 68),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4232,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,(R (R Z5102 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u38 Z2368 38),(R (R Z5992 u4 4) u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3210,Z6984,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4409 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5292,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2570 113),(R (R Z6396 u88 88) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3464,Z7181,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z258,Z3758,(R Z7503 u88 88),Z258⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R (R Z4785 u26 26) u86 86) u90 90),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2086,(R (R Z5426 u26 26) u90 90),Z2086,Z2086⟩,⟨Z2875,(R (R Z6780 u4 4) u68 68),Z2875,Z2875⟩⟩,⟨⟨(R Z483 u26 26),Z4038,Z7769,(R Z483 u26 26)⟩,⟨(R Z1259 u26 26),(R (R Z4974 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2274 108),(R (R Z5583 u26 26) u90 90),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3068,(R (R Z6878 u4 4) u68 68),Z3068,Z3068⟩⟩,⟨⟨Z682,(R (R Z4274 u86 86) u100 100),Z682,Z682⟩,⟨Z1508,(R Z5171 u103 103),Z1508,Z1508⟩,⟨(R Z2400 u102 102),(R (R Z6027 u4 4) u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3242 63),Z7016,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4476 u100 100),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1897,(R (R Z5319 u86 86) u103 103),Z1897,Z1897⟩,⟨(R u113 Z2633 113),Z6663,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3514,(R (R Z7213 u88 88) u118 118),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,Z7277,(R u65 Z28 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4640 u103 103),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u38 Z1940 38),(R Z5345 u86 86),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2686,(R (R Z6728 u4 4) u68 68),Z2686,Z2686⟩⟩,⟨⟨(R u79 Z328 79),Z3832,(R (R Z7550 u88 88) u118 118),(R u79 Z328 79)⟩,⟨Z1085,(R (R Z4821 u26 26) u90 90),Z1085,Z1085⟩,⟨Z2141,(R (R (R Z5511 u26 26) u90 90) u100 100),Z2141,Z2141⟩,⟨(R u49 Z2932 49),(R (R (R (R Z6804 u4 4) u68 68) u88 88) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z530 15),Z4130,(R Z7817 u118 118),(R u15 Z530 15)⟩,⟨Z1376,Z5049,Z1376,Z1376⟩,⟨Z2328,(R Z5785 u100 100),Z2328,Z2328⟩,⟨(R u63 Z3126 63),Z6913,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z715,Z4324,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5219,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),Z6165,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R Z7089 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7394,(R u65 Z69 65)⟩,⟨Z965,Z4732,Z965,Z965⟩,⟨(R u38 Z2033 38),(R (R Z5381 u86 86) u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2743 113),(R (R (R Z6746 u4 4) u68 68) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3875,(R Z7671 u118 118),(R (R Z400 u68 68) u88 88)⟩,⟨Z1130,Z4919,Z1130,Z1130⟩,⟨Z2168,(R (R (R (R Z5543 u26 26) u90 90) u100 100) u103 103),Z2168,Z2168⟩,⟨(R Z2990 u26 26),(R (R Z6839 u4 4) u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z588 u44 44),Z4196,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1437 96),(R Z5075 u86 86),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u38 Z2356 38),(R (R Z5956 u4 4) u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3175,(R Z6952 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z736 15),(R (R (R Z4392 u26 26) u90 90) u103 103),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5270 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2541,Z6268,Z2541,Z2541⟩,⟨Z3434,Z7154,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3715,Z7464,(R u1 Z213 1)⟩,⟨(R Z994 u4 4),Z4765,(R Z994 u4 4),(R Z994 u4 4)⟩,⟨Z2049,(R Z5412 u86 86),Z2049,Z2049⟩,⟨(R u63 Z2824 63),(R (R Z6763 u4 4) u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3993 u26 26) u90 90),Z7750,(R u65 Z441 65)⟩,⟨Z1188,(R Z4949 u86 86),Z1188,Z1188⟩,⟨(R Z2212 u44 44),(R (R Z5569 u26 26) u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3025 63),(R (R Z6860 u4 4) u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4244,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,(R (R Z5108 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2380,(R (R Z6000 u4 4) u68 68),Z2380,Z2380⟩,⟨(R (R Z3225 u118 118) u128 128),Z6992,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4413 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1824,Z5298,Z1824,Z1824⟩,⟨(R u113 Z2577 113),Z6548,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3489,Z7192,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z3762,(R Z7518 u88 88),(R u38 Z267 38)⟩,⟨Z1048,(R (R Z4791 u86 86) u103 103),Z1048,Z1048⟩,⟨Z2108,(R (R Z5430 u26 26) u90 90),Z2108,Z2108⟩,⟨Z2882,(R (R Z6784 u4 4) u68 68),Z2882,Z2882⟩⟩,⟨⟨Z492,(R Z4058 u86 86),Z7784,Z492⟩,⟨(R Z1283 u90 90),(R (R Z4978 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2281 108),(R Z5628 u103 103),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3094 u44 44),(R (R Z6882 u4 4) u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z691,(R Z4286 u86 86),Z691,Z691⟩,⟨(R u96 Z1529 96),Z5192,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6036,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7025 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4500,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5324 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2647,Z6700,Z2647,Z2647⟩,⟨Z3528,Z7238,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3543,Z7250,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4568 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1929 38),(R (R (R (R Z5330 u26 26) u86 86) u90 90) u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2663,(R (R Z6715 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3773,(R Z7525 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R Z4796 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2116,(R Z5466 u100 100),Z2116,Z2116⟩,⟨(R (R Z2906 u118 118) u128 128),(R (R (R Z6791 u4 4) u68 68) u118 118),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R Z506 u90 90),Z4076,Z7797,(R Z506 u90 90)⟩,⟨Z1343,(R Z5017 u100 100),Z1343,Z1343⟩,⟨(R u108 Z2291 108),(R (R Z5765 u100 100) u103 103),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u108 Z3100 108),Z6894,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z696,(R Z4298 u86 86),Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5200 u86 86) u103 103),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2454,Z6072,Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R Z7036 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7293 u88 88),(R u65 Z34 65)⟩,⟨Z922,Z4676,Z922,Z922⟩,⟨(R u38 Z1946 38),(R Z5351 u86 86),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2696 u100 100),(R (R (R Z6734 u4 4) u68 68) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z349 u103 103),Z3854,(R (R Z7562 u88 88) u118 118),(R Z349 u103 103)⟩,⟨Z1090,(R (R Z4860 u100 100) u103 103),Z1090,Z1090⟩,⟨Z2146,(R (R Z5517 u26 26) u90 90),Z2146,Z2146⟩,⟨(R u113 Z2952 113),(R (R Z6814 u4 4) u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4136 u26 26) u90 90),(R Z7830 u118 118),(R u79 Z545 79)⟩,⟨(R Z1393 u95 95),Z5054,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2344,(R Z5830 u103 103),Z2344,Z2344⟩,⟨(R u63 Z3139 63),Z6931,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z720,Z4356,Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5227 u26 26) u90 90) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z6192,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,Z7129,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R Z7408 u88 88),(R u1 Z104 1)⟩,⟨Z971,Z4738,Z971,Z971⟩,⟨Z2038,(R (R Z5396 u86 86) u103 103),Z2038,Z2038⟩,⟨(R u38 Z2767 38),(R (R Z6751 u4 4) u68 68),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z406,Z3881,Z7689,Z406⟩,⟨Z1167,Z4932,Z1167,Z1167⟩,⟨(R u108 Z2176 108),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3003,(R (R Z6845 u4 4) u68 68),Z3003,Z3003⟩⟩,⟨⟨(R u108 Z601 108),Z4204,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1447,(R Z5085 u86 86),Z1447,Z1447⟩,⟨Z2361,(R (R Z5964 u4 4) u68 68),Z2361,Z2361⟩,⟨Z3195,(R Z6958 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4400 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1771,(R Z5275 u100 100),Z1771,Z1771⟩,⟨(R u49 Z2546 49),Z6292,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z7167,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3722,(R Z7484 u118 118),(R u65 Z232 65)⟩,⟨Z1005,(R Z4774 u100 100),Z1005,Z1005⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5417 u86 86),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u127 Z2847 127),(R (R Z6769 u4 4) u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4004,Z7758,(R u65 Z452 65)⟩,⟨Z1198,Z4965,Z1198,Z1198⟩,⟨(R u108 Z2223 108),(R (R Z5575 u26 26) u90 90),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3049 127),(R (R Z6866 u4 4) u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4258 u26 26) u86 86) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1493,(R (R Z5114 u26 26) u90 90),Z1493,Z1493⟩,⟨Z2390,(R (R Z6013 u4 4) u68 68),Z2390,Z2390⟩,⟨(R u63 Z3233 63),(R Z6999 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4420 u26 26) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1844 u4 4) u44 44),Z5307,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u49 Z2608 49),Z6604,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3498,Z7201,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,Z7256,(R u65 Z21 65)⟩,⟨(R Z885 u26 26),(R Z4580 u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1933 38),(R (R (R Z5335 u26 26) u86 86) u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2667,(R (R Z6720 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨Z300,Z3823,(R Z7530 u88 88),Z300⟩,⟨Z1078,Z4810,Z1078,Z1078⟩,⟨Z2128,(R Z5471 u100 100),Z2128,Z2128⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z6796 u4 4) u68 68) u88 88),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R Z510 u90 90),Z4108,Z7804,(R Z510 u90 90)⟩,⟨Z1363,(R Z5032 u103 103),Z1363,Z1363⟩,⟨Z2295,(R Z5771 u100 100),Z2295,Z2295⟩,⟨(R u108 Z3111 108),Z6902,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z705,(R Z4310 u86 86),Z705,Z705⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5205 u86 86),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2478,(R Z6096 u118 118),Z2478,Z2478⟩,⟨(R u63 Z3270 63),Z7052,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,Z7355,(R u1 Z42 1)⟩,⟨Z941,Z4696,Z941,Z941⟩,⟨Z1990,(R (R (R Z5374 u86 86) u100 100) u103 103),Z1990,Z1990⟩,⟨Z2700,(R (R Z6738 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R Z375 u4 4),Z3861,(R (R Z7566 u88 88) u118 118),(R Z375 u4 4)⟩,⟨Z1094,(R Z4879 u103 103),Z1094,Z1094⟩,⟨Z2156,(R (R (R Z5522 u26 26) u90 90) u100 100),Z2156,Z2156⟩,⟨(R u113 Z2958 113),(R (R Z6821 u4 4) u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4164,(R Z7838 u118 118),(R u79 Z556 79)⟩,⟨Z1404,Z5058,Z1404,Z1404⟩,⟨Z2349,Z5846,Z2349,Z2349⟩,⟨(R u127 Z3153 127),Z6936,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4374 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1725 38),(R (R Z5231 u26 26) u90 90),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2534 113),Z6223,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,Z7134,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,Z7433,(R u65 Z128 65)⟩,⟨Z977,Z4750,Z977,Z977⟩,⟨(R u38 Z2042 38),(R Z5404 u86 86),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u38 Z2773 38),(R (R Z6755 u4 4) u68 68),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,Z7740,(R u1 Z415 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z4938 u26 26) u86 86) u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2180,(R (R (R Z5561 u26 26) u90 90) u103 103),Z2180,Z2180⟩,⟨(R Z3013 u90 90),(R (R Z6849 u4 4) u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z618,(R Z4224 u103 103),Z618,Z618⟩,⟨Z1466,Z5089,Z1466,Z1466⟩,⟨(R u38 Z2365 38),(R (R Z5984 u4 4) u68 68),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3201,(R Z6980 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4406 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,(R Z5288 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2550 49),(R Z6391 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z7172 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3739,(R Z7498 u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4781,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R Z5423 u26 26) u90 90) u103 103),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2871,(R (R (R Z6777 u4 4) u68 68) u118 118),Z2871,Z2871⟩⟩,⟨⟨Z470,Z4032,(R Z7766 u118 118),Z470⟩,⟨(R Z1207 u32 32),(R (R (R Z4971 u26 26) u90 90) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2269 108),(R (R Z5580 u26 26) u90 90),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3057 127),(R (R Z6871 u4 4) u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,(R Z4264 u86 86),Z671,Z671⟩,⟨(R Z1497 u95 95),(R Z5155 u100 100),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2397,(R (R Z6020 u4 4) u68 68),Z2397,Z2397⟩,⟨(R u63 Z3238 63),Z7012,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z789 79),Z4452,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1879 38),(R Z5314 u86 86),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2623 113),Z6628,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,(R Z7208 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7274,(R u65 Z25 65)⟩,⟨(R Z889 u26 26),(R Z4634 u103 103),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1937 38),(R (R (R Z5339 u26 26) u86 86) u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2680,(R (R Z6724 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u15 Z309 15),Z3829,(R (R Z7544 u88 88) u118 118),(R u15 Z309 15)⟩,⟨Z1082,(R (R (R Z4818 u26 26) u90 90) u103 103),Z1082,Z1082⟩,⟨Z2134,Z5502,Z2134,Z2134⟩,⟨(R u49 Z2921 49),(R (R (R Z6800 u4 4) u68 68) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z517 15),Z4124,(R Z7813 u118 118),(R u15 Z517 15)⟩,⟨Z1370,Z5044,Z1370,Z1370⟩,⟨Z2319,(R Z5782 u100 100),Z2319,Z2319⟩,⟨(R Z3119 u128 128),Z6907,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z711,(R (R Z4315 u26 26) u90 90),Z711,Z711⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5209,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R Z2504 u128 128),Z6156,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3320,(R Z7084 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,Z7380,(R u65 Z66 65)⟩,⟨Z951,Z4716,Z951,Z951⟩,⟨Z2030,(R (R Z5378 u86 86) u100 100),Z2030,Z2030⟩,⟨(R u49 Z2719 49),(R (R Z6742 u4 4) u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z379 u4 4),Z3868,Z7645,(R Z379 u4 4)⟩,⟨Z1101,Z4901,Z1101,Z1101⟩,⟨(R u108 Z2165 108),(R (R Z5528 u26 26) u90 90),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2976,(R (R Z6835 u4 4) u68 68),Z2976,Z2976⟩⟩,⟨⟨Z568,Z4188,(R Z7851 u118 118),Z568⟩,⟨(R u96 Z1427 96),Z5070,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u38 Z2353 38),Z5870,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3164 127),(R Z6948 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4383 u26 26) u90 90) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1758,Z5235,Z1758,Z1758⟩,⟨(R u113 Z2538 113),Z6248,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z7146,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z194,Z3703,Z7449,Z194⟩,⟨Z985,(R (R Z4754 u26 26) u90 90),Z985,Z985⟩,⟨(R u38 Z2046 38),(R Z5408 u86 86),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z2811 63),(R (R Z6760 u4 4) u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3986 u86 86),Z7745,(R u65 Z434 65)⟩,⟨Z1183,(R Z4946 u86 86),Z1183,Z1183⟩,⟨Z2189,(R (R (R Z5565 u26 26) u90 90) u103 103),Z2189,Z2189⟩,⟨Z3018,(R (R (R Z6854 u4 4) u68 68) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),Z4236,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,(R (R Z5103 u26 26) u90 90),Z1478,Z1478⟩,⟨Z2375,(R (R Z5995 u4 4) u68 68),Z2375,Z2375⟩,⟨Z3213,Z6985,Z3213,Z3213⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4410 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1817 u103 103),Z5293,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2571 113),Z6448,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3465,(R Z7188 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3759,(R Z7504 u88 88),Z261⟩,⟨Z1023,(R Z4786 u86 86),Z1023,Z1023⟩,⟨Z2089,(R (R Z5427 u26 26) u90 90),Z2089,Z2089⟩,⟨Z2878,(R (R Z6781 u4 4) u68 68),Z2878,Z2878⟩⟩,⟨⟨(R Z484 u26 26),Z4040,Z7772,(R Z484 u26 26)⟩,⟨(R Z1260 u26 26),(R (R Z4975 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2275 108),(R (R Z5584 u26 26) u90 90),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3071,(R (R (R Z6879 u4 4) u68 68) u118 118),Z3071,Z3071⟩⟩,⟨⟨Z688,(R (R Z4276 u86 86) u100 100),Z688,Z688⟩,⟨Z1509,Z5182,Z1509,Z1509⟩,⟨Z2401,(R (R Z6028 u4 4) u68 68),Z2401,Z2401⟩,⟨(R u63 Z3247 63),Z7018,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4484 u103 103),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z5320 u86 86),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u113 Z2634 113),(R Z6668 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3515,(R Z7214 u88 88),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,Z7287,(R u65 Z29 65)⟩,⟨(R Z913 u86 86),(R Z4648 u103 103),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u38 Z1941 38),(R Z5346 u86 86),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2688,(R (R (R Z6729 u4 4) u68 68) u118 118),Z2688,Z2688⟩⟩,⟨⟨(R u79 Z331 79),Z3842,(R Z7553 u88 88),(R u79 Z331 79)⟩,⟨Z1086,(R (R Z4822 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2142,(R (R (R Z5513 u26 26) u90 90) u103 103),Z2142,Z2142⟩,⟨(R u113 Z2940 113),(R (R (R Z6805 u4 4) u68 68) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4132,Z7819,(R u15 Z531 15)⟩,⟨Z1382,Z5050,Z1382,Z1382⟩,⟨Z2338,(R Z5787 u100 100),Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z6914,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z716,(R Z4332 u100 100),Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5220,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),Z6167,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z7091 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R Z7400 u88 88),(R u65 Z70 65)⟩,⟨Z966,Z4733,Z966,Z966⟩,⟨(R u38 Z2034 38),(R (R Z5390 u86 86) u103 103),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2744 113),(R (R Z6747 u4 4) u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3876,Z7682,(R Z401 u68 68)⟩,⟨Z1141,Z4920,Z1141,Z1141⟩,⟨Z2169,(R (R (R Z5544 u26 26) u90 90) u100 100),Z2169,Z2169⟩,⟨Z2992,(R (R Z6840 u4 4) u68 68),Z2992,Z2992⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4197 u26 26) u90 90),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u96 Z1438 96),(R (R Z5078 u86 86) u100 100),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u38 Z2357 38),(R (R Z5957 u4 4) u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3177,(R Z6953 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4393 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1762 u100 100),(R Z5271 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2542 49),Z6272,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3436,Z7155,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3716,(R Z7466 u118 118),(R u65 Z221 65)⟩,⟨(R Z995 u4 4),Z4767,(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z2050,(R Z5413 u86 86),Z2050,Z2050⟩,⟨(R u63 Z2826 63),(R (R Z6764 u4 4) u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3994 u26 26) u90 90),Z7751,(R u65 Z446 65)⟩,⟨Z1189,(R Z4950 u86 86),Z1189,Z1189⟩,⟨(R Z2214 u44 44),(R (R Z5570 u26 26) u90 90),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3031 63),(R (R (R Z6861 u4 4) u68 68) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4252,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R (R Z5110 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2381,(R (R Z6003 u4 4) u68 68),Z2381,Z2381⟩,⟨(R Z3226 u128 128),Z6993,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4414 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1830,Z5302,Z1830,Z1830⟩,⟨(R Z2593 u118 118),Z6555,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3491,Z7195,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z275,Z3763,(R Z7519 u88 88),Z275⟩,⟨Z1063,(R Z4792 u86 86),Z1063,Z1063⟩,⟨Z2110,(R Z5433 u100 100),Z2110,Z2110⟩,⟨Z2883,(R (R Z6785 u4 4) u68 68),Z2883,Z2883⟩⟩,⟨⟨Z496,(R Z4060 u86 86),Z7791,Z496⟩,⟨(R Z1285 u90 90),Z4987,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2284 108),Z5639,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3095 u44 44),(R (R (R Z6883 u4 4) u68 68) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z692,(R Z4288 u86 86),Z692,Z692⟩,⟨(R u96 Z1530 96),(R Z5193 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6040,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z7031,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4504,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1925 38),(R Z5325 u86 86),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2655,(R Z6703 u118 118),Z2655,Z2655⟩,⟨Z3536,Z7240,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3545,Z7253,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4572 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1930 38),(R (R (R (R Z5332 u26 26) u86 86) u90 90) u103 103),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2664,(R (R Z6716 u4 4) u68 68),Z2664,Z2664⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3774,(R Z7527 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R Z4797 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2121,(R Z5467 u100 100),Z2121,Z2121⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z6793 u4 4) u68 68) u88 88),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z507,(R Z4084 u100 100),Z7799,Z507⟩,⟨Z1355,(R Z5018 u100 100),Z1355,Z1355⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z5767 u100 100) u103 103),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u108 Z3105 108),Z6898,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z697,(R Z4300 u86 86),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5201 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2475 u44 44),Z6087,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3266 63),Z7043,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7296,Z35⟩,⟨Z935,Z4680,Z935,Z935⟩,⟨(R u38 Z1948 38),(R (R Z5353 u86 86) u100 100),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2697 u100 100),(R (R Z6735 u4 4) u68 68),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z353,Z3858,(R Z7563 u88 88),Z353⟩,⟨Z1091,(R Z4861 u100 100),Z1091,Z1091⟩,⟨Z2153,(R (R Z5518 u26 26) u90 90),Z2153,Z2153⟩,⟨(R u113 Z2953 113),(R (R (R Z6816 u4 4) u68 68) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4144,Z7831,(R u79 Z550 79)⟩,⟨Z1394,Z5055,Z1394,Z1394⟩,⟨Z2345,(R Z5831 u103 103),Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R Z6932 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z722,Z4360,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5228 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z6196,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,Z7130,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3683,(R (R Z7409 u88 88) u118 118),(R Z113 u4 4)⟩,⟨Z972,(R Z4741 u100 100),Z972,Z972⟩,⟨Z2039,(R Z5400 u86 86),Z2039,Z2039⟩,⟨Z2768,(R (R Z6752 u4 4) u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R Z7716 u118 118),(R u1 Z408 1)⟩,⟨Z1168,Z4933,Z1168,Z1168⟩,⟨(R u108 Z2177 108),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3005,(R (R (R Z6846 u4 4) u68 68) u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u108 Z607 108),Z4208,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1452,(R Z5086 u86 86),Z1452,Z1452⟩,⟨(R u38 Z2362 38),(R (R Z5968 u4 4) u68 68),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3196,(R Z6969 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4401 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1772,(R Z5276 u100 100),Z1772,Z1772⟩,⟨(R u49 Z2547 49),(R Z6356 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,Z7169,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3724,Z7485,(R u65 Z233 65)⟩,⟨Z1011,(R Z4776 u103 103),Z1011,Z1011⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R Z5418 u26 26) u90 90),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u127 Z2850 127),(R (R Z6771 u4 4) u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,(R Z4018 u103 103),Z7763,Z455⟩,⟨Z1201,(R (R Z4966 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u108 Z2224 108),(R (R Z5577 u26 26) u90 90),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3050 127),(R (R (R Z6867 u4 4) u68 68) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4259 u26 26) u86 86) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1494 u95 95),(R Z5150 u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2393,(R (R Z6015 u4 4) u68 68),Z2393,Z2393⟩,⟨(R u63 Z3234 63),Z7000,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4424,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5309,Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z6616,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R Z7203 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,Z7262,(R u65 Z22 65)⟩,⟨(R Z886 u26 26),(R Z4588 u100 100),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u38 Z1934 38),(R (R (R Z5336 u26 26) u86 86) u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2670,(R (R Z6721 u4 4) u68 68),Z2670,Z2670⟩⟩,⟨⟨(R u15 Z302 15),Z3826,(R Z7539 u88 88),(R u15 Z302 15)⟩,⟨Z1079,(R (R Z4813 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2130,(R Z5472 u100 100),Z2130,Z2130⟩,⟨Z2912,(R (R (R Z6797 u4 4) u68 68) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z511 u90 90),Z4112,(R Z7806 u118 118),(R Z511 u90 90)⟩,⟨Z1364,(R Z5033 u103 103),Z1364,Z1364⟩,⟨Z2300,(R Z5772 u100 100),Z2300,Z2300⟩,⟨Z3112,(R Z6903 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z706,(R Z4312 u86 86),Z706,Z706⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z5206 u86 86),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R Z2479 u44 44),Z6100,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3272 63),Z7067,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,Z7358,(R u1 Z43 1)⟩,⟨Z948,Z4708,Z948,Z948⟩,⟨Z1998,(R (R Z5375 u86 86) u100 100),Z1998,Z1998⟩,⟨(R u49 Z2705 49),(R (R Z6739 u4 4) u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z376 u4 4),Z3862,(R Z7586 u118 118),(R Z376 u4 4)⟩,⟨Z1095,(R Z4880 u103 103),Z1095,Z1095⟩,⟨(R Z2159 u44 44),(R (R (R Z5524 u26 26) u90 90) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2961,(R (R Z6822 u4 4) u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),Z4168,Z7839,(R u79 Z557 79)⟩,⟨Z1414,(R (R Z5059 u26 26) u90 90),Z1414,Z1414⟩,⟨(R u38 Z2350 38),Z5850,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3154 127),(R Z6944 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4376 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1729 38),(R (R Z5232 u26 26) u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2535 113),(R Z6227 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z7135 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,Z7441,(R u65 Z129 65)⟩,⟨Z979,Z4751,Z979,Z979⟩,⟨(R u38 Z2043 38),(R Z5405 u86 86),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2775,(R (R Z6756 u4 4) u68 68),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z423 1),Z3886,Z7741,(R u1 Z423 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4939 u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2181,(R (R (R Z5562 u26 26) u90 90) u103 103),Z2181,Z2181⟩,⟨(R Z3014 u90 90),(R (R Z6850 u4 4) u68 68),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z619 15),Z4225,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1468,(R Z5092 u100 100),Z1468,Z1468⟩,⟨(R u38 Z2366 38),(R (R Z5988 u4 4) u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3203,Z6981,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4407 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5289 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2551 49),(R (R Z6393 u88 88) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z7173,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z247,Z3741,(R (R Z7499 u88 88) u118 118),Z247⟩,⟨(R Z1020 u68 68),Z4783,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2083,(R (R Z5424 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2872,(R (R Z6778 u4 4) u68 68),Z2872,Z2872⟩⟩,⟨⟨Z472,Z4034,Z7767,Z472⟩,⟨(R Z1208 u32 32),(R (R Z4972 u26 26) u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 Z2271 108),(R (R Z5581 u26 26) u90 90),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3062 127),(R (R (R Z6872 u4 4) u68 68) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z676,(R Z4268 u86 86),Z676,Z676⟩,⟨(R Z1499 u95 95),(R Z5156 u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2398 u102 102),(R (R (R Z6023 u4 4) u68 68) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3239 63),(R Z7014 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4456,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u38 Z1880 38),(R Z5315 u86 86),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2624 113),(R Z6648 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3510,(R Z7211 u88 88),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7275,(R u65 Z26 65)⟩,⟨Z906,(R Z4636 u103 103),Z906,Z906⟩,⟨(R u38 Z1938 38),(R (R Z5342 u86 86) u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2682,(R (R Z6725 u4 4) u68 68),Z2682,Z2682⟩⟩,⟨⟨(R u15 Z317 15),Z3830,(R Z7545 u88 88),(R u15 Z317 15)⟩,⟨Z1083,(R (R Z4819 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2135,Z5505,Z2135,Z2135⟩,⟨(R u49 Z2929 49),(R (R (R Z6802 u4 4) u68 68) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4126 u86 86),Z7814,(R u15 Z518 15)⟩,⟨Z1371,Z5047,Z1371,Z1371⟩,⟨Z2326,(R Z5783 u100 100),Z2326,Z2326⟩,⟨Z3124,Z6909,Z3124,Z3124⟩⟩,⟨⟨Z712,(R (R Z4316 u26 26) u90 90),Z712,Z712⟩,⟨Z1659,(R Z5212 u100 100),Z1659,Z1659⟩,⟨(R u49 Z2518 49),Z6159,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3323,(R Z7085 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R Z7381 u118 118),(R u65 Z67 65)⟩,⟨Z960,Z4720,Z960,Z960⟩,⟨(R u38 Z2031 38),(R (R Z5379 u86 86) u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2738 113),(R (R Z6744 u4 4) u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z383,Z3873,(R Z7650 u118 118),Z383⟩,⟨Z1102,(R (R Z4907 u26 26) u90 90),Z1102,Z1102⟩,⟨(R u108 Z2166 108),(R (R Z5529 u26 26) u90 90),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2977,(R (R Z6836 u4 4) u68 68),Z2977,Z2977⟩⟩,⟨⟨(R Z586 u4 4),(R Z4190 u86 86),(R Z7852 u118 118),(R Z586 u4 4)⟩,⟨Z1428,(R Z5073 u86 86),Z1428,Z1428⟩,⟨Z2354,(R (R Z5874 u4 4) u68 68),Z2354,Z2354⟩,⟨(R u127 Z3165 127),(R Z6949 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5237 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2539 113),Z6256,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3432,Z7148,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3706,(R Z7451 u118 118),(R u1 Z200 1)⟩,⟨Z988,(R Z4758 u100 100),Z988,Z988⟩,⟨Z2047,(R Z5410 u86 86),Z2047,Z2047⟩,⟨(R u63 Z2814 63),(R (R Z6761 u4 4) u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3988 u86 86),(R Z7746 u118 118),(R u65 Z437 65)⟩,⟨Z1185,(R Z4947 u86 86),Z1185,Z1185⟩,⟨Z2203,(R (R Z5567 u26 26) u90 90),Z2203,Z2203⟩,⟨(R u63 Z3023 63),(R (R Z6856 u4 4) u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4240,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1479,Z1479⟩,⟨Z2377,(R (R Z5996 u4 4) u68 68),Z2377,Z2377⟩,⟨Z3222,Z6989,Z3222,Z3222⟩⟩,⟨⟨Z758,(R (R Z4411 u26 26) u90 90),Z758,Z758⟩,⟨Z1819,Z5295,Z1819,Z1819⟩,⟨(R u113 Z2575 113),Z6523,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,Z7190,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),Z3760,(R Z7508 u88 88),(R u38 Z262 38)⟩,⟨Z1025,(R Z4787 u86 86),Z1025,Z1025⟩,⟨Z2104,(R (R Z5428 u26 26) u90 90),Z2104,Z2104⟩,⟨Z2880,(R (R Z6782 u4 4) u68 68),Z2880,Z2880⟩⟩,⟨⟨(R Z485 u26 26),Z4052,(R Z7774 u118 118),(R Z485 u26 26)⟩,⟨Z1274,(R (R Z4976 u26 26) u90 90),Z1274,Z1274⟩,⟨(R u108 Z2278 108),(R (R Z5585 u26 26) u90 90),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3086,(R (R Z6880 u4 4) u68 68),Z3086,Z3086⟩⟩,⟨⟨Z689,(R (R Z4282 u86 86) u103 103),Z689,Z689⟩,⟨Z1510,Z5186,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6032,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7020 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4492,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5321 u86 86),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u113 Z2635 113),Z6672,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R Z7225 u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7288 u118 118),(R u65 Z30 65)⟩,⟨(R Z914 u90 90),Z4656,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1942 38),(R Z5348 u86 86),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2691,(R (R Z6730 u4 4) u68 68),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z334 79),Z3847,(R (R Z7555 u88 88) u118 118),(R u79 Z334 79)⟩,⟨Z1087,(R (R Z4823 u26 26) u90 90),Z1087,Z1087⟩,⟨Z2143,(R (R Z5514 u26 26) u90 90),Z2143,Z2143⟩,⟨(R u113 Z2943 113),(R (R Z6808 u4 4) u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4133 u26 26) u90 90),Z7820,(R u79 Z539 79)⟩,⟨(R Z1389 u95 95),Z5051,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2340,(R Z5818 u103 103),Z2340,Z2340⟩,⟨(R u63 Z3128 63),(R Z6915 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z717,(R Z4340 u103 103),Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5222 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),Z6168,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3342,(R Z7092 u88 88),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R Z7401 u88 88),(R u65 Z71 65)⟩,⟨Z967,Z4734,Z967,Z967⟩,⟨Z2035,(R (R Z5391 u86 86) u103 103),Z2035,Z2035⟩,⟨(R u113 Z2745 113),(R (R Z6748 u4 4) u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3878,(R Z7683 u118 118),(R Z403 u88 88)⟩,⟨Z1153,(R Z4921 u86 86),Z1153,Z1153⟩,⟨(R u108 Z2173 108),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2994,(R (R Z6841 u4 4) u68 68),Z2994,Z2994⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4198 u26 26) u90 90),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u96 Z1439 96),(R (R Z5080 u86 86) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2358,(R (R Z5959 u4 4) u68 68),Z2358,Z2358⟩,⟨Z3182,(R Z6955 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4394 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1763 u102 102),(R Z5272 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2543 49),Z6280,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R Z7156 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3718,Z7471,(R u65 Z225 65)⟩,⟨(R Z996 u4 4),(R Z4768 u86 86),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z2055,(R Z5414 u86 86),Z2055,Z2055⟩,⟨(R u127 Z2834 127),(R (R (R Z6765 u4 4) u68 68) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3995 u26 26) u90 90),(R Z7752 u118 118),(R u65 Z447 65)⟩,⟨Z1192,(R Z4951 u86 86),Z1192,Z1192⟩,⟨(R u108 Z2217 108),(R (R Z5571 u26 26) u90 90),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3035 63),(R (R Z6862 u4 4) u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4254 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1483,(R (R Z5111 u26 26) u90 90),Z1483,Z1483⟩,⟨Z2384,(R (R Z6004 u4 4) u68 68),Z2384,Z2384⟩,⟨(R (R Z3227 u118 118) u128 128),Z6994,(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4415 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1839 u44 44),Z5303,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2597 49),Z6556,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,Z7198,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z284,Z3764,(R (R Z7520 u88 88) u118 118),Z284⟩,⟨Z1064,(R Z4793 u86 86),Z1064,Z1064⟩,⟨Z2112,Z5442,Z2112,Z2112⟩,⟨Z2884,(R (R Z6786 u4 4) u68 68),Z2884,Z2884⟩⟩,⟨⟨Z498,Z4064,(R Z7792 u118 118),Z498⟩,⟨(R Z1286 u90 90),Z4990,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2287 108),(R (R Z5761 u100 100) u103 103),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3096 u44 44),Z6884,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z693,(R Z4290 u86 86),Z693,Z693⟩,⟨Z1536,(R (R (R Z5194 u26 26) u86 86) u90 90),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6048 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7032 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4512,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1926 38),(R Z5326 u86 86),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2656,(R Z6711 u118 118),Z2656,Z2656⟩,⟨Z3538,Z7241,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7254,(R u65 Z19 65)⟩,⟨Z864,(R Z4576 u100 100),Z864,Z864⟩,⟨(R u38 Z1931 38),(R (R (R Z5333 u26 26) u86 86) u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2665,(R (R (R Z6717 u4 4) u68 68) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3794,(R Z7528 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1075,(R Z4798 u86 86),Z1075,Z1075⟩,⟨Z2122,(R Z5469 u100 100),Z2122,Z2122⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z6794 u4 4) u68 68) u88 88),(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R Z508 u90 90),(R Z4092 u103 103),(R Z7801 u118 118),(R Z508 u90 90)⟩,⟨Z1356,(R Z5020 u100 100),Z1356,Z1356⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5769 u100 100),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3106,(R Z6899 u118 118),Z3106,Z3106⟩⟩,⟨⟨Z702,(R Z4302 u86 86),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5202 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2476 u44 44),Z6088,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3267 63),Z7050,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R Z7310 u88 88),(R u1 Z40 1)⟩,⟨Z936,Z4684,Z936,Z936⟩,⟨(R u38 Z1950 38),(R Z5359 u86 86),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2698 u100 100),(R (R Z6736 u4 4) u68 68),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z356,Z3859,(R (R Z7564 u88 88) u118 118),Z356⟩,⟨Z1092,(R Z4864 u100 100),Z1092,Z1092⟩,⟨Z2154,(R (R Z5519 u26 26) u90 90),Z2154,Z2154⟩,⟨(R u113 Z2955 113),(R (R Z6819 u4 4) u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4152 u100 100),(R Z7832 u118 118),(R u79 Z551 79)⟩,⟨Z1402,Z5056,Z1402,Z1402⟩,⟨Z2347,(R Z5832 u103 103),Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z6934,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z723,(R (R Z4370 u26 26) u90 90),Z723,Z723⟩,⟨Z1712,(R (R Z5229 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2532 113),Z6219,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z7131,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R Z7421 u118 118),(R u65 Z126 65)⟩,⟨Z974,Z4748,Z974,Z974⟩,⟨Z2040,(R Z5401 u86 86),Z2040,Z2040⟩,⟨(R u38 Z2769 38),(R (R Z6753 u4 4) u68 68),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3883,Z7733,(R u1 Z411 1)⟩,⟨Z1171,Z4936,Z1171,Z1171⟩,⟨(R u108 Z2178 108),(R (R (R Z5559 u26 26) u90 90) u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3008,(R (R Z6847 u4 4) u68 68),Z3008,Z3008⟩⟩,⟨⟨(R u108 Z610 108),(R Z4214 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1464,(R Z5087 u86 86),Z1464,Z1464⟩,⟨(R u38 Z2363 38),(R (R Z5972 u4 4) u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3198,Z6972,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4404 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1784,(R Z5285 u103 103),Z1784,Z1784⟩,⟨(R u49 Z2548 49),(R Z6372 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,(R Z7170 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3733,(R Z7486 u118 118),(R u65 Z237 65)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4779,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z5419 u26 26) u90 90),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R Z2855 u103 103),(R (R Z6772 u4 4) u68 68),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z459,(R Z4020 u103 103),(R Z7764 u118 118),Z459⟩,⟨(R Z1203 u32 32),(R (R Z4967 u26 26) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2225 108),(R (R Z5578 u26 26) u90 90),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3051 127),(R (R Z6868 u4 4) u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4260 u26 26) u86 86) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1495 u95 95),(R Z5152 u100 100),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2395 u102 102),(R (R Z6016 u4 4) u68 68),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3235 63),Z7009,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4432 u100 100),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u38 Z1873 38),Z5311,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2621 113),Z6619,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3501,(R Z7204 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3561,Z7268,(R u65 Z23 65)⟩,⟨Z887,(R Z4624 u103 103),Z887,Z887⟩,⟨(R u38 Z1935 38),(R (R (R Z5337 u26 26) u86 86) u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2671,(R (R Z6722 u4 4) u68 68),Z2671,Z2671⟩⟩,⟨⟨(R u15 Z305 15),Z3827,(R Z7540 u88 88),(R u15 Z305 15)⟩,⟨Z1080,(R (R Z4814 u26 26) u90 90),Z1080,Z1080⟩,⟨Z2131,(R Z5487 u103 103),Z2131,Z2131⟩,⟨(R u49 Z2914 49),(R (R (R Z6798 u4 4) u68 68) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z512,Z4116,Z7807,Z512⟩,⟨Z1366,(R Z5034 u103 103),Z1366,Z1366⟩,⟨Z2301,(R Z5773 u100 100),Z2301,Z2301⟩,⟨(R u108 Z3113 108),Z6905,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z708,(R (R Z4313 u26 26) u90 90),Z708,Z708⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5207 u86 86),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u108 Z2491 108),Z6140,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3317,(R Z7080 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,Z7361,(R u1 Z44 1)⟩,⟨Z949,Z4710,Z949,Z949⟩,⟨Z2001,(R (R Z5376 u86 86) u100 100),Z2001,Z2001⟩,⟨(R u49 Z2706 49),(R (R Z6740 u4 4) u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z377,Z3863,Z7591,Z377⟩,⟨Z1096,Z4897,Z1096,Z1096⟩,⟨(R u108 Z2163 108),(R (R Z5525 u26 26) u90 90),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2965,(R (R Z6826 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z562,Z4172,(R Z7849 u118 118),Z562⟩,⟨(R u96 Z1425 96),Z5060,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2351,Z5851,Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R Z6946 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4381 u26 26) u90 90) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1730 38),(R (R Z5233 u26 26) u90 90),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2536 113),Z6232,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,Z7136,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,(R Z7442 u118 118),(R u65 Z130 65)⟩,⟨Z981,(R Z4752 u86 86),Z981,Z981⟩,⟨(R u38 Z2044 38),(R Z5406 u86 86),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2806,(R (R Z6757 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3976,Z7742,(R u1 Z424 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4942 u86 86) u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2182,(R (R (R Z5563 u26 26) u90 90) u103 103),Z2182,Z2182⟩,⟨(R Z3015 u90 90),(R (R Z6852 u4 4) u68 68),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z620 15),Z4228,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1470,Z5099,Z1470,Z1470⟩,⟨Z2367,(R (R Z5991 u4 4) u68 68),Z2367,Z2367⟩,⟨Z3209,Z6982,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4408 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5291 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2569 113),(R (R Z6395 u88 88) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,Z7177,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),Z3756,(R Z7502 u88 88),(R u38 Z256 38)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4784 u86 86),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2084,(R (R Z5425 u26 26) u90 90),Z2084,Z2084⟩,⟨Z2874,(R (R (R Z6779 u4 4) u68 68) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R Z482 u26 26),Z4036,(R Z7768 u118 118),(R Z482 u26 26)⟩,⟨Z1235,(R (R Z4973 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u108 Z2272 108),(R (R Z5582 u26 26) u90 90),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3063 127),(R (R Z6873 u4 4) u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z678,(R (R Z4273 u86 86) u100 100),Z678,Z678⟩,⟨Z1500,(R Z5167 u103 103),Z1500,Z1500⟩,⟨(R Z2399 u102 102),(R (R (R Z6024 u4 4) u68 68) u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3241 63),Z7015,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z791 79),Z4468,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1891,(R (R Z5317 u86 86) u100 100),Z1891,Z1891⟩,⟨(R u113 Z2632 113),Z6660,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3512,(R Z7212 u88 88),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R Z7276 u118 118),(R u65 Z27 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4638 u103 103),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u38 Z1939 38),(R (R Z5344 u86 86) u103 103),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2684,(R (R Z6727 u4 4) u68 68),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z320 15),Z3831,(R Z7548 u88 88),(R u15 Z320 15)⟩,⟨Z1084,(R (R Z4820 u26 26) u90 90),Z1084,Z1084⟩,⟨Z2136,(R (R Z5509 u26 26) u90 90),Z2136,Z2136⟩,⟨(R u49 Z2930 49),(R (R (R Z6803 u4 4) u68 68) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4128 u86 86),(R Z7815 u118 118),(R u15 Z519 15)⟩,⟨Z1375,Z5048,Z1375,Z1375⟩,⟨Z2327,(R Z5784 u100 100),Z2327,Z2327⟩,⟨(R u63 Z3125 63),Z6910,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z714,Z4320,Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5218,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6164 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7088 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,Z7382,(R u65 Z68 65)⟩,⟨Z964,Z4724,Z964,Z964⟩,⟨(R u38 Z2032 38),(R (R Z5380 u86 86) u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2739 113),(R (R Z6745 u4 4) u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z394,Z3874,Z7670,Z394⟩,⟨Z1129,(R Z4911 u100 100),Z1129,Z1129⟩,⟨Z2167,(R (R Z5530 u26 26) u90 90),Z2167,Z2167⟩,⟨(R Z2989 u26 26),(R (R (R Z6837 u4 4) u68 68) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4192 u86 86),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1429,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1429,Z1429⟩,⟨Z2355,(R (R Z5955 u4 4) u68 68),Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R Z6951 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4390 u26 26) u90 90) u103 103),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5246,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),Z6264,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3433,Z7151,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3708,(R Z7459 u118 118),(R u1 Z201 1)⟩,⟨(R Z991 u4 4),Z4761,(R Z991 u4 4),(R Z991 u4 4)⟩,⟨Z2048,(R Z5411 u86 86),Z2048,Z2048⟩,⟨(R u63 Z2815 63),(R (R (R Z6762 u4 4) u68 68) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3992,Z7747,(R u65 Z440 65)⟩,⟨Z1186,(R Z4948 u86 86),Z1186,Z1186⟩,⟨(R Z2211 u44 44),(R (R Z5568 u26 26) u90 90),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3024 63),(R (R Z6859 u4 4) u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4242,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,(R (R (R Z5107 u26 26) u90 90) u103 103),Z1480,Z1480⟩,⟨Z2378,(R (R Z5999 u4 4) u68 68),Z2378,Z2378⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z6990 u118 118),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4412 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1821,Z5296,Z1821,Z1821⟩,⟨(R u113 Z2576 113),Z6540,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3488,Z7191,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u38 Z263 38),Z3761,(R Z7512 u88 88),(R u38 Z263 38)⟩,⟨Z1046,(R (R Z4789 u86 86) u100 100),Z1046,Z1046⟩,⟨Z2107,(R (R Z5429 u26 26) u90 90),Z2107,Z2107⟩,⟨Z2881,(R (R Z6783 u4 4) u68 68),Z2881,Z2881⟩⟩,⟨⟨Z486,Z4056,(R Z7780 u118 118),Z486⟩,⟨(R Z1282 u90 90),(R (R Z4977 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2280 108),(R (R Z5586 u26 26) u90 90),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3092 u44 44),(R (R (R Z6881 u4 4) u68 68) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z690,(R (R Z4284 u86 86) u103 103),Z690,Z690⟩,⟨Z1520,Z5191,Z1520,Z1520⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6035,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z7021,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4496,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5323 u86 86),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2636 113),Z6691,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R Z7236 u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7290 u118 118),(R u65 Z31 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4660,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u38 Z1943 38),(R Z5349 u86 86),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2694 u100 100),(R (R Z6731 u4 4) u68 68),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3848,(R Z7556 u88 88),(R u79 Z340 79)⟩,⟨Z1088,(R (R Z4824 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2144,(R (R Z5515 u26 26) u90 90),Z2144,Z2144⟩,⟨(R u113 Z2946 113),(R (R Z6810 u4 4) u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4134 u26 26) u90 90),(R Z7821 u118 118),(R u79 Z543 79)⟩,⟨(R Z1390 u95 95),Z5052,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2342,(R Z5823 u103 103),Z2342,Z2342⟩,⟨(R u63 Z3137 63),Z6916,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z718,Z4348,Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5223 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),Z6172,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3345,(R (R Z7093 u88 88) u118 118),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R Z7404 u88 88),Z88⟩,⟨Z969,(R Z4735 u86 86),Z969,Z969⟩,⟨Z2036,(R (R Z5393 u86 86) u103 103),Z2036,Z2036⟩,⟨(R Z2750 u118 118),(R (R Z6749 u4 4) u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3879,(R Z7685 u118 118),(R (R Z404 u68 68) u88 88)⟩,⟨Z1154,(R (R Z4923 u26 26) u90 90),Z1154,Z1154⟩,⟨(R u108 Z2174 108),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2997,(R (R Z6842 u4 4) u68 68),Z2997,Z2997⟩⟩,⟨⟨Z594,(R (R Z4199 u26 26) u90 90),Z594,Z594⟩,⟨Z1440,(R Z5083 u86 86),Z1440,Z1440⟩,⟨(R u38 Z2359 38),(R (R Z5960 u4 4) u68 68),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3188,(R Z6956 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4395 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5273 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z6284,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3439,Z7159,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3719,(R Z7472 u118 118),(R u65 Z226 65)⟩,⟨Z998,Z4769,Z998,Z998⟩,⟨Z2076,(R Z5415 u86 86),Z2076,Z2076⟩,⟨(R u127 Z2837 127),(R (R Z6767 u4 4) u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3996 u26 26) u90 90),Z7753,(R u65 Z449 65)⟩,⟨Z1194,(R (R Z4952 u26 26) u90 90),Z1194,Z1194⟩,⟨(R u108 Z2218 108),(R (R Z5572 u26 26) u90 90),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3037 63),(R (R Z6863 u4 4) u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4256 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R (R Z5112 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2386,(R (R Z6007 u4 4) u68 68),Z2386,Z2386⟩,⟨(R (R Z3229 u118 118) u128 128),Z6997,(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4416 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5304,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u49 Z2598 49),(R Z6564 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,Z7199,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z294 u86 86),Z3765,(R Z7523 u88 88),(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),(R Z4794 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2113,(R Z5444 u100 100),Z2113,Z2113⟩,⟨Z2885,(R (R Z6789 u4 4) u68 68),Z2885,Z2885⟩⟩,⟨⟨Z500,(R (R Z4068 u26 26) u90 90),Z7793,Z500⟩,⟨Z1287,Z4998,Z1287,Z1287⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5762 u100 100) u103 103),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3097 u44 44),(R Z6887 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z694,(R Z4292 u86 86),Z694,Z694⟩,⟨(R u96 Z1542 96),(R Z5195 u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6056,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z7033,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4560 u100 100) u103 103),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1927 38),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2658,(R (R Z6713 u4 4) u68 68),Z2658,Z2658⟩,⟨Z3539,(R Z7246 u118 118),Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33939 ok33939)
