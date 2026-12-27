import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s23842 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 107214866743354) (lf 155653) (lf 155653)) (node (lf 128104447402121) (lf 9150666019036560490540) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510330785941) (lf 108858899480588) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599027) (lf 990900776921169990) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624270987) (lf 837748700360425488) (lf 13624270987) (lf 13624270987)) (node (lf 63225878437907) (lf 1135024762163822678) (lf 63225878437907) (lf 63225878437907)) (node (lf 778327) (lf 9003056024455457079316) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 3691192343) (lf 9150341751067296202780) (lf 3691192343) (lf 3691192343)) (node (lf 4094124085) (lf 1098953083653816328) (lf 4094124085) (lf 4094124085)) (node (lf 136904835915945) (lf 1044926380263669798) (lf 136904835915945) (lf 136904835915945)) (lf 3211591)) (node (node (lf 1237135) (lf 1134999473396023336) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 738671705165299724) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867109) (lf 1044932977064706098) (lf 68727597867109) (lf 68727597867109)) (lf 107212048171024))) (node (node (node (lf 872488965) (lf 1117010368419266646) (lf 872488965) (lf 872488965)) (node (lf 12550758539) (lf 131948912115764) (lf 12550758539) (lf 12550758539)) (node (lf 9076798001593970114710) (lf 738671707312914452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067245789)) (node (node (lf 13892722831) (lf 756690501989793816) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 103360468844556) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990887) (lf 1044925280483147812) (lf 1990887) (lf 1990887)) (lf 3375389)) (node (node (lf 6107144219) (lf 954848888547082268) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 747672309497905160) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846250187) (lf 1044932977064558640) (lf 16846250187) (lf 16846250187)) (lf 3490139)) (node (node (lf 352291) (lf 8855392010868080934952) (lf 352291) (lf 352291)) (node (lf 7315628045) (lf 990882084149297164) (lf 7315628045) (lf 7315628045)) (node (lf 1135043461982863588) (lf 108863999754308) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 756694358065217564))) (node (node (node (lf 2617319431) (lf 6198808649475800924176) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 1135007169977581622) (lf 59926672416805) (lf 59926672416805)) (node (lf 8191345281055680184474) (lf 6936777493816350752788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1007735)) (node (node (lf 3422724115) (lf 954857684640038936) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 97863783407666) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852564517) (lf 1098979475154960420) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 51129237020685) (lf 1134992876326420508) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 1098953083654111240) (lf 565315) (lf 565315)) (node (lf 16175194319) (lf 111055641018416) (lf 16175194319) (lf 16175194319)) (lf 3285391)) (node (node (lf 1026915284316102818) (lf 94562832252972) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1728595) (lf 115454224236556) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 1098999267706437724) (lf 16577880279) (lf 16577880279)) (lf 927848736896958504))) (node (node (node (lf 40134926082057) (lf 774698304234946576) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040419495) (lf 981902372551442504) (lf 16040419495) (lf 16040419495)) (node (lf 68725987057693) (lf 909808493555908628) (lf 68725987057693) (lf 68725987057693)) (lf 8658067553)) (node (node (lf 46732801155093) (lf 116554675683352) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104750433446281242) (lf 120953527591004) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16040911015) (lf 909817291930681380) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 990895282853224602) (lf 7600833269868454576168) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127008023109831) (lf 909801896486141960) (lf 127008023109831) (lf 127008023109831)) (node (lf 140753663541480) (lf 1098999263142838320) (lf 140753663541480) (lf 140753663541480)) (lf 3391869)) (node (node (lf 22542605918217) (lf 954857684640268332) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929206034056095482002) (lf 103358656905228) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130745) (lf 108858899480644) (lf 16712130745) (lf 16712130745)) (lf 113262784528436)))) (node (node (node (node (lf 1204357) (lf 113262784528456) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 100060390408244) (lf 128105521160329) (lf 128105521160329)) (node (lf 16443416725) (lf 111057922768908) (lf 16443416725) (lf 16443416725)) (node (lf 16846315739) (lf 1098987168515063878) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140957195) (lf 79171280240656) (lf 1140957195) (lf 1140957195)) (node (lf 133603213631667) (lf 1135039055815114848) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827023) (lf 8560036937906308562980) (lf 1827023) (lf 1827023)) (lf 3326217)) (node (node (lf 14429642899) (lf 6862963500321660567580) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 6125057697579801018376) (lf 33539064504365) (lf 33539064504365)) (node (lf 136905372803241) (lf 93465736511530) (lf 136905372803241) (lf 136905372803241)) (lf 3359055)) (node (node (lf 270365) (lf 7822257249148155150376) (lf 270365) (lf 270365)) (node (lf 1053955576127045770) (lf 81368424022028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727329169461) (lf 891810590002561074) (lf 68727329169461) (lf 68727329169461)) (lf 107213658325016))) (node (node (node (lf 1409392645) (lf 131954482479200) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 116554675683380) (lf 1417261) (lf 1417261)) (node (lf 16644751572) (lf 8560027921910960783380) (lf 16644751572) (lf 16644751572)) (lf 141304224719037)) (node (node (lf 1187857) (lf 85768349646872) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 115455096930316) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925315) (lf 6936777502612443775012) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 10537361555) (lf 1116978477548339228) (lf 10537361555) (lf 10537361555)) (node (lf 139100905906333) (lf 765686708007419912) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129722712109) (lf 12348588080) (lf 62129722712109) (lf 62129722712109)) (lf 3440993)) (node (node (lf 1400995) (lf 981877084186689576) (lf 1400995) (lf 1400995)) (node (lf 16040714443) (lf 91262686642188) (lf 16040714443) (lf 16040714443)) (node (lf 1135043461982748884) (lf 127555697705028) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 107212853280796))) (node (node (node (lf 10134560903) (lf 702640713149677584) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 1080966172667084858) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510321755) (lf 9002812830075578630164) (lf 6510321755) (lf 6510321755)) (lf 2105595)) (node (node (lf 10403094675) (lf 1135001672419213336) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685277862) (lf 14966784108) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16443547813) (lf 891802890871013412) (lf 16443547813) (lf 16443547813)) (lf 3195179)) (node (node (lf 85837127537679366701088780) (lf 9150539909450900865052) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 801715507710803976) (lf 1663171) (lf 1663171)) (node (lf 16040911055) (lf 7248314416) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 1368103) (lf 1116987273641361452) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 134148203610124) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577650871) (lf 909830483788464188) (lf 16577650871) (lf 16577650871)) (lf 1116999921246863400))) (node (node (node (lf 92918464454789) (lf 7822194185559232315408) (lf 92918464454789) (lf 92918464454789)) (node (lf 15973302414) (lf 136347495694408) (lf 15973302414) (lf 15973302414)) (node (lf 8389369885) (lf 81371108769812) (lf 8389369885) (lf 8389369885)) (lf 1056889)) (node (node (lf 83418980840616371454885892) (lf 1117024657037197336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001394393267) (lf 738665108095467528) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076870068535266164902) (lf 1044925280752042020) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193)) (node (node (lf 270351) (lf 8855211866882985787432) (lf 270351) (lf 270351)) (node (lf 1035941177349128326) (lf 74774039003144) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577896691) (lf 101167015690290) (lf 16577896691) (lf 16577896691)) (lf 3359103)) (node (node (lf 57727112241161) (lf 1135001672419442732) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995624981) (lf 103361341259788) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114409) (lf 1098989367538040900) (lf 16712114409) (lf 16712114409)) (lf 131954482479156)))) (node (node (node (node (lf 1204359) (lf 113262784675918) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468488) (lf 102259413696564) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 65426781003847) (lf 120953527566348) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846119099) (lf 990907373990936658) (lf 16846119099) (lf 16846119099))) (node (node (lf 3020038157) (lf 8855391997673941401616) (lf 3020038157) (lf 3020038157)) (node (lf 1089971177395601554) (lf 74774039224328) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1585337444088922144) (lf 765702103854563364) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3178773)) (node (node (lf 963870385950048390) (lf 774704904257503260) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860061) (lf 738665110243147784) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117020816129425576) (lf 891806189405896746) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3277139)) (node (node (lf 6509830169) (lf 9297996775047603634216) (lf 6509830169) (lf 6509830169)) (node (lf 7315480645) (lf 1098959680723648524) (lf 7315480645) (lf 7315480645)) (node (lf 139104933028083) (lf 990889781804892210) (lf 139104933028083) (lf 139104933028083)) (lf 13086818328))) (node (node (node (lf 4630683653) (lf 1135039060579942512) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 131948912312372) (lf 59926672416811) (lf 59926672416811)) (node (lf 1794139) (lf 846758097833033748) (lf 1794139) (lf 1794139)) (lf 1153060609606975676)) (node (node (lf 10035244966473436872716) (lf 92363808899096) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1499191) (lf 134148203995148) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 9002812838871671652388) (lf 7315726437) (lf 7315726437)) (lf 3178789)) (node (node (lf 12550627475) (lf 9297978754052024352796) (lf 12550627475) (lf 12550627475)) (node (lf 1135011022429847708) (lf 101164196954120) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7584194605) (lf 120958627840048) (lf 7584194605) (lf 7584194605)) (lf 3539297)) (node (node (lf 88253503491431971867082756) (lf 1080956277062631464) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092016033906830) (lf 846770192460890124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 1044943977549987910) (lf 8121147479) (lf 8121147479)) (lf 1116999920441557020))) (node (node (node (lf 13355835527) (lf 6715371526736136437776) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059301) (lf 981886979791339578) (lf 103915460059301) (lf 103915460059301)) (node (lf 8389369947) (lf 945857086750343188) (lf 8389369947) (lf 8389369947)) (lf 2056439)) (node (node (lf 14161207443) (lf 131948911951896) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297257) (lf 115455096930372) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047274535) (lf 1044925280483311652) (lf 7047274535) (lf 7047274535)) (lf 3244337)) (node (node (lf 121506572230805) (lf 8855419025868775440412) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 891813890416492552) (lf 1630279) (lf 1630279)) (node (lf 62129722695729) (lf 108858899480624) (lf 62129722695729) (lf 62129722695729)) (lf 3375481)) (node (node (lf 11342766215) (lf 7822239236948668891180) (lf 11342766215) (lf 11342766215)) (node (lf 120410819158163) (lf 103366441533452) (lf 120410819158163) (lf 120410819158163)) (node (lf 1693419988264583272) (lf 8560181066288524214332) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 94568939323436))) (node (node (node (lf 92368171745412) (lf 9150359758868735950864) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583703085) (lf 1135043453861691464) (lf 7583703085) (lf 7583703085)) (node (lf 139103053717661) (lf 8117477200926966628372) (lf 139103053717661) (lf 139103053717661)) (lf 17249050873)) (node (node (lf 85771907383428) (lf 6715371533333206204444) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109995) (lf 846751500762972168) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642281) (lf 91264028901414) (lf 66528037642281) (lf 66528037642281)) (lf 3522881)) (node (node (lf 10551960966120767406094) (lf 837761893560385576) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 40136939708425) (lf 9002902895471056437256) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880275) (lf 101167016017970) (lf 16577880275) (lf 16577880275)) (lf 13086654499)) (node (node (lf 57727649128457) (lf 8855392013067104190508) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327672045637) (lf 115454224400396) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249018041) (lf 1098993765584617540) (lf 17249018041) (lf 17249018041)) (lf 878304194132918326)))) (node (node (node (node (lf 1335435) (lf 116554675683395) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 1116994970222805044) (lf 12550774955) (lf 12550774955)) (node (lf 16577650899) (lf 738671705970737172) (lf 16577650899) (lf 16577650899)) (node (lf 68727329366077) (lf 1098999263142969436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5301739535) (lf 1116971880478933008) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834773) (lf 93464864047116) (lf 33538661834773) (lf 33538661834773)) (node (lf 1925349) (lf 90164517273636) (lf 1925349) (lf 1925349)) (lf 3375385)) (node (node (lf 1261025489527685128) (lf 819740897712701468) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4094009373) (lf 738665112927502344) (lf 4094009373) (lf 4094009373)) (node (lf 7315742763) (lf 8560181056392919564330) (lf 7315742763) (lf 7315742763)) (lf 3490135)) (node (node (lf 10805813393) (lf 1116985074618269736) (lf 10805813393) (lf 10805813393)) (node (lf 7315480589) (lf 846766893925957644) (lf 7315480589) (lf 7315480589)) (node (lf 139104933028053) (lf 891816092660973628) (lf 139104933028053) (lf 139104933028053)) (lf 13087014936))) (node (node (node (lf 11074183301) (lf 774698303697911824) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723179) (lf 1135039055815114804) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510733373595) (lf 990873288056373268) (lf 121510733373595) (lf 121510733373595)) (lf 1153060609204125884)) (node (node (lf 10805715081) (lf 1116985074618007576) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 91265841004582) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852630117) (lf 909828290805055524) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 14698373275) (lf 9150422815860589019164) (lf 14698373275) (lf 14698373275)) (node (lf 175930450870304) (lf 945830694041813000) (lf 175930450870304) (lf 175930450870304)) (node (lf 7584211023) (lf 103358656905264) (lf 7584211023) (lf 7584211023)) (lf 3211625)) (node (node (lf 95119098552453) (lf 9298239969427482083368) (lf 95119098552453) (lf 95119098552453)) (node (lf 16107815056) (lf 103358119936012) (lf 16107815056) (lf 16107815056)) (node (lf 16712130803) (lf 111063023321162) (lf 16712130803) (lf 16712130803)) (lf 774711499381112872))) (node (node (node (lf 1122313) (lf 756683908678221840) (lf 1122313) (lf 1122313)) (node (lf 12617883818) (lf 116554675683400) (lf 12617883818) (lf 12617883818)) (node (lf 68725987057749) (lf 846758098370002964) (lf 68725987057749) (lf 68725987057749)) (lf 1153058960071049438)) (node (node (lf 7748434236364146507923) (lf 116553870278680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475176) (lf 134148203995204) (lf 136351858475176) (lf 136351858475176)) (node (lf 16577798375) (lf 8117459195324550135844) (lf 16577798375) (lf 16577798375)) (lf 3359031)) (node (node (lf 121508719763613) (lf 774711498374479912) (lf 121508719763613) (lf 121508719763613)) (node (lf 98530627489893313900199942) (lf 846751501300236296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13577380161132323209264) (lf 1098989367538040880) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3539321)) (node (node (lf 15503646887) (lf 9150404810258172526636) (lf 15503646887) (lf 15503646887)) (node (lf 8929206034056162730178) (lf 120958627840012) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130805) (lf 1044938474891575356) (lf 16712130805) (lf 16712130805)) (lf 1116999921515298860))) (node (node (node (lf 2885787659) (lf 954842291477315600) (lf 2885787659) (lf 2885787659)) (node (lf 7583703057) (lf 1080980466318442580) (lf 7583703057) (lf 7583703057)) (node (lf 138553297944732) (lf 8560280123490093989908) (lf 138553297944732) (lf 138553297944732)) (lf 3162371)) (node (node (lf 116558702747780) (lf 7895963154052764991516) (lf 116558702747780) (lf 116558702747780)) (node (lf 1126003273486450842) (lf 945830694041518088) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 108807456308923179341512744) (lf 101166210383910) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260741)) (node (node (lf 1826977) (lf 981877083783725096) (lf 1826977) (lf 1826977)) (node (lf 1477237857281687560) (lf 990866692060708872) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16309182643) (lf 891810587452407858) (lf 16309182643) (lf 16309182643)) (lf 878301992559493136)) (node (node (lf 92919941079177) (lf 981879283209945132) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832804051) (lf 134148203773964) (lf 14832804051) (lf 14832804051)) (node (lf 8389615707) (lf 127550597431364) (lf 8389615707) (lf 8389615707)) (lf 107214598307894))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080971125435793466) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 9298239971626505338924) (lf 101716168319113) (lf 101716168319113)) (node (lf 134704470319253) (lf 1098987168514752524) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599019) (lf 9003002008747719229510) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476885643) (lf 954842291477479440) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 1080983764853325914) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778319) (lf 1098959680724369428) (lf 778319) (lf 778319)) (lf 3178761)) (node (node (lf 5838675991) (lf 9297915703657241051164) (lf 5838675991) (lf 5838675991)) (node (lf 4094124077) (lf 6051198663690790535176) (lf 4094124077) (lf 4094124077)) (node (lf 136905372803301) (lf 101166478655530) (lf 136905372803301) (lf 136905372803301)) (lf 3293511)) (node (node (lf 999887088542466190) (lf 819747495990444072) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 129207314768011) (lf 81367081844748) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727597867093) (lf 97863783186482) (lf 68727597867093) (lf 68727597867093)) (lf 1080971122617221136))) (node (node (node (lf 1409359877) (lf 1135024766928781398) (lf 1409359877) (lf 1409359877)) (node (lf 15772115115) (lf 138546787188788) (lf 15772115115) (lf 15772115115)) (node (lf 16711868629) (lf 7305649324896429572116) (lf 16711868629) (lf 16711868629)) (lf 139105067245757)) (node (node (lf 1171595) (lf 774704900767711256) (lf 1171595) (lf 1171595)) (node (lf 33538661720085) (lf 6375899148) (lf 33538661720085) (lf 33538661720085)) (node (lf 1892547) (lf 90167201628196) (lf 1892547) (lf 1892547)) (lf 3391773)) (node (node (lf 3959644179) (lf 981870486713958428) (lf 3959644179) (lf 3959644179)) (node (lf 103916399599773) (lf 8560036922513145774088) (lf 103916399599773) (lf 103916399599773)) (node (lf 16846250155) (lf 97863783039024) (lf 16846250155) (lf 16846250155)) (lf 3318163)) (node (node (lf 417827) (lf 9150539916047970631720) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 1044925280483049484) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863572) (lf 111063023042628) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 774708756574732316))) (node (node (node (lf 4764803079) (lf 6346382602065745772560) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 954863183003811894) (lf 33538393350157) (lf 33538393350157)) (node (lf 9224371956933029675162) (lf 801722102096216084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007727)) (node (node (lf 5570207763) (lf 94564442800152) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 12348809284) (lf 135801968418983) (lf 135801968418983)) (node (lf 6778560549) (lf 8560136017098110894116) (lf 6778560549) (lf 6778560549)) (lf 3309863)) (node (node (lf 51131384569877) (lf 8043735265026314502172) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 828760197098258440) (lf 581699) (lf 581699)) (node (lf 1974511) (lf 115454224400432) (lf 1974511) (lf 1974511)) (lf 3457393)) (node (node (lf 8412490009117514285188) (lf 954857684640104492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 102158438020456222141603906) (lf 120952453464076) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 127555697737832) (lf 16577880247) (lf 16577880247)) (lf 963877533915988008))) (node (node (node (lf 79790579942186610048679940) (lf 6715389541134645952528) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040419471) (lf 117654187327560) (lf 16040419471) (lf 16040419471)) (node (lf 8389369941) (lf 945837291111743508) (lf 8389369941) (lf 8389369941)) (lf 1056893)) (node (node (lf 46732801187861) (lf 1080980466318344216) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104750433446215706) (lf 127550597431391) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16577781959) (lf 8117513238520078680100) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 990895282651873428) (lf 7822194198753371848744) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 118211393151111) (lf 945830694041976840) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679251) (lf 127550597431344) (lf 7852679251) (lf 7852679251)) (lf 3416479)) (node (node (lf 57727112241189) (lf 94564443029548) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 909830483788398604) (lf 1744981) (lf 1744981)) (node (lf 141303956283625) (lf 1098987168514752580) (lf 141303956283625) (lf 141303956283625)) (lf 117660831105076)))) (node (node (node (node (lf 1335429) (lf 117660831105096) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 954863182198259764) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 134705007206549) (lf 1098989367538040844) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315707) (lf 945866979670638666) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946263563) (lf 1080943082922901520) (lf 1946263563) (lf 1946263563)) (node (lf 133603213598867) (lf 9298276037806919712880) (lf 133603213598867) (lf 133603213598867)) (node (lf 1585337444088922204) (lf 9002758795676143108132) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3178765)) (node (node (lf 12282159239) (lf 774704902646890524) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 738665108900970504) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117024664621465828) (lf 1098971775351783466) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490127)) (node (node (lf 6509830173) (lf 837761896110571560) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 891794094777597964) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 64328208916533) (lf 9002902918560800620594) (lf 64328208916533) (lf 64328208916533)) (lf 107213926793240))) (node (node (node (lf 2483134469) (lf 136352529055840) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1080980466318344244) (lf 26941055131685) (lf 26941055131685)) (node (lf 16644751572) (lf 9002749779680795328532) (lf 16644751572) (lf 16644751572)) (lf 141304224522429)) (node (node (lf 26939175837705) (lf 1080949679992307736) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363716799950764785700) (lf 120952655151116) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1990851) (lf 801730898189238308) (lf 1990851) (lf 1990851)) (lf 3440927)) (node (node (lf 10537361547) (lf 1134992876326256668) (lf 10537361547) (lf 10537361547)) (node (lf 103916332482716) (lf 7305676339897124077576) (lf 103916332482716) (lf 103916332482716)) (node (lf 68726792478765) (lf 108863999754288) (lf 68726792478765) (lf 68726792478765)) (lf 3473761)) (node (node (lf 1466531) (lf 8855419032465845207080) (lf 1466531) (lf 1466531)) (node (lf 13893197967) (lf 101166210138124) (lf 13893197967) (lf 13893197967)) (node (lf 2023543) (lf 12348915780) (lf 2023543) (lf 2023543)) (lf 963877533110681628))) (node (node (node (lf 11208302727) (lf 9297861653864642740240) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 1135009369000837178) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725987057755) (lf 846777894948012052) (lf 68725987057755) (lf 68725987057755)) (lf 2105591)) (node (node (lf 12013707411) (lf 4832264216) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685277846) (lf 103360468910140) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 134155989721252) (lf 909817289648930852) (lf 134155989721252) (lf 134155989721252)) (lf 3309867)) (node (node (lf 85837127663781805736280084) (lf 9298113862040845713436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 9002812823478508863496) (lf 1728707) (lf 1728707)) (node (lf 1958119) (lf 134148203774000) (lf 1958119) (lf 1958119)) (lf 3277173)) (node (node (lf 10847144912192706764834) (lf 1135001672419278892) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 120410953392339) (lf 101167015542796) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 990895278289092668) (lf 2039929) (lf 2039929)) (lf 1135014319756378152))) (node (node (node (lf 756683911430455428) (lf 8043555114444149587984) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15973269646) (lf 138546787385416) (lf 15973269646) (lf 15973269646)) (node (lf 139103053766869) (lf 1098959680724041748) (lf 139103053766869) (lf 139103053766869)) (lf 8657969249)) (node (node (lf 83418980840616371656237060) (lf 1135039055815114776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916399583387) (lf 747672307484426248) (lf 103916399583387) (lf 103916399583387)) (node (lf 1908841) (lf 9003056033251550101540) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 221207) (lf 9150359772062875484200) (lf 221207) (lf 221207)) (node (lf 1035945575395639430) (lf 1098953083654275080) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846332147) (lf 891813893235064882) (lf 16846332147) (lf 16846332147)) (lf 3383707)) (node (node (lf 26940786647049) (lf 927836087681400876) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327135158341) (lf 1098981670956531724) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114361) (lf 990907372917112900) (lf 16712114361) (lf 16712114361)) (lf 136350381572148)))) (node (node (node (node (lf 1335431) (lf 1080977173353726030) (lf 1335431) (lf 1335431)) (node (lf 1044936279962452104) (lf 954865381221548084) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12618104422856248672278) (lf 1098999263142838284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 9003002015344788996178) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3020136461) (lf 963849491537641488) (lf 3020136461) (lf 3020136461)) (node (lf 1089973376418857106) (lf 81370235961356) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 942187) (lf 801730896981262372) (lf 942187) (lf 942187)) (lf 3277077)) (node (node (lf 18143619751945) (lf 8855211860285916020764) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074925) (lf 7305649318299359805448) (lf 4094074925) (lf 4094074925)) (node (lf 1117024664621465768) (lf 990885382684442666) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342675)) (node (node (lf 270353) (lf 954855485617012776) (lf 270353) (lf 270353)) (node (lf 5033730061) (lf 765702099425329164) (lf 5033730061) (lf 5033730061)) (node (lf 136905641320661) (lf 9003056040948131495986) (lf 136905641320661) (lf 136905641320661)) (lf 117658683621400))) (node (node (node (lf 4630814725) (lf 1135043458626453624) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 136347495694388) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357895706) (lf 81368424251412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872513900345000124)) (node (node (lf 10035244966473436872712) (lf 954855485616750616) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1396146124410372118) (lf 81370236354580) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 7852597349) (lf 846777896021753892) (lf 7852597349) (lf 7852597349)) (lf 3195173)) (node (node (lf 14698111123) (lf 837755297430192156) (lf 14698111123) (lf 14698111123)) (node (lf 138551150084252) (lf 74771354484744) (lf 138551150084252) (lf 138551150084252)) (node (lf 8389500973) (lf 127555697705008) (lf 8389500973) (lf 8389500973)) (lf 3162467)) (node (node (lf 88255274378863047984037892) (lf 1116985074618466344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16174932113) (lf 93463052107788) (lf 16174932113) (lf 16174932113)) (node (lf 8121147447) (lf 108864000065606) (lf 8121147447) (lf 8121147447)) (lf 1135014318951071772))) (node (node (node (lf 11208417415) (lf 6862945479326081286160) (lf 11208417415) (lf 11208417415)) (node (lf 103365704237220) (lf 1080966172667281466) (lf 103365704237220) (lf 103365704237220)) (node (lf 6241869853) (lf 1044936278552674324) (lf 6241869853) (lf 6241869853)) (lf 2056431)) (node (node (lf 12013756563) (lf 136347495333912) (lf 12013756563) (lf 12013756563)) (node (lf 12416630952) (lf 120952655151172) (lf 12416630952) (lf 12416630952)) (node (lf 7986798663) (lf 90167201792036) (lf 7986798663) (lf 7986798663)) (lf 3162419)) (node (node (lf 121508719730843) (lf 1080949679992864796) (lf 121508719730843) (lf 121508719730843)) (node (lf 47834058006599) (lf 1044936277747367944) (lf 47834058006599) (lf 47834058006599)) (node (lf 13577380161132323242088) (lf 1098987168514752560) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3424633)) (node (node (lf 15503532199) (lf 8043600165833586163756) (lf 15503532199) (lf 15503532199)) (node (lf 133604958691475) (lf 12348588044) (lf 133604958691475) (lf 133604958691475)) (node (lf 1693423836756623464) (lf 8117477222917199183932) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 107213927022636))) (node (node (node (lf 92368641532038) (lf 9297933711458680799248) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288670225) (lf 981897974907617358) (lf 3288670225) (lf 3288670225)) (node (lf 138553297944788) (lf 909808495837659156) (lf 138553297944788) (lf 138553297944788)) (lf 17249050865)) (node (node (lf 116558702747794) (lf 6862945485923151052828) (lf 116558702747794) (lf 116558702747794)) (node (lf 138001260044443) (lf 74771354189832) (lf 138001260044443) (lf 138001260044443)) (node (lf 62129453998121) (lf 1044926379994775590) (lf 62129453998121) (lf 62129453998121)) (lf 3547567)) (node (node (lf 1319067) (lf 92363808997416) (lf 1319067) (lf 1319067)) (node (lf 57729259986953) (lf 8117477194329896861704) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880243) (lf 1098979476094484530) (lf 16577880243) (lf 16577880243)) (lf 107212047581200)) (node (node (lf 10920940892388331929608) (lf 9150539918246993887276) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 51132995510293) (lf 120952453627916) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712016057) (lf 1044956066809086020) (lf 16712016057) (lf 16712016057)) (lf 107214598111286)))) (node (node (node (node (lf 1597579) (lf 981902379597906006) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 1135009369000722484) (lf 11611234443) (lf 11611234443)) (node (lf 14430134423) (lf 6567779561946705330196) (lf 14430134423) (lf 14430134423)) (lf 114852675792889672658419772)) (node (node (lf 9731956875) (lf 1134986279256850448) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299827) (lf 97862910623756) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990885) (lf 891802890870849572) (lf 1990885) (lf 1990885)) (lf 3424537)) (node (node (lf 1261025489527668744) (lf 837755296490618908) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8389107757) (lf 9002749773083725561864) (lf 8389107757) (lf 8389107757)) (node (lf 7181262891) (lf 101167015542832) (lf 7181262891) (lf 7181262891)) (lf 3539287)) (node (node (lf 10805805200) (lf 1134999473396187176) (lf 10805805200) (lf 10805805200)) (node (lf 7315628101) (lf 90164517175308) (lf 7315628101) (lf 7315628101)) (node (lf 136905641205973) (lf 1044938479991849020) (lf 136905641205973) (lf 136905641205973)) (lf 131954482479128))) (node (node (node (lf 90169886703749) (lf 79168327057424) (lf 90169886703749) (lf 90169886703749)) (node (lf 59926403964941) (lf 1135043453861691444) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003407855819) (lf 81371108605972) (lf 138003407855819) (lf 138003407855819)) (lf 1056891)) (node (node (lf 87970662170760) (lf 94561490010136) (lf 87970662170760) (lf 87970662170760)) (node (lf 135802102669491) (lf 91266713640998) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315693637) (lf 990893084097871908) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 8043618171440365453450) (lf 9297996768450533867548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441222253529661472) (lf 990866690986606600) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7449960527) (lf 990895278289027120) (lf 7449960527) (lf 7449960527)) (lf 3309929)) (node (node (lf 125905692598437) (lf 9298275998224501112872) (lf 125905692598437) (lf 125905692598437)) (node (lf 16107815056) (lf 4563795980) (lf 16107815056) (lf 16107815056)) (node (lf 16712130791) (lf 990907379091210322) (lf 16712130791) (lf 16712130791)) (lf 107213658423336))) (node (node (node (lf 22541666230281) (lf 8855193839290336739344) (lf 22541666230281) (lf 22541666230281)) (node (lf 103365704237220) (lf 1080980466318344264) (lf 103365704237220) (lf 103365704237220)) (node (lf 53332555767837) (lf 8560136008302017871892) (lf 53332555767837) (lf 53332555767837)) (lf 2105473)) (node (node (lf 1220629) (lf 6443040792) (lf 1220629) (lf 1220629)) (node (lf 136351858475176) (lf 108858899685446) (lf 136351858475176) (lf 136351858475176)) (node (lf 15638257863) (lf 8560181053094384680996) (lf 15638257863) (lf 15638257863)) (lf 3424567)) (node (node (lf 121508719730837) (lf 6715389554328785485864) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217785703672605851654) (lf 7305757404690416893960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577380161132188991536) (lf 115455969345584) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3187075)) (node (node (lf 8486322021408760414342) (lf 9297978762848117375020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043744303020015894674) (lf 127555697704972) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775554745) (lf 1098981670956924988) (lf 136905775554745) (lf 136905775554745)) (lf 1135014320024813612))) (node (node (node (lf 2885804043) (lf 1080943082922737680) (lf 2885804043) (lf 2885804043)) (node (lf 11216124826914660876304) (lf 1135023662652194900) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 138553297895580) (lf 990873289130475540) (lf 138553297895580) (lf 138553297895580)) (lf 3187075)) (node (node (lf 1237015) (lf 8043537106642709839900) (lf 1237015) (lf 1237015)) (node (lf 1126003273486385306) (lf 990866690986311688) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 108807751456828358694338600) (lf 1044936279760633894) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293509)) (node (node (lf 1269911) (lf 92365419610152) (lf 1269911) (lf 1269911)) (node (lf 1477237857281671176) (lf 1044909887589253128) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9224480056519836713138) (lf 909824986230325298) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212047974416)) (node (node (lf 128104447402149) (lf 1080958476085887020) (lf 128104447402149) (lf 128104447402149)) (node (lf 16443416787) (lf 945864778902454284) (lf 16443416787) (lf 16443416787)) (node (lf 8389615675) (lf 1099005860212703300) (lf 8389615675) (lf 8389615675)) (lf 1116999922186387510))))) (node (node (node (node (node (lf 1106053) (lf 1116999922454822970) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 9298276000423524368428) (lf 128105521160357) (lf 128105521160357)) (node (lf 16443482325) (lf 945866977925742604) (lf 16443482325) (lf 16443482325)) (node (lf 16980599003) (lf 1044943972449714246) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624369291) (lf 963849490866438160) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 1135026961187078234) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1827035) (lf 747687701318516772) (lf 1827035) (lf 1827035)) (lf 3211529)) (node (node (lf 5838921751) (lf 774704901304713244) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 666607516205088776) (lf 4094124061) (lf 4094124061)) (node (lf 132506789388457) (lf 93463052156970) (lf 132506789388457) (lf 132506789388457)) (lf 3424585)) (node (node (lf 2214830105) (lf 819747497601056808) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 101165002031116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867061) (lf 1098976173398458418) (lf 68727597867061) (lf 68727597867061)) (lf 1116999919636250640))) (node (node (node (lf 2483101701) (lf 119859854442586) (lf 2483101701) (lf 2483101701)) (node (lf 15771984011) (lf 1117005965339246644) (lf 15771984011) (lf 15771984011)) (node (lf 16644751572) (lf 7748371182666264117268) (lf 16644751572) (lf 16644751572)) (lf 139105067049149)) (node (node (lf 1171591) (lf 85765396856856) (lf 1171591) (lf 1171591)) (node (lf 64325524299813) (lf 108858027065356) (lf 64325524299813) (lf 64325524299813)) (node (lf 1892515) (lf 1098968476816900132) (lf 1892515) (lf 1892515)) (lf 3490077)) (node (node (lf 3959644171) (lf 85768349843484) (lf 3959644171) (lf 3959644171)) (node (lf 139100906021037) (lf 747672312182259720) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772246187) (lf 1098976173398310960) (lf 15772246187) (lf 15772246187)) (lf 3375457)) (node (node (lf 1351843) (lf 9298113868637915480104) (lf 1351843) (lf 1351843)) (node (lf 12322920488879339945998) (lf 90167201529868) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1117027414004498644) (lf 115461069619268) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 107212853116956))) (node (node (node (lf 4765048839) (lf 702640710196887568) (lf 4765048839) (lf 4765048839)) (node (lf 59927477755949) (lf 1080963973644025910) (lf 59927477755949) (lf 59927477755949)) (node (lf 9224371956382669815962) (lf 7305712375291212873748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 974959)) (node (node (lf 5570453523) (lf 1080958476085461016) (lf 5570453523) (lf 5570453523)) (node (lf 135801968320663) (lf 14966784068) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443580645) (lf 846766897147379748) (lf 16443580645) (lf 16443580645)) (lf 3424553)) (node (node (lf 51131384569869) (lf 954848889352650780) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 801715505026449416) (lf 680003) (lf 680003)) (node (lf 16040943823) (lf 120952453627952) (lf 16040943823) (lf 16040943823)) (lf 3482023)) (node (node (lf 1026913085091496068) (lf 94564442865708) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 102158438002440724053245970) (lf 127550328537100) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 134152767570028) (lf 16577781975) (lf 16577781975)) (lf 107213658783784))) (node (node (node (lf 79791760605864921497911300) (lf 6862963493724590800912) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11409866894) (lf 119853210615880) (lf 11409866894) (lf 11409866894)) (node (lf 6241820701) (lf 990873288056537108) (lf 6241820701) (lf 6241820701)) (lf 8658034801)) (node (node (lf 83418980840616371656237074) (lf 131948912312344) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103916399648939) (lf 134148204101727) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781927) (lf 990882085223497764) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 990895282853224596) (lf 7895981175048344272936) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1035945575865442498) (lf 990866690986770440) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852679219) (lf 134148204101680) (lf 7852679219) (lf 7852679219)) (lf 3506557)) (node (node (lf 26940786663433) (lf 1080958476085690412) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995625029) (lf 990895278289027084) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018101) (lf 990902974870536260) (lf 17249018101) (lf 17249018101)) (lf 119859854393396)))) (node (node (node (node (lf 1597573) (lf 13087014984) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468516) (lf 1116992771199516724) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1098999269653364884) (lf 115455969345548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846250203) (lf 990902975944425546) (lf 16846250203) (lf 16846250203))) (node (node (lf 24740957921293) (lf 1116971880478736400) (lf 24740957921293) (lf 24740957921293)) (node (lf 837769598262853778) (lf 74773166129160) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12987084341976450695200) (lf 765702099828031524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3457297)) (node (node (lf 14429642887) (lf 7822194192156302082076) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860085) (lf 6567779555349635563528) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150666052579048063144) (lf 801734196724121642) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162451)) (node (node (lf 2214797329) (lf 8855274917277769089064) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 909808493555515404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434528969722038816768052) (lf 909824988512075826) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13086654488))) (node (node (node (lf 4630618117) (lf 138551552344160) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350187) (lf 1135023662652096564) (lf 33538393350187) (lf 33538393350187)) (node (lf 2031830) (lf 801722100888240148) (lf 2031830) (lf 2031830)) (lf 139104664395965)) (node (node (lf 10035172900632860393480) (lf 774711497837576216) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11363716799950764785684) (lf 127550328922124) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1990819) (lf 7305712384087305895972) (lf 1990819) (lf 1990819)) (lf 3490079)) (node (node (lf 12550643867) (lf 6863008536317934354460) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198956) (lf 8560054936911655288840) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389533805) (lf 111063023042608) (lf 8389533805) (lf 8389533805)) (lf 3490145)) (node (node (lf 1351717) (lf 9150566937645734903848) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 1044926379994693644) (lf 16040714439) (lf 16040714439)) (node (lf 8121147507) (lf 134152767569988) (lf 8121147507) (lf 8121147507)) (lf 107212853477404))) (node (node (node (lf 13355786375) (lf 6346436645261274316816) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 954865382027067450) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332555816989) (lf 101165002424340) (lf 53332555816989) (lf 53332555816989)) (lf 2105583)) (node (node (lf 14161191059) (lf 116553870114840) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685179542) (lf 108858027065412) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7449944167) (lf 945846087204765732) (lf 7449944167) (lf 7449944167)) (lf 3326251)) (node (node (lf 85837127663781805736280076) (lf 963856088607408156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5704851525) (lf 846777894142705672) (lf 5704851525) (lf 5704851525)) (node (lf 1958095) (lf 945864778902454320) (lf 1958095) (lf 1958095)) (lf 3309941)) (node (node (lf 10847144904496058220550) (lf 6863008545114027376684) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118211795902611) (lf 846774590507466764) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259515496) (lf 1044938474622844988) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107213926858796))) (node (node (node (lf 79174032212100) (lf 774698307187736592) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288703017) (lf 1117024657037197384) (lf 3288703017) (lf 3288703017)) (node (lf 121510733455517) (lf 891794097328144404) (lf 121510733455517) (lf 121510733455517)) (lf 1056881)) (node (node (lf 117108525670547) (lf 6346436651858344083484) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001394393259) (lf 74770012012552) (lf 138001394393259) (lf 138001394393259)) (node (lf 66527500738633) (lf 1098968476817391652) (lf 66527500738633) (lf 66527500738633)) (lf 3473729)) (node (node (lf 221199) (lf 9297933724652820332584) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 8560181037701221892104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662547) (lf 990893085037396018) (lf 16443662547) (lf 16443662547)) (lf 3506559)) (node (node (lf 57727649128485) (lf 8043735273822407524396) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734814781461) (lf 108856349327372) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018089) (lf 1044950569250865220) (lf 17249018089) (lf 17249018089)) (lf 136352529055796)))) (node (node (node (node (lf 1597575) (lf 1117005970372755534) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 102261024309300) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 127550597431308) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 9003056058540317540434) (lf 2072701) (lf 2072701))) (node (node (lf 80999653353768227677749252) (lf 981863890047156240) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8929061901273685835922) (lf 90166329114636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 106994141370981130044981282) (lf 101166076002340) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293461)) (node (node (lf 1261025489527685140) (lf 9150359765465805717532) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4094074909) (lf 7748371176069194350600) (lf 4094074909) (lf 4094074909)) (node (lf 1117024664621449384) (lf 1044928579018194986) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359063)) (node (node (lf 6509830161) (lf 92365419773992) (lf 6509830161) (lf 6509830161)) (node (lf 7315628107) (lf 90163174998028) (lf 7315628107) (lf 7315628107)) (node (lf 139104664576213) (lf 1098976173398786098) (lf 139104664576213) (lf 139104664576213)) (lf 117660831105048))) (node (node (node (lf 10000343173) (lf 702640708586242064) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 138546787385396) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510733439179) (lf 909808493555744788) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609606779068)) (node (node (lf 10035244966473436856328) (lf 92365419511832) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1396180759362289686) (lf 81371108990996) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 7047258181) (lf 101166076166180) (lf 7047258181) (lf 7047258181)) (lf 3227941)) (node (node (lf 12550627467) (lf 837755299040804892) (lf 12550627467) (lf 12550627467)) (node (lf 175925887369248) (lf 891787497708060680) (lf 175925887369248) (lf 175925887369248)) (node (lf 110016824881924623630630956) (lf 12348915760) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3260771)) (node (node (lf 88255274414891845003001860) (lf 1134999473396383784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1966286) (lf 93465736462348) (lf 1966286) (lf 1966286)) (node (lf 7986798647) (lf 1098987173078532166) (lf 7986798647) (lf 7986798647)) (lf 774711497837576227))) (node (node (node (lf 13355901063) (lf 756683907067609104) (lf 13355901063) (lf 13355901063)) (node (lf 103365704237220) (lf 954876376337989704) (lf 103365704237220) (lf 103365704237220)) (node (lf 68725718605853) (lf 101165002752020) (lf 68725718605853) (lf 68725718605853)) (lf 2023663)) (node (node (lf 14161240211) (lf 138546787024920) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475176) (lf 127550328922180) (lf 136351858475176) (lf 136351858475176)) (node (lf 6912794663) (lf 1098968476817063972) (lf 6912794663) (lf 6912794663)) (lf 3277107)) (node (node (lf 103914654638229) (lf 1134992876326617116) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630687899719) (lf 101164197445640) (lf 56630687899719) (lf 56630687899719)) (node (lf 13577312605488510992432) (lf 945866977925742640) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3449251)) (node (node (lf 100616656707719) (lf 819749696624312364) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361377491) (lf 108863999754252) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756607080) (lf 909830486070214716) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 963877534184423468))) (node (node (node (lf 92368641532036) (lf 819734300642934800) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583703081) (lf 1080977167783559246) (lf 7583703081) (lf 7583703081)) (node (lf 121510666338460) (lf 8117513229723985657876) (lf 121510666338460) (lf 121510666338460)) (lf 17249018097)) (node (node (lf 116558232961156) (lf 756690504137375772) (lf 116558232961156) (lf 116558232961156)) (node (lf 846779546229620890) (lf 891787497707765768) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66527500509225) (lf 91266713255974) (lf 66527500509225) (lf 66527500509225)) (lf 3178821)) (node (node (lf 1319063) (lf 954855485616848936) (lf 1319063) (lf 1319063)) (node (lf 57729259970569) (lf 909801898767892488) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846315731) (lf 8560136024794692288562) (lf 16846315731) (lf 16846315731)) (lf 878294295977984016)) (node (node (lf 10920940892388331913224) (lf 9298113870836938735660) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 64327672045589) (lf 127550328700940) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445854497302812360888) (lf 120953527566404) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 927848737836482614)))) (node (node (node (node (lf 1597587) (lf 117660831187030) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 116553870278708) (lf 15772000427) (lf 15772000427)) (node (lf 16577650887) (lf 828752501322055700) (lf 16577650887) (lf 16577650887)) (lf 114852675792889672658288700)) (node (node (lf 9731956871) (lf 9150666003643397701648) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 12348809228) (lf 29140480991253) (lf 29140480991253)) (node (lf 1876163) (lf 909817289648767012) (lf 1876163) (lf 1876163)) (lf 3490073)) (node (node (lf 1269787) (lf 85766739230748) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 747672308155727880) (lf 8389107741) (lf 8389107741)) (node (lf 16040943819) (lf 97861098684464) (lf 16040943819) (lf 16040943819)) (lf 3359067)) (node (node (lf 303139) (lf 8855364989270316662824) (lf 303139) (lf 303139)) (node (lf 6241689613) (lf 891802890870751244) (lf 6241689613) (lf 6241689613)) (node (lf 139104664461525) (lf 103366441926716) (lf 139104664461525) (lf 139104664461525)) (lf 136352529055768))) (node (node (node (lf 1105927) (lf 79169669234704) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 954863182198407222) (lf 33538393350181) (lf 33538393350181)) (node (lf 138003407855771) (lf 1098959680723877908) (lf 138003407855771) (lf 138003407855771)) (lf 1056887)) (node (node (lf 1543675923) (lf 819749693805658136) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 93464864260138) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693605) (lf 1044936279626416164) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 1286173) (lf 954848888547246108) (lf 1286173) (lf 1286173)) (node (lf 175930450772000) (lf 1044909887320358920) (lf 175930450772000) (lf 175930450772000)) (node (lf 16175194347) (lf 103361341259824) (lf 16175194347) (lf 16175194347)) (lf 3178861)) (node (node (lf 125905424130181) (lf 819749693805723692) (lf 125905424130181) (lf 125905424130181)) (node (lf 16107815056) (lf 108856349163532) (lf 16107815056) (lf 16107815056)) (node (lf 16712130775) (lf 1098993770148298834) (lf 16712130775) (lf 16712130775)) (lf 878301994170105896))) (node (node (node (lf 40133852274697) (lf 9150341744470226436112) (lf 40133852274697) (lf 40133852274697)) (node (lf 12617883812) (lf 1117009263874179144) (lf 12617883812) (lf 12617883812)) (node (lf 8389402717) (lf 846758101054357524) (lf 8389402717) (lf 8389402717)) (lf 8658067577)) (node (node (lf 29139004497941) (lf 131948912115736) (lf 29139004497941) (lf 29139004497941)) (node (lf 16644513960) (lf 111057922941002) (lf 16644513960) (lf 16644513960)) (node (lf 15638257831) (lf 891802893421166628) (lf 15638257831) (lf 15638257831)) (lf 3506487)) (node (node (lf 846764701413228692) (lf 6862963506918730334248) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 98531217821732469624815622) (lf 8560136001704948105224) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194345) (lf 1098993765584617520) (lf 16175194345) (lf 16175194345)) (lf 3219847)) (node (node (lf 1384489) (lf 7822257251347178405932) (lf 1384489) (lf 1384489)) (node (lf 8929188018558074372242) (lf 12348915724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130793) (lf 945864778902454340) (lf 16712130793) (lf 16712130793)) (lf 107214866432052))) (node (node (node (lf 5033517067) (lf 1116971880478572560) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 9298239993616737894484) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 9003001981259928535060) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 1677910035) (lf 756690505747988508) (lf 1677910035) (lf 1677910035)) (node (lf 1126002723126591642) (lf 1044909887320064008) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136905372803303) (lf 101166210711590) (lf 136905372803303) (lf 136905372803303)) (lf 3342661)) (node (node (lf 1269903) (lf 1080956277062271016) (lf 1269903) (lf 1269903)) (node (lf 6107553867) (lf 9003056017858387312648) (lf 6107553867) (lf 6107553867)) (node (lf 2007157) (lf 945853783786160178) (lf 2007157) (lf 2007157)) (lf 927848735286345744)) (node (node (lf 101716168335497) (lf 1116987273641721900) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295916693) (lf 990900775847247884) (lf 14295916693) (lf 14295916693)) (node (lf 8255332411) (lf 134148204101700) (lf 8255332411) (lf 8255332411)) (lf 1135014320695902262))))) (node (node (node (node (node (lf 1138821) (lf 1135014320964337722) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 837769590141796404) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832803989) (lf 990902974870536204) (lf 14832803989) (lf 14832803989)) (node (lf 16980598971) (lf 9003056051943247773766) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624500363) (lf 981863889644355600) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 1117024657037197408) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1827031) (lf 828753601907441700) (lf 1827031) (lf 1827031)) (lf 3293449)) (node (node (lf 12282159251) (lf 6715389547731715719196) (lf 12282159251) (lf 12282159251)) (node (lf 8389107771) (lf 666607518889443336) (lf 8389107771) (lf 8389107771)) (node (lf 136904835899561) (lf 1044928579018031146) (lf 136904835899561) (lf 136904835899561)) (lf 3457353)) (node (node (lf 2214830097) (lf 837761894499958824) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 846758097832804364) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528305913909) (lf 8117459203021131530290) (lf 66528305913909) (lf 66528305913909)) (lf 1135014318145765392))) (node (node (node (lf 4630585349) (lf 1117012567442522202) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 963886874261880884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1753300) (lf 8117306064141126238228) (lf 1753300) (lf 1753300)) (lf 141304224719069)) (node (node (lf 1695887) (lf 954848888546885656) (lf 1695887) (lf 1695887)) (node (lf 64325524299797) (lf 111057050353676) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990891) (lf 828760198977306660) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 6107389979) (lf 1080949679992504348) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 765686706665242632) (lf 139100906021021) (lf 139100906021021)) (node (lf 1126030764498567338) (lf 103366441533488) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408225)) (node (node (lf 1368227) (lf 963862685677174824) (lf 1368227) (lf 1368227)) (node (lf 13893198023) (lf 1098968476816801804) (lf 13893198023) (lf 13893198023)) (node (lf 1135041812513980628) (lf 120958627840068) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 878301993364799516))) (node (node (node (lf 9597689991) (lf 702640711539064848) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 102261024423994) (lf 59926672416781) (lf 59926672416781)) (node (lf 1810525) (lf 8560090972305744085012) (lf 1810525) (lf 1810525)) (lf 14093889000144529899614)) (node (node (lf 10134659219) (lf 1116987273641295896) (lf 10134659219) (lf 10134659219)) (node (lf 828762948696850582) (lf 12348915807) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15638241445) (lf 9002857874867945439268) (lf 15638241445) (lf 15638241445)) (lf 3162411)) (node (node (lf 85835946946058649289785356) (lf 8855392004271011168284) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 8560090965708674318344) (lf 1630403) (lf 1630403)) (node (lf 1958123) (lf 127550328700976) (lf 1958123) (lf 1958123)) (lf 3539313)) (node (node (lf 1026915284114751620) (lf 1080958476085526572) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102158438020455122562727954) (lf 7248150540) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 891816085010546748) (lf 16577781943) (lf 16577781943)) (lf 1080971124227833896))) (node (node (node (lf 92918464454791) (lf 774698305577123856) (lf 92918464454791) (lf 92918464454791)) (node (lf 15973302438) (lf 131948912312392) (lf 15973302438) (lf 15973302438)) (node (lf 68725718556701) (lf 1044916484390289428) (lf 68725718556701) (lf 68725718556701)) (lf 8658034785)) (node (node (lf 83418980840614172431630340) (lf 136347495694360) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399648923) (lf 666607512983797768) (lf 103916399648923) (lf 103916399648923)) (node (lf 15503777959) (lf 9003001990056021557284) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 270359) (lf 774711501327269928) (lf 270359) (lf 270359)) (node (lf 963883583311200390) (lf 1044909887320522760) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7718199347) (lf 846777896961278002) (lf 7718199347) (lf 7718199347)) (lf 3539325)) (node (node (lf 57727649128487) (lf 1116987273641525292) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327672045651) (lf 1044938474622779404) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283577) (lf 111057922768964) (lf 141303956283577) (lf 141303956283577)) (lf 13087014964)))) (node (node (node (node (lf 1138823) (lf 131954482479176) (lf 1138823) (lf 1138823)) (node (lf 1044928033423917192) (lf 1135007169977434164) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1761367) (lf 1044956066809085964) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 1098989367538319434) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946296333) (lf 1134986279256653840) (lf 1946296333) (lf 1946296333)) (node (lf 1089973376620322978) (lf 74773166587912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12987084341976450695200) (lf 765702101170208804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490065)) (node (node (lf 14429905047) (lf 7895981168451274506268) (lf 14429905047) (lf 14429905047)) (node (lf 33539064438813) (lf 828752500516749320) (lf 33539064438813) (lf 33539064438813)) (node (lf 1080992019110461608) (lf 846770195682263082) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195219)) (node (node (lf 270361) (lf 9150422822457658785832) (lf 270361) (lf 270361)) (node (lf 6241738821) (lf 81371108376588) (lf 6241738821) (lf 6241738821)) (node (lf 112434676543674628493180980) (lf 945853785531105330) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 107214597963800))) (node (node (node (lf 2483200005) (lf 1117024662070427760) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 1117012562409111604) (lf 26941055131661) (lf 26941055131661)) (node (lf 2031828) (lf 101165002260500) (lf 2031828) (lf 2031828)) (lf 1153060609606975708)) (node (node (lf 10035244958226898321416) (lf 92362466721816) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11363716799950764670996) (lf 7248535564) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8929278100447367282850) (lf 8560090981101837107236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522847)) (node (node (lf 14698127515) (lf 7822239228152575868956) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 801715503818473480) (lf 138551150198940) (lf 138551150198940)) (node (lf 68727060930605) (lf 115461069619248) (lf 68727060930605) (lf 68727060930605)) (lf 3514795)) (node (node (lf 29140078370853) (lf 9298140890235679752232) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893165199) (lf 93461709930508) (lf 13893165199) (lf 13893165199)) (node (lf 8121147495) (lf 909835988728627270) (lf 8121147495) (lf 8121147495)) (lf 1080971123422527516))) (node (node (node (lf 11208351879) (lf 756683905725431824) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 9298113878533520130106) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241869909) (lf 891813891221798932) (lf 6241869909) (lf 6241869909)) (lf 2105567)) (node (node (lf 12013723795) (lf 6442876952) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 111057050353732) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7047274567) (lf 990882084149559332) (lf 7047274567) (lf 7047274567)) (lf 3211569)) (node (node (lf 103914386186389) (lf 981870487116922908) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681115941660810297348) (lf 101164197117960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1974385) (lf 1044943972181000240) (lf 1974385) (lf 1974385)) (lf 3252619)) (node (node (lf 12282306727) (lf 819749695013699628) (lf 12282306727) (lf 12282306727)) (node (lf 133605361361107) (lf 1098976173398310924) (lf 133605361361107) (lf 133605361361107)) (node (lf 1693423836756623476) (lf 103361341325372) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 878301994438541356))) (node (node (node (lf 756683911430455428) (lf 8855211853688846254096) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288702993) (lf 1135039055815114824) (lf 3288702993) (lf 3288702993)) (node (lf 139103053766813) (lf 9002902902068126203924) (lf 139103053766813) (lf 139103053766813)) (lf 1056865)) (node (node (lf 117108525670533) (lf 756690502795198492) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 101164196659208) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642313) (lf 101166210220070) (lf 66528037642313) (lf 66528037642313)) (lf 3506497)) (node (node (lf 188431) (lf 819747494782468136) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 891787500258377736) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443662515) (lf 1044936280565940274) (lf 16443662515) (lf 16443662515)) (lf 3539327)) (node (node (lf 57727112224777) (lf 954857685445673004) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158293) (lf 111055641018380) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956185273) (lf 115455969345604) (lf 141303956185273) (lf 141303956185273)) (lf 138551552344116)))) (node (node (node (node (lf 1204363) (lf 116554675683363) (lf 1204363) (lf 1204363)) (node (lf 10994736873683535806474) (lf 1080966172666970164) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14430134471) (lf 134148204101644) (lf 14430134471) (lf 14430134471)) (node (lf 68727329366109) (lf 9003056064037875679324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1171471) (lf 9298140877041540218896) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 91265840758796) (lf 33538661834789) (lf 33538661834789)) (node (lf 1892581) (lf 846766893926055972) (lf 1892581) (lf 1892581)) (lf 3326229)) (node (node (lf 1261021641035644936) (lf 9297933718055750565916) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8389107765) (lf 8560027915313891016712) (lf 8389107765) (lf 8389107765)) (node (lf 1925227) (lf 93465736675370) (lf 1925227) (lf 1925227)) (lf 3424599)) (node (node (lf 794657) (lf 1080956277062434856) (lf 794657) (lf 794657)) (node (lf 6241738765) (lf 101166075904012) (lf 6241738765) (lf 6241738765)) (node (lf 139104933028069) (lf 103366441599036) (lf 139104933028069) (lf 139104933028069)) (lf 119859854393368))) (node (node (node (lf 11074084997) (lf 756683904919994384) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898317) (lf 1117024657037197364) (lf 33538124898317) (lf 33538124898317)) (node (lf 138003542139083) (lf 945837291111579668) (lf 138003542139083) (lf 138003542139083)) (lf 1139548161054572732)) (node (node (lf 9731956873) (lf 1080956277062172696) (lf 9731956873) (lf 9731956873)) (node (lf 1396180759362191382) (lf 90166329376804) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 7047258149) (lf 891813892295540772) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 14698111115) (lf 8855274910680699322396) (lf 14698111115) (lf 14698111115)) (node (lf 175930450870320) (lf 909801896485978120) (lf 175930450870320) (lf 175930450870320)) (node (lf 1957999) (lf 134152767569968) (lf 1957999) (lf 1957999)) (lf 3309923)) (node (node (lf 88255274414894044026257412) (lf 9150666016837537234984) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1687696) (lf 12348424204) (lf 1687696) (lf 1687696)) (node (lf 7986667575) (lf 1044946176573243466) (lf 7986667575) (lf 7986667575)) (lf 774711505823563816))) (node (node (node (lf 13356032135) (lf 7822176171160722800656) (lf 13356032135) (lf 13356032135)) (node (lf 11611226276) (lf 113256140750920) (lf 11611226276) (lf 11611226276)) (node (lf 6510321749) (lf 1098979474081218580) (lf 6510321749) (lf 6510321749)) (lf 1958111)) (node (node (lf 14161436819) (lf 100062001020952) (lf 14161436819) (lf 14161436819)) (node (lf 16644513974) (lf 7248535620) (lf 16644513974) (lf 16644513974)) (node (lf 16040927463) (lf 7748524313849688014884) (lf 16040927463) (lf 16040927463)) (lf 3424565)) (node (node (lf 121506840682645) (lf 9150666010240467468316) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768226848834) (lf 1098979473275912200) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13577380161132323242032) (lf 111057922768944) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3506553)) (node (node (lf 12282290311) (lf 8855256905078282829868) (lf 12282290311) (lf 12282290311)) (node (lf 133605092909203) (lf 111063023042572) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775554793) (lf 990895279363031100) (lf 136905775554793) (lf 136905775554793)) (lf 1116987276527599660))) (node (node (node (lf 1138699) (lf 79169669464080) (lf 1138699) (lf 1138699)) (node (lf 62125695639569) (lf 981901273442500692) (lf 62125695639569) (lf 62125695639569)) (node (lf 1135028616763703452) (lf 9002956945263654748180) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304157634800)) (node (node (lf 954848892909928580) (lf 7822176177757792567324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126003273486450858) (lf 909801896485683208) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 108807751488355205487820840) (lf 801731997700866086) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195205)) (node (node (lf 1319055) (lf 963862685005807656) (lf 1319055) (lf 1319055)) (node (lf 1477237857281687620) (lf 945830695786921992) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16846315699) (lf 9002857882564526833714) (lf 16846315699) (lf 16846315699)) (lf 774698303698001936)) (node (node (lf 101716168335525) (lf 963864884700430380) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327135043605) (lf 7248314380) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 1098999263142838340) (lf 2056315) (lf 2056315)) (lf 981891933365026870)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080981571400237142) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 6443040820) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430036119) (lf 6936714443421567451156) (lf 14430036119) (lf 14430036119)) (lf 114852675792889672121417788)) (node (node (lf 1187983) (lf 9298239956233342550032) (lf 1187983) (lf 1187983)) (node (lf 64324987412517) (lf 14966784012) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925351) (lf 990882084149395492) (lf 1925351) (lf 1925351)) (lf 3522841)) (node (node (lf 3959660571) (lf 927827290380206108) (lf 3959660571) (lf 3959660571)) (node (lf 33538661785629) (lf 828753600028393480) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040943787) (lf 990889780730806320) (lf 16040943787) (lf 16040943787)) (lf 3391835)) (node (node (lf 319523) (lf 954855486422417448) (lf 319523) (lf 319523)) (node (lf 7315431437) (lf 909817289648668684) (lf 7315431437) (lf 7315431437)) (node (lf 9298276040563618513108) (lf 1098981675520393276) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 138551552344088))) (node (node (node (lf 1006706695) (lf 79171279847440) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 100062001168438) (lf 26941055082509) (lf 26941055082509)) (node (lf 9224371956933029675210) (lf 828760197903564820) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056879)) (node (node (lf 1812111379) (lf 94562832187416) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 122607492431922) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564549) (lf 101166076493860) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 33537050976269) (lf 85768350007324) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 74774038839304) (lf 1597507) (lf 1597507)) (node (lf 16175194343) (lf 108856349327408) (lf 16175194343) (lf 16175194343)) (lf 3244397)) (node (node (lf 774711505958748292) (lf 837764092583641132) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1966224) (lf 111055640854540) (lf 1966224) (lf 1966224)) (node (lf 16712130743) (lf 120958627971164) (lf 16712130743) (lf 16712130743)) (lf 107213658587176))) (node (node (node (lf 40134926016521) (lf 9297915697060171284496) (lf 40134926016521) (lf 40134926016521)) (node (lf 11476983951) (lf 1135023662652096584) (lf 11476983951) (lf 11476983951)) (node (lf 6510321693) (lf 9002857866071852417044) (lf 6510321693) (lf 6510321693)) (lf 8658067569)) (node (node (lf 46731190542357) (lf 138546787188760) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 115455969452114) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 9002902910864219226148) (lf 16040911047) (lf 16040911047)) (lf 3522871)) (node (node (lf 990879889489084564) (lf 774711499716657192) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768159698950) (lf 846751503984590856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248952553) (lf 120953527566384) (lf 17248952553) (lf 17248952553)) (lf 3375485)) (node (node (lf 26940786663461) (lf 8855274919476792344620) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206032956583854226) (lf 134152767569932) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775456441) (lf 990900775847247940) (lf 136905775456441) (lf 136905775456441)) (lf 13086818356))) (node (node (node (lf 11476787339) (lf 819734301850910736) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 1080981565830070358) (lf 32439284441139) (lf 32439284441139)) (node (lf 778331) (lf 1044916484659019796) (lf 778331) (lf 778331)) (lf 3285391)) (node (node (lf 1677910023) (lf 8855193845887406506012) (lf 1677910023) (lf 1677910023)) (node (lf 1548349) (lf 74774038544392) (lf 1548349) (lf 1548349)) (node (lf 132506789404841) (lf 1044926379994939430) (lf 132506789404841) (lf 132506789404841)) (lf 3162439)) (node (node (lf 1826971) (lf 1116985074618105896) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 1098953083654602760) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867123) (lf 990889780730953778) (lf 68727597867123) (lf 68727597867123)) (lf 963877532305375248)) (node (node (lf 128105521160359) (lf 1135001672419639340) (lf 128105521160359) (lf 128105521160359)) (node (lf 134705007206611) (lf 1044943972181000204) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255135803) (lf 945864780647383110) (lf 8255135803) (lf 8255135803)) (lf 107214866546746))))))
set_option maxRecDepth 524288 in
private def p23842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x104a20ac48108290f1e1a283c69e0b11f4246448b88fa122a781c1971dd13b960fc8ee49dc707ec7714e4d890a3932766c1f91d993b0e0d38ec29d9f06a47674ecb86963b2a74bc4e71d2d3a1e3378e868def15e437b4e6d897a39b2733c1ab1ccd03e60d280f89cf30d0c73c43cf890a0f3a71bc46f1c6d390e01c8e42838b06940e241bf834a06fa0e0c1a503810ec624483b0887f121421f438d86920e321c3c349070d0e161a483849c6706ac71943d986960f620edc1a703b5089e0d48226851b06ac146429183560a421f0c34b07c10f6e1a583da86d70d1c1b54421890e108214ac1ab05290a3e0d5828e852706ac149436d868e0db21b4c34706d10d961a3836486cf0d1c1b3438986920e221c5c34907150f7e1a583de888b12142224443890a110a220c48508812ed60d48bb49cfb06ac73e4e49834e3922751c0c105063a8c0744f01822a3bfe394869b8eaa1a6a77ec1db09c209a277dc09f00d53be625085a08d8b1d5436247198e5e1c6236dc7550db53bde2a185609deb086417a4ef3825a0572778c58d069e1bec3a64eef880e03ca776c6950e993bae05280a3003d0d3e1a0834e9dd311f4337848c9a7730e469d813f17853b9e04f8e509dcb069401b8ec3092e070a771c1a509ba3a6400281da9dc30624182811f029537ae1f78dea9bdb0fdc1f78dec9dbf062c398814b0d4f1bcc3534edd832e3b4276dc60705ed30966128ccd18420fa4667449188fa124276cc4dd0a2114fe29f853d095d3b5e39487538eaa1d4a709c47d0316116c2464c0b87220e7c6054df798fa37dc1f68e129dab192c328862e9da719cc3184d5d9a9630f41f68d5c9da311f4337848d1d120cea767c3490a4a12ba766c037009601aa366c6e50d993b2e06683de9d93003400a806a9d8f3b047614ec5802201aa761c04b03b53b0627284e10cb1338e10c82f68507068c1414b95848a093c5ca43dd869603341ee4c278c0e0be2612cce3184a0f946134ce387e60fb46714e818ce63a0275fc34b07b91cee39d86878e461a1a75ec03500e13aee1a384db06d13ae630382fa976b14940438226976319742c2861c838f069426481c6847308e41168bb104622fa2116ce1d045a2ed211ccbaf177208e45e34d0f8486343a608c2671813152c2a384ae97df2fbc6048bf307223042604cbef18120e3c5fb4eb786ea12d41a74c09872a2fbe6048c0707362fba75ac03901e12eb60f881e517592c965928b3f03ce2dea678ccf103d2351a759c56b0ade0bf21cbc397072637d237dc7230df53ac626485a09cbb397407346958e461a52757c5eb05b93ab620285a28d2f1bf437286969d570e6c1ce8afe9d53127c25086129c6b139c71a4ea781c6052a752c6630671123e23e866b091d3a8e36986909d433a4c33886588bdf177c2f7865880fb01f410b46d38eb61b4a74fc5310a5a27fa74ec1a50072071274dce9b098212f46fe4e9b99a612e466a46f781ae0f82342c6850ded3a6626381c29d2f0ae471a414988fa123c0a48e958e4e1a8e3b186a29d27180c30084ae838706940e14e35834e38d2748c52107120e1400c8609095d3a3e0b680b09d1b18142378634879f18241e784429d1711f40cb8e87091e3a26377872d8e5e1cb2743c19706793a162ff812705c13a0e3078e818a7a196273fc4850c221962319c5990c6539f62bc80d7052105962b484af0b7616920b1c16302e6059273dc2a107ee03040744e7989aa01141ae4e778366019435986858eba1a1273ac6070cb139ce339862e9ce319ec37a4e6f8c2e0fd42c74e6d833a00ac12681b68e7f1d3c39f4e6b8c32163a33fc67f0e96163a734c5c9021e0b2a733c5770c220a4a732c3ef018603a2731c4c1055206da730c18b02e21234354876b0e49397e0748e5d8d6e1a4e3a086929cb7175c2f186589cb3040c2d881190ba6395e34e872f0ead395620480f29ca705dc0ba826b0caa0b32728c54304d5393e08085b3056e174c36c876b0ea13936302844281f3131c0e040f381f20024079407580ea090411f8afe80eb2ba41238b1880e701d400280729c9717742f686589c8b0d247224e4989ba07fc15e805303b5391e06380f09c8b14940438388818f032406381829c8706940fb81be9c8315341354639891215341d846378c6e192431c4e2d835638b239cc3951a811c0e36186ff8e461c0a33dc67b0dfd1b1e3ad86c68e2319fc388467d8cfa1ce236ac67f0da91c0633e87008d7f1d7435f46bd8eb61af271fc1a5038d38f6395868d8e8a1a3271dc19902bd0436084810d003d38e60858107003d38de302812f088538d602b81da8ebf1b843b5875e9c67032c14845a980ce01a400f45a38b52126c2d14e3184562ebc1268d088457090411f822b176932365ca8ca3047632325d3cced194a091c5d34e2f849a09045e44d0f848e08bc6874e2d819615bc1484e2b9c5636e41cf8da29c570e641c98daa9b930e7c6e44e2982ee05f40b04dd787e20f946de4be597ca2fa41ce8dd697cb0e7c1cd8be497d70ae416b41b3833a06ca5e6cbcd17320a7c5f54e278c9204b417c4e239c46389c14d82a5194d389e66082971ae5389664a82a51a6d388e6598d67053e367a710c1f704b9387e70f8e21004200945c04e219c3e2c0c0158ae69c3f008c014802f15d13876127824504722eba70dc1970671) (q (ReplayFast.packedGroup 6 0x89a38fc71f0e4d25fe19d814d12531a9437748d38dfa0d3a3f5c6531e691d6e38a8725092109de13b8a191252066451b8ed10fd6272404f8e5104da25fc0e78a0d1466065c3378e610176234c78281010eb61ca250cc7eb139228cc0cb866f08be0c6478b47eb84ee28dc5198f5b032e19bc1d98a250fd606647bb8f050e521c94398869b0e3a1bc404f8f090176286402c88d30fda0c1c08c8a3b02d619cc7a38e8c8fdb19bc70d47eb84ee28dc5198f5b032e19bc1d98a250fda1fac494845f1e0a1c94370871d0a86027c7848e5104d2286410a821d023e0c147a382e3145e17dc2fd8485147619cc76986591d823bdc2628f269da328cc0cb8277146e28cc7ad87ed0fd63de44e48ed112523dec18d8303147628640968c271d72088404f8e510332057405d80350196012c00f4f7b9e4628ca768c45f06323b427bcca37146619bc7bd8f7912513dee13b8a371466117c76883051e122862095c129025616a2745c66d067928de51b8277146619ac745819704ea25fc04f8f7b1252066405d8e6100b23c1446983b50e52153434d811904d604040e78a0c9ef73a2c51b8271139228cc0cb866b04ee117c78287310de23dea7c0c2191d713dee51b8a330cd6386c1da83050a9a3cdc50c4f5f823e3d7a745c277146e28cc7bd8929033219ac7308e8a9eff04a4095801e9cc33d6c7304f7b88be19ac7454e61888e11247304f5f86223d7a7b4c10102313d8e0968eb89eaf124477fceff023521f632586510c6909de7bd887d04ee3d6c3f687eb1efe09cc4bf85431eae28ec339856109fe141474983b71da618d424484711ed219627abca3304ee3dfc337887d03263dec13789c91eee3c1439886f114663d6c7c08a191eae3d8a7c0c66f060e386a7bfcf7b10fa09e451b4e8d9d1a28ba7bec6070c693dee5198277077e19bc7bcce8b1eef3d6c22e8449147628bc3398e8c9eeb0e4c6a44f738b8219627b8c60b05f23dbe2b986589edb00e471f4f63825a3d8a7b5c60f05f5398673081609ed315a42d24f6584323cd40be8eb89e731a34376833c84ef24a4519845f10fa023c79c897f04ee09cc2a18f649ecf1a343958ee884ef3ce44bf89291466117c43e808f146e0eec13b854d1ec93ce64948a3308be21f404781871eb61fb43f583bf0cde3c142a18f6504de272479c8a3b0ce63bdc28284ff1d260edc7698489014e19641348569043a12ba79cc9c90e4e1a8c0c38f5b063a3ce40a68a19023a048410c8a2f0c220bea7b2c1870cde3c14395868d1da202c418c8305012e272479a8a189ec7086479a8f618ca60bea7afc5fb05c53c2e78584909eb728cc7ad8a331ebb065c33784909eb719bc17f8f0a9eb31d0437447078e0e1caa7abc0a7076d3d560e782cd030239423adc0590eb53d4e02e80b29ea3065402e8f4f89223bfc08c47478cda1d1a7a6c26504d6151c1134f4b829a1a8c3938ee88dfb1aec37e4f499c7a12427a3c5ff06fa10ca7a2c6a30dd20ce27a1c3391e833c3c08c4f3f9c720b3279ec61108891d9e3b384209e7716dc08284149e73047c230818b0e4e1a8c047814c9e4b0cec79280b09e6f027c79ac21904d11d9e73e82fc8e8f3cac2abc7470aad1a9e30f86a70ecd3cce09385ff05c53a3e747814c9e63040c08c4f2f89ce0daa2adc5f9086515562ad863f0aa93cb60c58f049e570624794c66d06753c9e2b484ae9e4b1a3c3774f23832e19bc19d8f218dde1cb42484f1f813e09a278ec66f06753c6e01b81c49e33027c7834f179e0a3c5639886f106713c4e26285109e231d0c2ac4e95829a3a5478247478de21d1a787c69d0ddd3c36683806e9e171cc43788e1a9e13027c10c8f078a8609a277ec54d04d13bc626e8ec29d8f1c4437c4eb78e821c9a748c1e919413a06377872d1e0539ee01c8e6f898e0712731cd351a520e7c5db4e61825e28ba683c0470092060a356c0030d5901ae007806a972b12fc778476f8e6e12523b6c037037d1dae1f58c328ed32f146b1823b1a0d1d8e2a182668ec3035c2bc82928ebb001400880f68eb71a6c08c475588fa39823a7c1a71df91d2e0d38ec68293062c0a4422d848608b2246c66709191d1625c8e6e872f0e641cb472f804e3ada391c6031d01146e1258b9480fb146c03e4721805e398a379c3491d2118ce0188e7a86bb19c431941b1833a06c210bc1a1042d0d5e1a18356850f0d0c1ae41cb833e072a0e6c19f039906d60ce81b4836f06740db41a383460a1a142c1a305090f161a283c486b30d0c1ac435b86860d6a1afc34306bd0f0e1a283c287930d141e4443388fe10ca1d2c48307491aae37986aa8de31bcc37846df8de61b7a34fc6f30d3d05c639781708d4b1cbc352470b8e5e1c2a372c72f0e411a3e397868e8d3b1cbc34e46bb8dca1aea344c6e50d11000e39180028e871d143a147078e8a1c1a36bc7550dad1c5e3aa87168e0b1d5438247418ec61d8238fc7630e3d1b8e3b186e28e671dac39946818ed61a0238ec76b0e391c563b587148e131dac38446e18ed61b8236cc76b0db11cde3a0874a8da31d3c36846cf8eba1b3a357c75b0d5d19e63ad86788e1b1d6c38646478ede191a39ac76d0c8d1cce3b48646892b1cd424a46af8e661252356c737092905c635681708d571abc0b846a98d5605c2340c6a902e1000e34080028cf319e400144138902) (ReplayFast.packedGroup 6 0xdc74c440388063f92242c4851c6d42ee03c8519042d42e601c815b01ed03d601a80f4a16f135c26c8658a16311b485842b58b660ad285ac3232167086482550b1879642ba74cc2071d3142be0978442a15b01847d750ab80aa0d9a854c17b02ea057a7efc01102123f7a853c51d0719429626f83689b1701440c141d583aa0b3263cc199013a060a637c3f107ee31e20e6c4d103993116622829f053a31ba622cc450552362a6c9d0a51b260aa462350a5853e0a7464050a39ede0a4a244c4890142060a850c18f02293ec60d3834709ce3a4a3cac3fb1f611e4e3c98795095d20d60c48193031e20d284fc301060a249284ec525010e11bc1c5509b8a8a12ba84cc2711e55425e04284390715425632686530c5d3bfe2428efea127062c0a550918cce3e82847cf0304ea423639886f11d0d0a0e2b282828eb7199c0c8875b1a9d397e0178e5f0369422e06e897aa1131c543a84fc984323f22843c3ef0b19421601b9072a1073fa40da508183fa3b0a341c6bd0d05234e01988d2a0ff0ae4147507d82b603ca83dc11520f33c3c19c44b7805612dc11f81ed036541de0ad8474a0eb134402081e903993a060cb866f1d020cf2839c04b00e141c62b7906f81960a4a836c4c9006e38fa1adc04509aa0d6a32bc5631dda3992327c6570c9e12242b083b4a0d717d421650698322199c78290679dae174a82ec13d20b9419608181910cc2418e7808f04a09b121c244904ca0c30bf4197505f8ade0a4a82ec61508f1416e3a985d2a0b30b941954eed9dda163a82bc039038d3c46788833ca0ab19b419b4f119e221bb2829c1970cde17e422583171f3a41467ac861c9d6b032c75a46f786961bda827c2a9036941360268366a097184409c82fa986b2e0c61a83931865412622e85cf1dae3c12823c1a7034a0832797c0571e5d39d63398e74a08b01140e64721849a1c82821c249208539b672f8e6c887f181421f5043854604fc72f81b6a08314941c5503f8652097281ec5f10cb140ee21790350cea196281cc473025e11ea81bc47308f604bc2225035885e16f421350338ce210ba818c4cf06e6010c1ad4e6b8db21b9c19c474d854e39ac09f874d0d2a3992817c2b903b540b615c8290a0570674389870d0d761d2439085330b1d40a62e48fb0a04f126424b83a706d240960078388a04700ac0128af28d83073413d86d10d813b2e21a8ecaa0430a1431983110b1d407e3348339203b404c2e7501b8ea2174a80cc4c10aca06d414186d30d6125fe0c4897e937f26fc1828904a02f17ac2d150158cd2173c19e90138de21d62808ceef0c5d403e33c8690a01b17cc16d4e6b87de158c73544f980ca1cec27c500b8bd2142a804c405085d1a16013834f0d0a0192045c08b0cf1401e0818fa1200b395c08a43d9886a0f62801c1dd05a54006002801101e9234e46981b49fff127c1c44ffd874e39121abc4cf06ad3fee026836a8e7f1cfc29a4ff98ade0a3a50dc30514353fde26285a49feb17ac16b4ff392360c1c495428786e6133c02182869fe3136c1b54fef8ace03141e24fed819a03d27f5c1b70b1a3fa639b86b69fcf15942c64fe58ada3b2a7f1c037099207127f0c317060e284237ec6fd03653f7e25083691fb53f760d481a704cd3f6e1eb84209fb319d428485609edf15dc7b7461f8bf6187a77ec01f1dd63bf20d8c02f03613f5e2ca859d18113f56134826b043a074c2574fd38c9619542b04fd18b62040c20a4fcf827218442214eb78cc23ada7e6c19100ba3d5a7e5c09b013a007a7e4c3251d7116de0ca8490820b16dc08282b69a9f040c2d884129a8f353c1b88d46829b0c440a64fc79f8e3f2465e81eb1a653f260f881ef19293f1e5988b5303da2c3a7e2c7290e561d4c3a185d30c8a154a7e1c4911f821b7c39845cd8b6617327dbcfb71d3e27ea7e0c1011f7f16cc15b4ba3974609341238ca097472f141208ba29f7b3ef45db8241172d3ef6126824719293eee5ee823f197d3ee66748d63047e30527dbce9f0a662a227dac4ef13613ece36d82b29f63043c2104faf832204627d0c5b10b9d38360808fa09bcb2fbc1cb8de5073e38327d6c0d501a2060a7d5c3cb08593ea6464852d118923ae299853111d53e9e1238ce49f4b0ec41da494b88ba117c22b894a945f19ac5174fa3800e003c0384fa18cce3d3e0c88f4e9f3f063c7cec3171d493e6e09681829f3301747b44f5b820a3d6a371c6e30dd13d8e1938f629e3b065c78e4f978dc20b8a747c12d184d14562b785a48a27144c24b8514830f061c34786a51d1d3e060968f809f2b02940eb826a9e933d240594f899f1204cc1464f9387723dde2a68f769f23017408c4f899cfa3e241474f8f8a46089a7c6c0dd030a052a7c5c29f1681399e1498e670af2110a7c4c57708853e1e01a806c9f0b041c1634129825203b40af4eb79e0a3adc30e4f8387c210327bdceeb04d53de61a5834908813dde053826a9eb716dc15a4f27802203c278bc58901c631f277fc13303051a9e325864d1da1053608f85fb0d4e053277ec21b04d13a360e7826704ca19547464ed1839e09ac746c1810599048e09182e09cc3029c77e4e1b80b2384e0e484eb042128ee06380f4946f183c10f82fa946700d4683801e945f062c06f8eff1c25289606580f49433126425385a4941b13240e049c98c06))) (q (ReplayFast.packedGroup 6 0x3a9e08f830b1d4d418e0c880e108b2418a8d9c5950c5d118623091aca363069c0d582c8a35f194c3268630a35b061478287290e4e1a6c3519143a28604528cfd19f1e09426e2a4909aa35704042d981852355406e80d8414a2fb063c8be51ab81c2161c80251a989de43423eac34b068e1f5481487cea34f073c1689148a2fb037418a907a8d071a0c8684e5383560d2c2bc84ae9c37073c72947d9a2d2383470d90d08faf1f5c3ec84ae99b706448c2917d0e5133466688cdaa03716c438a901aa34b072408251a38352069c39545d5a1ae22ec46080e3114517462ea863d0ba146862d885d2a33f1ca439387530e82173c5d8c641176146762a190cca337439c4b3519985fe43fa8cbc0e111ed42b608090aca32b06440808f00a327040c7a1519186363a928bdc7530e8216148bd518f8b0a32228c6c31721cd2c8e0f681df1645462e46188bb20930c5c8764eb7863a2442644c65d08ba064475b864120912e4e0f881e503d63222115c22b1725462617f90eca00b40142e751878a820eda8c2c6670921460e047890a9e033c04774414981ba199c0a490f4a303043c167517fa30245fc493518181ba037c515517f81c2251a86bd17f21ae24128bfc0dd01be270a8bec1010d361d4c08c81f121a11a0e34190f4a2ef01641074edf9dbe3c126c9c1cf041933ae33389b6925f251488d892e995b364c656917719d545ee30d86410b9d45e606e8114a2ef0a841548cae8d871b0c8224b47853e2d1a8bac10122b545ce0cc8488a2e3118418e90e6882b040c20a414982d605228b7c101056945b618990eca2d7199c8b4441586a616c420a516983223f0a8b3c66b092132b66c98c28988b31146565165841e073c16b8212a2c726f418a8906a2c313bc71e515f86ea0dcc664455389de154a8aec2ef0305154e33585530921456e3378f4ea0f3063c06e831520f2045a8acc0e11f3e3c3c08b4e579cae046287dd0fb1b85368e7228bd79c562f745e9839117ad332e6658da31b560e546d34ccb99960e7c5f74fab9f5610ba5b0caf316d20e645b0515788be455618a90e6a2a70dc46d95151a27a0d7a8a7c4d506bd453609c813107bd452e08c8e570b9d452608782cca28f101c83e4e3d8cca393a702cc1515fe0dcc6004df996f637e41b88e048e7f1cfc35a40ad832a124471e80aca08b13548225145839e0b5a173c0d305cd442e0c4831d1d49059e2f9910a823700bc0d941178236059c08b514382d6052a5f4c23d048208fc5f4511d8db60ad2865d11d219625a4139886ea2830da40528264a27f015c2a690a4a27b103c216513b885e10b41fc8420a27304c42d451378cd23d0a883cbdf048e3712674cce9220e2c62648cdc316aa0dd46d54b93972632427a1c18f1e8532b666f8c23054232b2890c271224144d68978cd299c33384669513380921082898c795085944be1238b9aa25b091c66e511d84e24472895c2030ed944a62d990daa24b09c4892512782720bf2584cb0903ce2c5a892c26d132d4436029910c992332441178ba49727091c1188b929cd719a40c78e6a9e9b063c82d4b7d82fa3d341324b7196e22df41b78b6a96db0d4c5b6512380aa107c1b542e785ce0a4a890c26f1115119e518895314f2119c544511f946243fc468511b832216cc080866722354476137826d10b5446e248872922331a6c36d875322311a0e0118682a2330ad408a82a10b9d319e6338c6f1901445e21383df0841445632e85850b9d444e7248182a223012c02482cea21f199c881c191092139e665a9103161d1bfe0808f4e8d871b0c37f8e78a21b0af40ed510b8bd6132a884d095066533461b88cd0a20f0dd466950c3800e430a882cb1b06e2337a86eccb521ba32fa735ce6b1f81440e1b88cb68e0f1c1c2484f4d85d6020c7a6510185d6089a86dc66721b5416e19c905b0dd543fe0c7873aa1fb09d44ad50fb9b520e7c5ed50f98a5a272a87bc19721b543d67808490a1e70d4c20a50f184f220e2877c5b30b9d43b60cb873a9e1723140c78f0aa1d709e443050e9830202ea6f0c37306ea3782873cf031d121fb2785c9fb0e7719bc78540658e760192872c27512d5438e13c8870a1c315341dd50df84f221ca1f0cfad07c12c960f88b24a1bb0e7c5cb50dba0ce124286cc1cf0599435e070890ca1ab0ea472250d38bd610ba868c5b30ba5433e0268ebaa19b15341da50cb84f209d442650c99dae1242395c09f04c9154e39587430aa5431e2f98512a18b14cc51c4db9862e280a665cdab1b720e4c5ee4be397c60e445f04b9f973e332c1cc8b9a973f0e7c1c88b9e9bab37546e7500fa01e03a2861c00f00d943060b9817d017542fe6fe8e0f0726305a6eacbe90726375283ac02706ea1a0e02090750d060192670cce107262e9285ec19902b942ee4b6831712b142660268368998b1594060828497332e64122824317492e665cc82471989410e01c81bea047027c80cc19901750a0e06082828caf0fbc32b4e6d805639b277ecfdd1df93f566048fd49eaf06447ab4f2583263c927dcc29f20313e6601590428e9b12e43a64ba397463ee278bc18d1f31119e2338f168e4306743904f47824e3d1a246c47d0919075611d90ba8217042c0ea47958b921e527f2c31921313f6e01990229f0317047ed4e99864a3e02397c3410e5d01f60d0807c9c6f) (q (ReplayFast.packedGroup 6 0x7b45a34b13962e2c441b78b12a4d7018402f883aa4d327a44e0858513cd499e1768f8ea4cb30841508caaa4b3150c728925904cd498e24f84990a210a3e7b7828e9fd713047f55113a2263942930cc7b18d20e3c639525f801e028c0ed8e50a4b7391492d83888ae315d42b88658a4bb170432c85750841496e0518268a4b3028c1135257840a03e292ac4dd03b5494e2b585690cb149460fe8072a49f07fc76c524d8992169a925c60705f9492631e82b68b7716ec2dc84aea48f0cf40b786eb0d363e42922c6430c353ce60c98f390165490e13c8e8a9f2306347c84f0f9e1e3a2a538c66b0b6d161e338862e8ab319142ac45838b0609dc2c48a708b07161c2c18a22a48314e4072523f89c6196291ed0b70a15292e7f08a4aa3fb47f46da51dd86e2352a7eecf2f04d615348ee4ded9fba007c775804b04d532066408ded18cd448642e8279136d33ee0ef8cfa94970c0452550eba1d6271a4f2d12110ce09e44f2523b913a09bc5005239a472270c18089dca4730c4c1818a12990332046fd47d38fa6270418b89e88fa70c4c18d8a228fa31f443e9801e9ac312840284b1d963a35146b083f71871078e69981e31929414618b866320a23e7a91bc521070948d62cc923388e218da918c6530c921582698cd291a620e6c69a522f8a0e14047495215832e48522abc50309fa3a4a075c4ff0a0a3a4a072c66d0aae0cda000c0eb00020392863c4db0a1d13e60ff90c6899f010c2a884b103e2133c1b984f8a45b05b41d2522b818603046be522589ae402a618d039217a11ea0a2c141028a30c23a6c0290e9932361158c8ca34f16fc8d34fdf8b823f7a8a4c5c922913e060848f809d1f0c9c7474d2b9a6634a41b78d2aa267013489941e383c633ba7a0c1011e8138c6004801100e1323664692251c6208cc5e34bb39766093411d8c8e97672ecc11a8b9a83e707cc36286ea8027002c0098070a45301348524f4b82323c3c19a4e15884205ec2214d5d88a6117c53b4c819c2a0fb4640476b9e961dac6ae4b1d963a30f41f88c32963b0fd41f98d4a96132c2458e52278a3e096283acb5519fa36ac83a8dc2a44b323411a8e30a4470404780c18b01be3c02910c8fd0632259a703caef06ea2f4a5c9cd331a520dd45984af595ea0dbc57e4b2386ea0dc47034b0997262c8c5844c51989a315c1f58c50a43f13042618d4aa0eb07a483a4dbda43e0fdc1f68dbca43f36b41f78da49d2315942c74cf3884210a258eccf3167a2c745854cf399e63a446424cf383de07846794f4b9aba0fbc1fb8d42963b07bc0f18b1c9a8f158c2c74d3f83163d2a59acd3f167a2cd41b78b329a7f351c1b983751a7d487647e83051315486e5cd8371173947fe2bc91fe897712ec74d52199a5234ac1b88b309c3b35246a88371167d08de11b8e1d1a11485e0c491f687b73eb41ed5093832e063c46d4c7598ea0fac6324c3782421134849476b8ed630da90acf211d0d2ffe1b88bfea427086c12b48a9832e063c0c488a8a42310bc1e6842ca41b0864096832305f51b0626a86c097bf2d5c0558bdea19348347ce4e958cce43248484de78a3a0ea41c242e1856a05ac1704de588d618ba5f7c1951d290e5e5f78de5072e0e841ce8de6a02716148098f9e9d2b023c74a520f88360442809d0130ba1483680991149f431d848144e578206395c7d0520b862e3222904c407085d1d7e3af8f5ea40f0d448144bb197624452902c7512229359e6258d67053a32ca901c1970921419e3339066a40316142e851ff81ae0f7a8fecb5706e236b28fdc5b321ed47e60288420a29f01148a750f78cd243da056c66700ba3d440b780aca3ef16cc82d51b38ca619348d951f582c2101c0ae51f386de31128f8c36f18991b0602286c0a27304d489c51ef9b3a15446cd51ed859607f416751eba01218d28f4c10f08591c1e3838378a3cf19a419c42b382020aca8f2c39318d1478e2b78290a0b719a482d51e19d6a0c8c8374e778086009473b4f4d8cd23d324a8c45f08922542522ce6b1489477e00b8292a3bb137c1b250e982ea43a26b9c2991ae5476e6cf8c4b0542359a49dc301062a0c5c49d51d98376132a51cc1a9034a095a493ca39063a249a50bc59d212924a60c48315238624a40a3492d862a0c044964939862a0c0449c43d38ca61954255857b07a6007a49bc937124e0c1450b4937862a0c0449b51d78a3a0e228eac56f1d6101460288368a3a7027c05d48cf9152038c46751d18cba117478251cf862609da8e6c45d21cd1d7e3af861e9e03116c780519f8b0a199c8cf4e9588be3a52024c0490221461606f89749f8745b413b46838322461439487530cce04047e186831c19343e68782389f773ef47dd51cb8322199c88c83130dd61fb288cc1010b6644628d6c45b2359419e8c285b120cd4726223840ca317462c46451c78206456a831c66120c5471626b850ea387062418a8338a383069c0d2820a87ab0f542bd518d88b246328dfc0dd04ed450e06e8315030a450c19c51bd821e10aa8a1c6eb0dde1a6c3529142a00b04042d99004937f45c44fe4909937e0c541808908a31f455c4e3511d862e463a4e6c3071399118633080dd08c11aa688e86a8a03b3e7c2c2901c8fb306448c28ed70fb146ee18a88608fb3199c3ec51b982f639328dbc7310de23e7a8dac30721d9) (ReplayFast.packedGroup 6 0x172c7228ffd074635e40229150808f000c040803700e20e7c68e8cf7073235ec01e8047011634347208e448117079c0ea86c90d7e0732040c00307320e7c6bd86cb1af23474123855100422d14040808b210a32aa045cd1d096e07b40454133830602e4039408b9a3a1ad43688d6924a202a413d408183fa35a2010c021099d006684b818280070e7c1cc8d7b0102000c043919d04d1000e1cf8d81000633dc1cc8d7b25620e846bf8abf0032022c34581331c960b162908437071504ce931851307660e2200cc39f1b0200640018cf7073235ec36592b1074235fc04084dd034e0d2455f81db0c1210d421b8439068640a41628e490266060c00f80b900761a2c26385ef1db10b1655f8c430172060c162919d0cb2157c7258512988743a4945842c8d970e9c02b408b873e000c67b8d8125620e7c0018cf7007a0e646bd83a11afe360400c84dd034e310c1a48abf0c1210d421b83b71afa0ea41bf83bf0abe19643658511098e317c65583ef01151b2e28185ba8c134104730838686870e7c1cc8d7b074235fc6c0800319ee2afc21b83b707520efc2af8659057e35a2040c3ab013e0eda001c39f0032310c01483a11afe0e646bd819f068602041d580950712391421a849f1a1a48ac6be805100f20d146bc804500061b2c0ea4343839239041cf86091af20ed41cf83991af639146868079008a0d0c0cf8019188600a46c08abf074235fc2ae81d50d961b2400186bf2456411421a81dd070a48dc6b485ef24c518261cf8d81157e0e646bd9027074e136c75d86f3001e475c7258d8480330e7c6c086090031025604083ab070d00661cf8cf7157e0e846bf83991af6006421b868b1c9602526c2c39f073235ec72283b5076e34342a780a9047634740ea86c90d9e09ec0ee81df0a22131c655468b8aba0ea41da43798942126c2854019803202568f6842e80330e841cf8d7f23da11d40ad84730ce2006432885d70c6100661cf83991af60e846bf8abf23da379c23986711d9635f41a290411a1a146403c823b08ea04f40cf83490cb214843109237071636141d3800f003212e42b18d7906f248bc26a83bf0d5e02a475e868b168a008404a4ecb8ae23b2a304c39f0c123602959c43902a211d2304c39f073235ec1d08d7f157e13748f692b3085e18241cf84c702ce35a2959c39f256307fc6b446098a1e157c2ae86090a421494932927783b6013c13446098aba157c26e81a7069216ec25783790cb2182423951ed873e0e842038d7e9cdb00d48394721874e0da2045c0c3068a00a40ce82a90e4239b404586b09f4315b46bbc43507bd317e2628d8498830a7c15282a918813126624829d054635da624cc5f052e3122504c1cf04d5154e7d08e6886f319c42ae9276827f19bc02c8f4f04ea09c40cb8a710cde016407d810114121244876872905fe1c143a991ed04ee13bc87b83790ba216ac32283510afa154c09f913b0c3218dc50751ed88464ac44ba413f8a9e04fc03981cf1f2504fe81480590cde065c538827104ea03ec0808a091eae036c87682ff0a9e47b44ba842307f2058c289827705ba23bc277813f17b547b6814834b0b9219bc02c8487256247b4034921103561d847e591390172060a504c973138221dc504809f0b92073c8f68e4104ca09ac10c92291f414ac60c78423145212448d3872914161a6c7b452af945609e443c52ad84ea09e442f52ab827e3fce49d8ff2a55310d420152a7860209da952c64f24a53dce2438f72a547128424d8510a5430ecc72242959ede0a5294fc3e301e62c7294ec31504ed1c7e18390e682d3043c2e48e69059e02d60e782dc815f02bc0b480b48ab3199437586ed0ea61d0c2ac85d28d570404355443388920df4782871f08654a6e0f485d2a5330a84652529786ea1a12186c4970942169a170c30d05c107860f08b30a52b240c1828219132131466de8c50a5270b7416652918a02141c257528f835a34446c2829d18d54a3624f84990a154a2e2df82ca9a2f3dfc0ae4bb38a7e1582119cbb31a2e334c1198bf69e27005c00380f0907f17a478940c7818e03d20a2c18f032620fa0a1c1451706050c5dc41a1834201e433c44cf8156133a841c4c12106351a922c66304e214bc92280e4a2f7198c75286eb22f61ba2921c0c307de48162b183c6826704cc06c42e184fe16cc2fd92050db21b841704e89814e015a538ca711d12490a944c0e103220452943c59b0b2612ba93cc19902c104de09b9278a50b1314285461d8c3a3d648f35283927e236c06e8a1ea50303745144e5d880a29da0d8c1b1005e030472e527f88f63f3a93ec1390c220be293dcadf07da2b5a2cfc4c50b3d49e6099801ea4ef155c32c527583021082939c17d08893cf609c8f3ca4e3182430684ae8d5312fc354526f810a0e2a763c4d90b8212ba354c3eb069e3b1c1e1c47f0902158c1e14357890612041ab40bf806e01c205ec0bf017a0304354509b8b22165c84d52658b7e19628c1c5ab0caa0adc0e4826a9cb3063402d8e58a083021c8204b478766027c728805780ae2d1a8afc50309fa12ba68ac5bd0be9344693282a9053e310a594cd111a2a0dcc5944845a2be21840498844a2bf023c0488904981f303c5fe836f17e53346048918296272c4c8af8cd0a4db213c02e88ae9197232c02d8876968f139c1b44b179626)))) (q (q (ReplayFast.packedGroup 6 0x5ac07e819d046a125417186d5034514ee33184ab093a12a425187cd0f161f5c29d901c8ff706448e847d5862e0c6c3e64755813e2822385c46d12751b961a3834b0b6216cc5e6455b8e161b941be922d0ab51abe04c8cb08d23062c782873108fa0d1c1a587550d56040c3fe87fa8a7716c42d987d4899b008c26680c31cca1a4433d870d0d5e0f1429d90311fa10a162d9916f050a173a32bc0230966195a28dc3470696040c080851a9a1b199c1a3834b0b9e42442d9851a8f570d1c1a585b10b661eaa40dc3470696401c802881b20521fda67dc3b5077e338605083b099a3198c79c4cb98a7232c65178810986f1a9461b497f9e7a11e2359c26f011a25fa0bfc17f0cb10b262df82c88793120423f83c8827f1acc09f47c18f860d4c3e04c8183f6076a5cac29f1729208e26181b28d0b12fc34248218ca218c23fed0291041146e3fe90291045078e28d81e2989349d41d84c41839e0a42615cc411891306e15f81da979b1fe4814881c973f2e7c415866b105d2e7e332866710511eae3d390290f5510fe1a4834b087d28be2a683470692029c1d84a1b868e0d242a083b0927704bc7bc48e99be62d941b98dde8e0f029c31c46e38dc63a1235fd05f0ec2034c72645ef892e128427e8bb2891327f45029171122911de5cf8ce088cf09cc43342899d1209a20b9c299120904fe7f9893b143502fe05f8b4700e504ce371910a817f02fc28984db219e431c6688ffb1eee029c2a6849b1de2043c0998f351c620a4c27c82ca8267432c05f90c70a26136c7fd90cf1eee3bc466880a71cc215347d18499044e413408780b90912234417985ef059502fe0268d2500e63cbc71a81731d2e05a40b98057209a3a24797913f1c6a39846868fa3021e17c432c8523017e089c05c8476817f015c730913f209a38d468681730bd63cbc74b804d068e069c7448071006a043c27380bf05123cd423386cb02661c1c474813f0d7e0f6a474cc3102c51afe35f832f179a0e4c1ce8dd2827f01644bd88af12fa28bc09f423984720a946244239847230ac14d8c1a84730a641538cb082e7015c7978e35021e05cc05c848882e73cbc71a8e6900ae01341a3904d034e3a2489f8e611a1a01c401a8e311f46139c05f817305de23a4365905f0526428c2538227190208e4217840d0c560972640c25d065e30c60a98396817f013405f4c259eee429413548e991a21d823afc65908763472144c27505110c46188875e8e0f108c81c8ea102ce08e2233c4e7034e0d1c4744289868e41346bb8e8909ce44fc71a8d0d1e5e043c0268071006a105c3838423034e119c0c182890bd623a481c8c2514db29e453e904914550a266bb805700e6013474484671e5e38d4087904d03060d1c273913f1a1a01c401a84170e0e108c1448e31034e39a411c903920be29b4612816311c6466453c4467868e41346bb8e8900ae139c89f8e351a1a3cbc0878073009a01c401a84170e0e108c1448e31034e06642338e690472417c536cc5114da29e211cc67104723452233cd7700ae44fc7448073068e41342738e351a1a3cbc087804d00e200d420b870708460a240cc81a70bd6119c474c1671d41119e1978c3108cd0a267308223051211de0c188d105e640f4945428983320a2494585eb0be2196473f860708ee119e23388e9184b30940f68c808513069c14482f1095e19642f284ca94db3144474ca7d22e2251a383cd771e5e015c71a8d0d1cc244fc27381a7209a0d1c2178707044605a414482f1095e196433b859d09951c1e6bb8f2f1c6a1c1c0b448dd8dce19047cb47079aee38d415c805906a223744748a6d150e0644337870703da32d45cb86cb072632e246ecd771c6a0ae46bb86cb11ba299c27a8bdb1b520e4c6db48dd8cd201641a8819719f6237452490ff060228826bbc04d1a4b3ddc852826b013e01ca68ec57107bd34461918ef29a1b138c2e48ffa9a1719ac277870699f713d438349438892117c22b894299ef19c42fa8599084d334627185bd1ff532be22e8457134932ae21d840c945f25ec4be88af145e23ba1edcd1107b521068b888408dfb130c37e4c5fa196234e8ce824890f721841398958909f213c469887a909f09d413c884e913f09cc44f4c4390ba09b443848d185824572455d17f1156038c4684c298c9215ea5e4c96711da45c44b64b459eee475c5a24225844a151c78f4b459c8a099a55fc5910b2e12ba37ec0330dfa0d3a469c27312f92276890827504e62272448d23b04e2438a367c89104e62682364cf771c891afe94a86b3863a3fca345c40b20f919f66148299195d0a162b282848a37146c64381e71979146e0f68cfa89ef130c4694249813e09aa11cd09b0b2e3a8211bc6731ded08b617f8239045a08da11ec2ff049208f45cc42498a36328c1248bc6899f133c27b884d00c220e227bc05f00ba22b2267c95f10ce016c45f44b78b9246021ffcd25053a30f21edd28f19a90d0e21a91fe839b35945e4823b1a15022e10f860f05f900667d6843507f20f6c6bb841b094e0062040ccd110cd011e1ff8fa080431b24367827a80070e7c0408cf700060e646bd8d1d008e2d140208021011635e47fe8d0c808f0e7c68e808119ee000c0e684b71956011c1018d68839b000c0f3855109a212c41cf83991af61ac435986c70cf619f40ea84f71a1a) (q (ReplayFast.packedGroup 6 0x71402c854300362cd40f58b1280371f7c406916d00350d261a98789092a1e4208bc117068e0d2c814880d0f22471c4054117817a05e41688015001a01c41a484a9022e1e221a4c0bd02f20b4424e800d038a005403883470be62c4c59a834b20521eec3f18a2f03da2db43f04117817a05e40c7834705a2003400a80710be612740e28b130bd62dc41a5902906920aa487681170d321a6c38a86eb067218f4517881109521f0c08190f289530d1c05e85f3166a17ac5b882d1093a00340e28b0905722c5a1a9c3530ef6016c3df435380c201743ba4349868e2c4c1528b7082f30d240bc87c70f36005424e84a3001a0d1c40780710a1e01842458b4e82f30d241a3834b205205e45178352892b017c3b943539d920d1c25484950f121dd43df87c106a512561a382730efe1dcc3be84950ef512a6764834724322cc43bd87bf00b61e420bcc349002a003403884a902f1006e04f801d002a006c00687d1101a424c80c8f370f521ffc182873a82f302f404f8f190a864a2c33a85bf0956007405d81790cb20bc414944a9801a005403890e8892b0184254435380ba2d421a4c347069640a424a879b09da14ec1a9834910250d4e41480a120321ebc87683150fd10d2624a880f068e0d2c814881f06920d4c6d08daf072236ca29dc81f020601648ad882889db12543c184950f360d1c1a59029103e040c414866f1ea2203a254c35316a1125605e85bf1ea9122e5a8836f16a510fe1b883751b610cfe33a85091ded0a163bd81930cde0a145178808867711cc1cb428581323d220d1c1e119dd067e1ba8d18824b42fc6058de907322fe205ec42f017a0a143c2879d034610fc41384ab093a12a4251833f024a0cec3eb882b0cde28bc40a80991d32067c3d8433f817a43b44154285817a20ac87680bd050a20bc255849d0952128c092833b1e121f5a142c0bd10561e740c881a30956007424e84a909460a143eb823504ea1f2439d82ff0676086476d8c410e550cee05e92a710090a1605e882b0cde480c39886f10f3a06441388125067508d63379214833f04842268690824b473c05ec235227a068c21f861507c60d1c1a5842d20520ad4245910f0e4a1c742fc80bd01520ecc2bf8495221e1ca43a986db0cce0d1c1a585b3223643448b785cf09da0dcc1ba85650b1e37743a4870d1fdd02f688787290ea61b6c39881910ce60d1c1a590290cce11f430a83e30bfe04048b4911b099a067c0208023076e45bc8688487067e286c2a0853b012e19642d586ab0b9e02f42b284b30b1e1d243698679024a0a122ffc7f300ba1de22fcc1a3046a0d1c1a5842d20520ad424585ff0bf228bc1db45f9887e38343fb910f0e4a1c741a483b30fea11241be8f4716e61fc423885431e6e17e22ffd10f0e4a1c7421f8015001a01640368e0d076612563fb87f508923d1c3f885431e6e12542fcd0ff0f9e0c643d3448b834610fc11a8347069610b481482b50ce6122a2e9c3b70a82160633985608917122c2758ef68917199c3cb878f0892122c394875321a115fe3c8910f0e521d4c33387910fe616cc8b48e0d25361a0a29dc34706920d2c3288653189113360c890f4856b28bc1da4235a27a068c1a3834b0dca207481487f90f320ad411a8b9f105232e429d87ad099a1a743ab85d309de2032266c799030a0d1c1a590290ff2040426681148a771fe421f882508fe1b94255801d0fce0a4474788010bfe09fc32386df22dd08d60c78101046a1b647e081c91dcd08d63728699022a14ec40084cd0fce0c0411a453b892a1eb4266c0dd0fcd1256238832709290ad63cc8347069640a43fc8101087e20943c0818d056a1a6478b880c856b1e04357847f0db21a0426682b5024e09f474788008a5711c4206451b832e3a52266c7ad0f0204843578680887f11ac21f44958ce63df2246c69b0ea6045415385ce846b063c334834b067241ec37586ef01b61d4c39685cf0afa103422384711e061eb20d1c1a3092a1f6c3f788330f3e146c255849d0b4200741a58669046a063c3d9848d081a036c83d90a105fe0c0434d88070dd604b419e92790f0e09e413988310f96150c90682191dea1944133829117d63d52246c18f0a36111c41690e7091a1ca434d8753022a0a9c686449583461fbc419879f0a3612ac24e85a1069619a40c78313067241ec37780db0e5a10342238f031059112e8f88c4e855b0c5c3f641a3834612ac24e85a108961e7433182ac8897068c255849d0b42112c824879888970c5c2c2865d0696407411a818f0c821eac30e870b088e103406d84511035068e3c682770ee2068c1f184ab003a0d1c1a5818f0fce45c424a87a50e521cc4396870b0d361c5c3a986f10fca3a942fc844b05fe0c1c3ee812d099a1f8c81482911de9133623e865d067e16c4081909120ca353c8d087351f5e16042bf84cc834714ec0d1878d031e4644377872d0fce1256781844b22e21f9438587a4834714ec33187d5093a003471f84ab0b42068c3ce82ad9f3e1bbc39682350f621c2c415882708963c0a11ac01d001a0d2c09e914301e247220d1c1a3046a44543ac86f10fda1e6211ac4ab093a12a42518347069616c42d9879320521e3a0d1c5850cc60cfc1a58f9f031e407437586e722f619042d685af0b661a6c36b86e10a5612ec8288447081a036c85082af055a) (ReplayFast.packedGroup 6 0x2c4e5898dd896b7024c0488846868f0d1c5ad8dc696bf381c5ed4af196be091c5784c1b8f3e3f6260bc4e518353046608824504862f72608cbd1048e3672222c44508e9302e6ea824717c53026338863096db09b45b64b19963233741b88cd297d300443c44bcda4c6089a5d9c6510c9217d25d3c31b063225025cfc52309512e6608881828f4f09b43d34b5b9ba20dd45ad4b739b3e0aa46254b6d84de21525acc26109ba2d62145c28b095d2d76138897c96b3142c5a9c5bb0e752d465f48b98962f00245384b1386ea373a372c0cb003d0ffe1ff86e4961332947178d6495932e847d38c9e958b043421043ff85520ffa54fcfbb153d2afe260802f209d2a7e7de8d3494e3201c1484a3b80561272519c521071910f621e817e945f128c32c4a1b939624148b889c4826b04d4098801e92934234887493b833220123d4cc2b0f52307a306c37f0c1a49cc1d8492f81c219bc18a91ac91a3088409a8f6104d1013e029804f03051f262b187c890670bbc0c1428385420a0a34bc3f70c661a5c1424289a27e0a223fac0350fe90f9641983e518ee0fc463143e587ca0f9c635483398ea31f2418c083030520be1c483870a42110a416cd631a920dd41b78b3f24523542381cbc517760dd41b78aed24522ef2243c4870e05135624384d48f3b121c3ce44a9890e12a2147c487051d1d7e243875e9057121c68e4829890e2342413c487147520962438e4a852b121c14a4019890e0062063c487018d208e243925c903f121c851481d890e48f240dc487222515c62438570902b121c9294813890e3c32408c48724c9203e2438c78901b121c85b480b890e39d2404c4872075201e2438f6e900b121c7cd4803890e3eb23b8c4870ee120062438f708fff121c6834723890e1c8a3fec4871d811d2e243874a8e77121c39d47f9890e396a3fbc4871d051fd62438e468cb3121c32c4183890e060a3f9c189060a3d1477043e1890e15c41f04055890e01541b447f18942126c28747ed89361432327c4a10b49121e3f684870c9d1fb656287ed15911fbe00b82268fdb0e7c54f47e9870a2f5a3f3c0051e4d03d620380f48fcb137464047e384ba095c10f832e8fc313742874487890e17cc21647df89820a7c74847dd89de13cc48047db925e25223ebc5f305b91f5608184cc8fa3117474047cf886e32aa3e6c18f1cd647dc08081c909d645dc89b47cb8cc23d42035c00700d508be263822e8f93030c1f683c48f8f0e846a447c5855230fa3e1c4b705ad1f0608086d48f7f34dc64a829f1a351ef602e8b308f772c2c7c58b2e86db12dc1b647b3987a30b414f8c188a37161428d47b1898a169a02ac0551b151ebe3358f2c830f023c0c3465f8cbe161430d8f5920a91eb6046826f1e491eae3c3815e8f53331c1508ca88f4f09bc04f8854845f081474e4021845e00840ea43c781860f1a2adc6050c6114e622885390ab51e962a9805722911e7e32a864d0be91e7625787230a151e6e19481628e0713740d384c50bc6396c9298523095d135626f923e808b1354022835f0e064112006c00d157d17be00685ee8f3300347bd4797801a4a423c9c00d250d1e4600692708f1f0034763478d801a2eca09bc00d026d1e2e0068d168f1300346f64787801a3dfa075c00d01d5155e00685568b7700342dd4785801a3cfa3c1c00d21351e06006915e8eff003489c412b801a04aa3bec00d1fad1dee0068efc8ef300347e54775801a3f523b9c00d18111dc60068a328a7f003429f4759801a304239dc00d1d41059600681648e6b00347494725801a38e2086c00d021916a600685a8803f003400f44af801a12ba385c70b174d1c5611f824117ed1c2e11f8241182d1b9694c8c928dbf17ac2d0449d8aca127236ac18f1e951b3e3338cda84730c947b241e185fe08e20efc1df03c11abe3028de48d57131491246918066208a341c543141105160cb81448d03003429d8eea8c8f062c76f43d3895a0f4a0a4c1910291118633491a886430c84230463d88ca357230ec66921a117fe22e8edc869313ac1a445f9a4960caa2bfc11f17dd026604c8f388a77468c0d38f7703521d8c1dc437d86fa0f6a276c4dd04023b0a255d1a121123f42254c5d90bca1962251c00d0c16183c8af449d853e3faa0a1c1431a75111622284410c0a11ea24ac10f0b9244ea1edcbbf1a820e7c6ab43538d9e09e413a8856869319b47884347868e2d641b98dcc868f0dc41b78b5c856b00342c9859b1fa90a1625f834e803b0654538401b86e63682006c00d0a9e0ad2006c00d0fd2006c255801d052220a48769157062e0c043d788311d1e200a08bc3db23e632b205ec19923e9003605e833f001901be33a8ef6802b19d42b0400d8036045c00682b506921de43b9810122b61e02006c495022e003413980a9050a2032006c00d002a02a403784950036128c0ed834706a602f21a3c00d002a02a40378495068e09cc90c4495822e006c3de87890202456c3e24353893a00342f981c516110d2e22b8e8086930054251817983b63b9a08bc349002a006c25181db022e3b9c4074117802a006c25181db1dce1e6c03087c6803702f41a3834b205205e416881170be6006c3cd87c700c2203a00dc059093a00340e2834700361e243e187bf0f761f140818b130cde43fc15184cc80370d1c1a4849d001a))) (q (q (ReplayFast.packedGroup 6 0x1d25ffc7f706591d8e0cf8bff188a46743b18248988b07ec60f4c3184c2082a607cc6d06e22c1a3cbc60b0c1e1e5a5f4d0950e751fde32c87f717d1149e293878e97ff067c77381fb0ec707fc7dd42418e2a0dc43b1871506e2486c1208c0097db2bbc1238b559b56454c5aa4ba791ca03744a94ba38c22449a5b6ce691e5d2d765238a3f18f2287a471c5610ce60cca455d17f1156238a57ac8151d610f361e684208ec708fc896462ba46e0e5a110c82f072d06f6312862a833f067c0de82210ec63c64766822a837b06f411082291816432a0cfc221037a2bd411081bd04524494865819f0e552bd678c8b6d04421d8c0cfc2211cc2015c0cf4813893e3b0a2e3c00f174d0bae6608ca705423072136cbed15ea0dd45ff422184da088477b86750c96150c0de826f0b8e06f4136807304be06f413682211dee19d41378673048608a405c842d021e0bac0c1426f8a86090c11482db1f763b9401b8b7d04d63b9c0bb881284db09bc1108ef70cea192c2a181bd04da171e1358181252509b60de8b5d04de088477b867304da090c114825f16da171c7fe8f2f072e043c5d1833108f611e41fc8f3c9747056461845c78a863bdc33a8649194a3814404842d0f2a12545808617181d09be5ae82211dee19d40de85c684db09b413742eb85d60cb22e3c2db0b8e2db25aec2211dee19cc63b4639a1da2652110cc1f16ba06f411490cb013e088480c80bf033214ec1218261186205ec1608107188a44947d1908524ce1dc45d1871509520dbc31c4c458452090c0de90cb013e08840cc8c3123d22d72618c80503062ed46184b5d983e06f411490cb013e088480c8cab017e090c1308ec31dca127c5d18715224a3e8c839836f24ce089c01a84a905ca18e66228b5c844306f41148243195a088431c86711f46499c60f8be784c220443a54639844208a40de90cb017e02e404f8243195647a40c182eb176a18e41da4221995a06f411490cb013e14ec12190e917ce19c465483b51eee38d431c8087176a149493382e517ea1ff45ae82d30fce00341104ca98ce216fc19582e505da0b3c130865897cf08a40de824319520cac16e82e517cd05a61728169085932b61148333048532ae1148c5f05b63b947dd4ca985b6171c8924c259c6a3092652c2471651327e338881096bb09b45ae4c918b9210b25fac7fd03b509be137885e97db2fb45fa837315e51a9e3538ccf07ea3352353c3f307ee339a0dec1bd0d4e3c6473083b68f4f1e9c70c4c8187e60f9263ec3e507ee37da5f4c60b095d2e9e0028be8948b3dcc2e284ae8d4f1a9c0de8a4503f23122522ca45189e2e9c3534c2b894e089a522c6a7037a027c773868303a6291243fd035081a106421646a7837a08dc0de833f0d4d21d6176832c8d4f30ac0de824304523bdc199832d05ca31f410886a70392097c80c85c71077090c17f826f111220f441d888d239621fa41dc27710ea39ac41d4c7d83ee0b5c72881811fa60b3a63cc2e114d1310613b8a0b22d628a2615c20f0426073c0de8c15867e0b5a589c571081906f658981bd18563052118ce610779067e0cf8231165130ae0fc919d04cd30560de8c2b233a3c7c11485c713c9300e006879e96bf183c2574b0198062fe41b88b0087ab1e441ea45c796be091c64841bd837a0efa138c5c70b12315a110d10718820a846b88247179506f6589809f182a406463c82291626027c60a853b04860cac1118221037a30ac10881c903a6073c1308b5304e130ae6158b12844308a4121832b044231e4589809f182a14ec71f84c9233a09240fb81d1003e090c114832b05d643a41728c8101b2327c1e883f918f9327e121822906560bac87482e51902036490884270ce23452640c0cd048608a419582eb1dde393463ed041072d31e6589809f18ee30560fc8c1498ef027c121822920320cca63ac57118e7200c75f462b8c561962631d1e518e52e365c48b8f07222e32620cb85048e315261ec1590335171e2e383f307ea36b22e3cda707ee37022e1c5c70b8612ba589cb131f752d46290865896272c4c5a881fd1f252d46589822916a22792608c45723291c5638a91349817467478f4b13962646741248ba783a6073c522d0811f7509c612182ff04e243b45224b51974601d41ba8715225e33a2589d0cd0426083c0e7809f048608a480c833306560b5c303824495e3176c2f38658948b23945228a868f4f0fdc1fa8df48f3332d465e836f196d09162f085f10cb1090e5a88229182203e45a88c110a76090c5d3879915e2394412287a695e314ec5a88c11174e1e641218af1162644925d3c24316a230448428ba71a1e2bc45898b6d076639146054ba78486304489283470d96302a121cb51182214ec5d38f770f3231041214799806e46743cc826b00223bea121cc110486449260ad19d04d52e9e6088b5104521db460a8ef70ce6090c6088b6d20462e9a60acb51182244948428242848b2c4c5784243848a090c5fb8aff06ea3052608cc3d1821313e7bb83b6987b30f45a88c4b83ee31267bb8c419dce0eda61ecc1116a230ae0fb8c1f9eee0ed25f3ce6908592dbe0758634965b2d346cb83711b312bbe5778bd306e22f52595d149085903a677680e8965337e46f08b6906de2dba0cfcb29165a067c5954b2d86de0dc45964b139626091c5f3837517c1) (ReplayFast.packedGroup 6 0x1e1e01e9023122e0ccc1a34119831e2e0402c80b900d204644e6878713fa27548fa82ff1cd532f601e918a8fb322b44b5896722d6256a111c95f117e1f644f141d78cea150c78c91a3165600f403785090a0625b465e830712ba088c0eb4cad80ae136c8a48364939b27348764cab995a230a3ecc9e70fb2273a5ffc0b9016e060a4e6c9cd1e9d29165ff8a5683bf2cd40ef4805948a196216dc2db013e1a0c16b833f05b7201401e8b2b12ce0b6c655900c900b46742c082db965600f47738967115a43fc04f81a712da45c418388ed12ba066440282bd221a0b6c663c6750bdd2f8e29d84eb01d62f8c2e84cbd807a2cac4b391cd12d932e68f58ed29963064488790db0e5216cc3a989db240226f21ffc0db07fd32b645e91fb118d32ae4ac82dd21da16fc180919d10162572622c18f062e45ea5ccc8bf13ce273c4f1911b1381046608c8101188a275208cc1190d361bac5c0915b17320ce23e6c9fd13aa2e643e64c87917e273c37f89e28347068c64a8b0f03ca321a64bc6730c692c7e2b680d883bf08d44f141a38346077c0f58b1e810b02141c3490b93d2278c8b8890a965732ac1d98057192e2cac78c8e45033e0e5a655c1dd192e1da45954ca585d2207a64bc06f0aba2cac2df8c970e4601bc27e85030a762d4a64bc06f09fa140c59586750766157440886f3192e32940d38791013e4064654c479072d329664b8b2b00de16fc2f990e90599325e595867500de157440884fd0a0616fc0ee8fa300261fdc7c78f189277066471480ba865b0ccc49d832c98f3157429d8c4f8aae2092622c90722e2276a595c3b31e3239148018bd6922f245c5958b9897ff242c18a89c097db20547fb4be38afa3b4a5dfc5570bd23b4a5dbc6071da52ebe11a89fc974f08d446149cd81f6040440289cd13b52e6675b89fe970319a43318a04922f0c5c18a891696bf43b44fe45278ca2149a595c9cb22e224122fcc5f906652c9e2e48424962710dc239453f942e46cc29f4a57a1da278a30dc6630c363d647cf491b86260c6c49548fb8892117c47d47a788ba1e9a181c3030632246a4ccc725003e060c06982ce91c704dc937432191ea22c44cd897306422652028c051017520ee458899b130625cc4ca89930202418a419c7ff1731115e22f845711ed20b64d4845311f91e9e23488fc8f2b00c45c047038b8a13a20ebc5bb145d070e1f987a6833f12542164179846a265201ec82d033e00f4281817904520704646417982f2067c33a855d1022140c01e82290352148c2519259044e075c00381c300e21c0c11e424b9a4e32541258d3482f300f41148795038206fc24b800502f11d8e3b18be28f2b32343ca882d80de067a3cac03d033e19d40d485ef045208f43ca925f24cd1e562ae88248ed30b7459547638732372238ac55b08f519364bd90ff115d13de08788331cd1067e78c864d21d20ecc722819f1fa600f411484f7038206fc24b800506d244ec1cb419f89ee00f40cf4703a0460caa326c03d04521db427bc03d045b0b7454f403d876600f427b822d1c8a193227bc07509ed193603a864d178e0e445df464d80ea093c1c98d5689ef2eec1278d48807b00f403a837d9a7a34e41cf8bb886632c2c64d8371193108f603a823d192e2ee41268d3c847716f4088403d867e00f20e6ca69147e485c49f403d907613dc646876303ba1c540fb8c8d1fa6430487481a504520b5c167842d085e2c4c3ca8417007a13248ea856f133100f61d980a900ea1034223803d203211b404a83db039a0cc403a823b1ee907366848399175d00f603a8769039a12cc1f1822911c60ccc326853d214a1abc1c2803d164e1c0c7408a6506fa295a381c075105a08ec3814b27964e4a5c6824795885e10b47e9913b0f2a38ec88488e29627069401c8eb501da1de480c49998ce61e3238ac4f70e2920ee27b8c8d0452495c38a476389ee3234114912b0e29073603a81cc8e2b01d4361cd031a6a08ec5db45c38062306227bc4f7013e1a0c16b44f780ea34d41d98e451a520e446964331978e0e445dd426f8b860b2a123c5f32515090e0c08e4904d508ae0419100833f08a407c4075845601d429d819f048608a48658543048e140c27e86750bba1cec5ff4247848e08ac16e42479f7608a411580f9033d09065d38a30845708ac03a83be8457067c11582011eee01d41db423f8012207a115c19f00ea08ac0ff8c4e8457067c284919d085a08ac2e48ed084573eec0cf8509085a103c27f81dd00ea07ec7288f7700a22fb441d86c31b66091c5ea4169902a2c4a0a4c5c905ad01d60a4876300ea067c114919d1c6e08ac1218fa324ce209203ac09f2032052403a8763033e090c892919d04d6137428784c7188a3f74365882508460e5c312847a8293067c03a87630a2501d603a8675033e3b9c26e85431e321d8c121822902923b0c7d192671021052603a8229033e19d428185431dce468c04f824320320cc42ef85bf1dc63eea03ac19f1e321d8c121822924c601d41378fa302d2089a03ac19f1dce13743b18511098e10bc1f1871524c6150c04f901900ea0ecc5a3824124b60e5c23b8447047e07ac27b88b1132a23d40a48998866313f4517873b06612d265a48d8906e2360a25dc4bf098612ec676481d898a188c40e42fd85fa182c5af4c77898a20542d04c458482)) (q (ReplayFast.packedGroup 6 0x33c0c1419f833e0b647314c6f873e358a617cc95185e0aa469b419f83ae1f1c537819e98d72d441c547c798d62eec3e38d4498d731ac1cd839d178d31ae6af839f1785319e72281d698b73234172823c813319b404c4c47a1da22d24e6c6710be90fce63383f31399306e64a8c2f053a346a5a8c51d16a12e0e1ad8c84963b2e0c58e46f3a3ae1bca60cc6070b4d28ce51990a710212e0e21a876a8b8f46742e34b7d833234425aecec30e9e1d2c10c8ea892ef25dc4bd91c7115d2d3664f82d2968f08641974b2b8b2e1cea58fc75705251ece291851f15e10ffe1ff87b2948300cc5204b0988be25021f9cc6718de0fcc70b4a6f874e3ffc84c46f38de61962409c46f02c508ae5ff822b10262df2524ce61176a1c1a4c1ca4904ea19b44c189950dfe22c2524ca6f14ce1c7c5244795805a1e52520c02b005e2e224d2ca5b04ea264a46fca4111be29aa4c4c6771cfd1fb625087ec91bf1bfc46f495792ae43b44cf495793120c1c4d247dd8fba255c27a88fe948f1dcc1354a2f9b32366c1b78d96942b3e543bd49cd9bf60fd46f9474f8096027c3a7499980123b124b0c655059d255601e8072921324241518297188d24266ba829d18b523460ba815c8e171c2c58447ad86321eb215ac53b05691e2e29d878a904714c487c481b84121f5a181c90906260c0a34bc0310d2d1dd633490ee8eb314ec3ba460d8a761d6213dc07504f515162a2860c8147028c46847fb8cca3f123fbc31b24891fa60c7907a8f4b00f41da46b386321aca3c7c27304691e164b1827310d11e064e6846312a91b064a589cd128917be15182a518ad0ece64c8d49049a2eea163c075183230ec1268b82851704c4145426f8ade2c7a123d111133108fe08f8f8c80a31b0418b831d124900f601e806f0bdd00f601e80510bde19d41d9818102ea05ec27e85030aba2044379881b17ad01462f7803d00a2091a08cc26f034e0b1a028c5ef0cea3bdc01e85ef0b7e19d40d580510232157432c8807145e1e042918257047e39ba1f4c3e9190237c22f7c3b30bde00f408c842d1e121e923abc25705ca0972360c955062a28d22f7c05105b9149e2bc914d0ec10f361cf8c6a840f379c0eb41cd885a48448144095a3621e12028c757007b02543fd878f2382046402886730766291c01e854f015243a410384eb0aba03ac32c842d0bde107417f8329039a0f340fd8a14879b077436087e8839b43b40e642078ce615847e99231042244fc60d40958f1e046402886730ff6081c77b40518ff62cac08c878f104606e45238b47085a10bc5a6855f076643a42ae87fb2382141427f8259012a149c3fb832f0332406402883cd0ef102565a38b4d0232096417f8a470ff61e3c41181fb085a10bc2af83b30aba141427f81dd007a153c05486f30cb210743f4809521da2584360caef24320e7c6d086c119f1025680c90b10129208e523878f168e10b45a6855f076643a42ae87fb2382141427f820b00ae208c5ae84ae969b1e3c5a387fb0232081e1038b4c968f48c47e9878f0766291c3fd8119168e084410990c121d2015c217842d227610841fe8e7d1c7631f460ac25120c12d1e7e9878f0ff6411c5238119017202dc78c821b168e305263ecb2b04b130563db842c948f0cfc3c747e999fa36cc3608d348f1f31f460a92630aba291c33983b30ff61e3c32c86050fd11e3e2169263023228e43c784c7169931f660a855d0232291c51c8c4e983710b4217913b08420fec7394c15846e291a145c53b05160bea5aec119043a3c625a6c25716574a845eb4a4782323c245234b17962e071257bcd9b1a4e07c45a64a478ff604641d98a471b460962523ca4720460cba523c7fb02320ecc50a8f1b09323e8c1c48bd6942b368c12b42e1a1da0b8209dcfa31c6201c421687ff22663eac09d4935926a427c18a8a14926b427c49a49cd88ca11a453d496192c2287a170c985136a25ec4d982e1131525865358a3f14d224fc2d9818921911fee60a82d2826729ac49f8133127e3d7c52347d98c6e156c23a47cd96ba29aa145c21f05160be23dbc0690b52043440184208ea33eac206429985322bdc1c88afe85330e7c1c98b7483af0a640eb44159bee31f46f583e487b7247418e8a2285b7200c415429987b60e441cc8bba83af0f6c7ba8bc68233075c20a81190ce60b6c14c87510aba32448d8878781d619623abc1cf1dcd1d4620a81d7053213ac08c803d195614ec075818f0bde0bfc5af90ed23ee27522f7c67319710a660eb84eb082a046416d8b2b007a22b44b586690532256c1d9896112be32b44b3901b21da259417f9149092a137441f8636853300f459588ad082a25ac0c781d709d6040430e91f70eae1d4434e86d9022a45bc14c8958891324bc4ac42238a12411c3398222882b0464595803d03ae14243db896721da0bfc5df42239fa617bc60d87230019075e11b811983ae3b9c04f8f1905b62cac01e811909d610540e788ad12da25ac4b38bc908ba066438f906912ba16c41114415823213ac0eb8ee703922cac01e84ed1dc632ac3ec90230f9a32c4244411983ae3b9c04f8f1905b62cac01e8119039e22b44b6896b12be259c5e487fb239a0664394830707661c5c4ae8961082a088e27b89648233075c77381c9013e468c16d8b2b007a2d1c111842f0fb207443c381191979) (ReplayFast.packedGroup 6 0x4104383491d8352074c1308b5290ab215413c899688832844182891c8457250c220822a94370c044794a15857e0b5a3e1ca23143e45c448e460d9cc2015c3068d6104c910a63e18428934b17c433b4987839e083a4c1c17d02ee0572499c301126525de7ed84c1036e3fa43ef482d91f620b2381c3610e0520ee84b883a82a3055c0a8818292df0044817494f862e0c04527422b928608aa2bac6db2349113e46c899300b6220a17bd04b23fe0bdc17a8575229911062278465129d04be097844092af2c6c14d8b0c815f023c057435b99160d6c66f49558ca2195440248019d562da41d08af28c2725c418288ee8a472dc45918de306e637ea178c52305e21fbc14a448b9002184c245413b827620fa4a0c371171523a65de837115d9237e39a8630906319cc46f45a180fe20c2245c8010b4110fe065881e84db2ca413683a1073e23a21b2c36506ce127c812401b803610fc245408196b6020246fc53b16dd03ae0758e7291a302ac5b24841a30e158241dc3ab030520ce1f18ebf18a120a631184a88f9704043e547cf862e26d23c4c78921751ec611a89fe8b8f0bc42e34169884605a47c143db90b2210442f427184e20f6a3d4c23510d9006e6d4801b169d1e661508d688f270e7c6d0478986360c4c4c046a78d4e1db63b6839d073e36fa3b6cbdd07362f623a7c6070655021675c904b01091d2e5f28be11b9e0e846e5473f85360a9c61f44e98ca213a2395cf2312cd1c962ca859d095d1bfe7e7832e8d4f36ac6d383a117a51a162a18a148c7b35a465a829f1b59184e10f84ae8bdb2d3c0558bd28bc71cfc0d945c78a46184a297c52f14bd0b3602b82cc8b8b00f41db44e3901a12ba166d14906ca42ac27182cc8b433dac257459b89ba49da2a9c18f1d15149e021868489c3371465f82a9053e31547198d708897178c2eb873b102a1ec221ecb73196510560678292849701d412543f39c4a349a1f4c40508f50f96745833d0cd22a1a179cfb513650b6e4cd8307130d09c618b83151281091e7f08a4b144508ae31e894483c307843d441ed9212330a0f1c17b11a1067e3328e588277188c40641398f22110a08bc0cf1f0902fe24b8ef880e3033c00f4013802600d42e38070809310541f283f507d1004e4aa8013033e02fc0398049084e206c08b84ed183d045e09c8e68802701242178073022e17ac2138e310e5617947f18fa30026067c05f8059087a07b410c821d0276078c124854b180608ac41d844b0f32255c07082a3188d08ae4b7897b22ea22ba09dcfe3027609720f6c43d0bca467440a824909523b0c29184971832089a09cc10f14de40a208bc049085e38c47d18073022e00dc123878905a61e7a08bc049085e38c481a842700e6067c05f895500b20b6c169843d0bea1e7c32d867104923b0c24f84a1052204e41158f3703da045c4c188df088e09c20f6c2d3017e01642e281ed12de25ec37f88ae83db07b412e832f02a613845ff41ed87e607b4179422b809210bc33882d31f46109c039822b09c3106c62842db809210bc81a842700e602e405b819f017e2554087902917fe149c73485f1219a0b6a179c6a718460dbc61041398272045c4d2413b9d8613849528ec30e96125c3a7413992ea09d45154049827601cc05b853b027201242cd859305e613b452342f3809204e471891e3027616642c9859b1fc625540cf80730b4214ec05c80b7017e016421e8a470ee63b0c24f8423095220cc17986130e4a17b4197813f1acd012609c804909da255460f4049827204ec2d08e31084601243cf8bb31f4601cc05c80b7087a1e24124883317ce00dc7618671093e1284148822b1e6e154c12e45ed8eda17122a9c32f02a604bc7c1422b833e01d411582271c4e388c50d4139827604e403980b70b26166c29d8a470ee607641348b9f0f2504e64aa819f017e04ec7d183b5027217b42a98f76827325541da8f7700e604ec2df85a112aa067c7d183b5016e02fc3cf83b10c121c9405c842319ee091c13481391e6e0cbc12e476d865e1e644bb8a2f089607b49558bda8e4b04bc62f4139949220a409c927d18be0cca2d0cfa3027617c42f5819f12aa16822e2ca2104ea25ca2d0c5a10769091e7188fa3002600dc3b68f1b20e6091a2d0cf77017e154e730870717ce1f3c30442478e4a126c12344f78f661e4a09dc42d05ba01cc27b803720e645247d1842d002600dc086876d1c6202e40cf80bf087a1e2412882190caa04ec89d816289ef067c05f807305ba10b42a984f712aa0ed42e285a08897112c62945c59cc23ddc3838ec3208217147d5846b237210822d0c2dd12aa067c05f80730aa60ed421684f70cee3ddc3838b5d1d861d2c24b84a10b421f3a27bc0b9016e39a4087902909ee15e45ff82e704a5317e2368e3a8aa70b7462f807289ef13dc2a94c5f92aa067c8ce8f1f18be10b405c80b7017e0ed41d88a49208213dc7d586110272110c3a5846b0ced2e365c68c6307320e7c6304b4784ae2d1c12e419f9f46067a63ec235143d1d3e31185a68e57043c8a48e6917fe417c29382ef051240a221ec74f0e550b6e21e82da94df149c5ff4247817202dc2df824717fe0b9c14982ef04b1067e0cf82d31cc5067e0cf895500e602dc5378e63076a17c40eb87c7075231f2537ca6f03ad31f67d282c51021034e8f180cf81a6))))) (q (q (q (ReplayFast.packedGroup 6 0x9742e28e7a8f1f3b64624475b8aae48c239ac4cf1661178e25e85e2872b49845ed8c65072a3182131d26704c6196232bc1dd00263f1a28ac5eb0a29017e43089c100be256230ec12b002517d624d849712de40b2266ce7d1f9e3e22259c1a7165508ee408823a891b07fc60b41739146244400e891721d90076488801d11da05cc01e878f108505ce00e88ed12220644489866b22ce1cc43788c2a803b05cc48a89110cde24141f1861503223d7487687290db61d4c246890f003a241c080861d1c1a44643ba916f099a008c25980e98aca0304074401da33a1724181880b0eaa0072246cf5d0e5243b43378191020616c43ad8e9520ce471c3ea848d0cad05ce48286710b321cd4211890f02e6241c2df82d10be905ce488866f1eba43b43ea87290db605cc7ad47358ce22444337919d0f46141c28085090e6a007488188110e52241c36d809f0202460c39d490592222414421878f11da0074488919d121a2454111824521da181c181490d92223d74394875321fe0bfc3398be31ded24164868911007a244c33591030e621bc4394869b032230ac4768911233a09240e7890702024a244824c2b84ea0cf2614c1031f21307e0c6805d0cd2491c79c46618cce19845024a41948219ac6754a41936219944d947ef991a316c3f7828c8f2b29043ca44c38982130c6d64ac58b7a2b125f5c0130402234a5e9c55d16e71fe45f64b25807a461a484c4db0e4117160fd8c48876b17141da42a185423312026c04d1f0d07be6908b2f03de324a407cb2512111c5640785f3204607845b98bd31dde18dc38a4bd383c2203c5b98333065619c4303901096e7078461f8e2104b21b247778396964731ac1cb49518c9630a2403c667100d23ae8a387c6901f1d5c0f088eb03c243048748c1f034a203c0f08c1f03ee43a475a824912c20b5a475d02301e5203e407901901362e2a403c66b140107860f0875783fe234a327cc0d1bde0e4c70542ed80ea0bb225bc9c50fa2272a041c4b7021e020c0c145f9807a23aa2f0c277007a26f44e388bb22c22702176c9cf13ce278c8b588be83c3193c176823d041e388486090bd183e0b440e985e10be229142fc8367227e3cbc178842303c22c8a2fccbd3122e0d1a176c64f05da17e404f901906560b9460545f9841e2fac12b90230eae0cbc83f867107a2201a176d0c10c9e083c6238c2b013e406419585f905da0984122445396e625442294c47a04630fe32784cb04ae083c0d38c2b03a6087410c826116a60cba615c64f183f261c16b4a6788be299a27dd03309f53056086842697cf106c63945c7900e171c32c474b982a0cca274d1af09d11c5648b874a8c9f07dc46944fb8e2a11d2032c06509f513562f482f2887b17a45b042f38fda3fda0bcc43d05e605e21b5c4d506d512ee52d864f097524ce23b81eb05311106220831512652f4e29d84cb11bd2d861bc8ff685330a645b0444d889a2402179c43d05e52dfe8768a5896f737f45bf83711c11174627785d094ab00f4289491b862a270a0bfc6270c4205fa25dd24114a90c3e25d8e9a86130c3c184891b11d91d3e317874f0c6d193e4f0853114b50bbe24b864e8107020c1778c2b08292d2e4aa842092af02944a149099ac62dec0f28d00852f255c14b82a5169519f65e98be683db242433e81ec983b256413a89c6983304fc3b14977853e25da608c9c5063224923b1c7631ba9300e1a38a448963487c65184b119412f9e495845f14692d763f9898a94cf2d744fc45599b0e336414f8e02887b08d421e44f189de156221ec4f117ce10f2278c4f509e2299a179c23505e52f9e2798a6888a7114c5414be599ca31ec14e8d908d2f35246b28d230d2e30ea5f0cedd12f52f7603a8c67191913a631884e911bd2f6e1cd839118e12f664fd8a01118a38344eb4a09a33a28225dfc1cf1eed23ce74089c486130c7c18488f2975343b44f7499195da07a45d4494b9b5a0a7c6b4484b9d660cba424c84908ba212a44bc30113211f3e3e7897a8f4f1e9c5df8902912b225c44a845111351e06360894b0f012f4e22e846912492efe22f89b4912f1174224889696e725444a943b380ea0eca525c45f149502167228084948f14ec52347038c922dca2a4c5490e052ef62528cc68dcb06ac3724b59834e2d625cfc53b177d2076314881c8cbf0c5c32f4b738ca6329230dc3170c3511364d6844d1365257686f8a02854f0a9c7198e2291a323445f9491b8616257248bc91716e6246a5c5c0ef01da007a5b9c319122d2dc618a831312212dbe6eb8dac803b2444489801d10852d76229891085e30bc432c4b5b90da09e44fd430f91de25641878970964722ec4e189c5137a435c6084b1b80ea43aa2f7c1cf229110f611a8a86854f10f42f78cc1054e30724aac64b12a9281e1828a06961b349c69b829b1a35292e2348a4a8c87190c072497f92fe0cba1e8c261041d036600b80d907a20e2a537ce350e0d227e956889f1371265e0e889968fff002481684a1205d0ba60aa814f0ffd0aee15d82e90cb1293e2d981012295031e063815c8c1b354c8ee8b4086cf398430640a59fba029405383668c1b183402b84972281292e2298a8486db1f9c837836c94472dac0558bf894232464452916b12491a063408264932f09843bd45cf8cce173a42ac85504e609d444549439cc2) (q (ReplayFast.packedGroup 6 0x84a032c0f311a60744217809f037606e40fb875900ca045c13740658b721e7c213877b1f023f7c1eb83a700ca0e5a137c09f03761d642b7856b037243a4860826f0e96265c12c4681813e092434082649233233413b8e6b141515562988554904f013c5fa47c5904e00d405d430b807a2fac38a8512847f0c2c11f42f385e6187e3398bec83630a740d845a18c3e3802175c2eb0b420f3414e88a28b430a7c3e24515960e145457f41ef8b42499a074c0e903dd11162228b3a922b1f1c84e81d6916f01744ca448784c2121a457c8c709de231238cc18123f11b760c68f528d3b08044cc8293103e150c3f84105820a1b7438c869d1e760dcc79848a584e609d4439803d1405203e0c78f688fc31dcc78f45d7813e175a3c3c94307691d96194923284a70c8c129468184c230c45f5820c817f02fc942467d977e0ed208bc5970b222b2204ac09f0a763a340e78117043609242d480948bff39841da45f58fae158229ccfd30ce61e1c2b044d1820619bc8be4143847a050c48a44b5901a1ff4108444596820fc459940918122296452f85ff062e2872048c3b514b22bb404890c121d245cc49e845f22aa2872048c883077e024404789e116ae24f21b2c3a706c9079e09f8253122d07960ee8013088a079425a839f101d079622281e703e2079467f41e7888a2d9c0f38b20896b12d422284d103ce2baa268cafd096b2eb4222c445178a111425a8c6f19e1111625a8cf103d2111467a44b5967a2ccc59f8445873e26420e2c1f70bea071218ecbb717990bee1b88e76831331745c3839f18b104c61d483b480a300f44938917027e0bfc028831d114a027c85982190fc209a413289231cc209f432981c9123e0bec29c81310dba0acc2224131813e086413281cf00264302028c03d124e245c09f82ff00a209d4410809f043209a4329813080a324ac0c4803d124e3a2c377872d00a219f42474445888a0c5418e8a0e888b246418b893085eb06347878f9084a7086417a817d0fc104c629d821901460bec12981310372007c0e88680883f2c941df40e39142038c4574065938205fc5d989cd206d01060208027096a13441ba806482ff101421383b5075a27042028417083e10740bf8445201217a48b984a924620efa0bfc17f2071187e6368141180114560a08b788623101428a4205885a125416c41a1840a1f5a0b8c55f0aba31da0a6c03d116d00fe08f861f029a0c443b281a1007e05c2073c0e7078912fe1fb84be95e7159475149938052008c0188af292bf264c1398882897f12fc060856520411fce400890f16ca0e7c57d472387f610ba35dc11f0fe60e8449444bd8b921c8a233c07508ce257a0dbc4bd0e261c3435d8749036e14cc6a34bdb87620efa5e9c3e908f611d421790350ce206f42ad43e9880a0fa43138621206a19625e7c2a90972158c1f7902b248517e62fc803d1f5112b60c78c2a87ab12b41ea4b9185a2004a1f2ce8707c9112e262844a827718a409d448b8a76122a1eac4a107a90d763038471064e0d722c3c00d0b0d2dbe2cc858696c304ac860410b8216007a443d0b1110d2d5e0f182368f1b48c429d86730c5e16543c64243844e090c2d0498785ae261c16e4b2b8e2a0b4a0bcc1791a652c2620e80a492073ddc1da48219042260418a8902948f027c5234ac9813e1d62372cf130dc91e1603a8784943319a43378a688b1b131c2c649cb874e42621e6c3cd190527061d383b4879b0f345c8496f83f2004a2e0c5c108d2117449f45c1961229aa06cc0d701b10f562e083d492771424217491582c605ca489c40921a524462b68be6921f37d45bc83711c010f9e1f38b6f1b810f9e1f38dbb07d6369a1f3cdd707ce36922fec5e90b450a0603a8ac9178609346af41238bfa0a0409140958436098432a8c3103720252486d0e9059d11461418d1a84c70fe4217407f80fe098a224c44908a226d2293c6fd161e32dc2938cc0920f1c5416e490596ae0a7c5a148ef8e2a084a038c1ab010e01c23f5c7eb232e23ba3f5c0dd230908ee32a86510c960014004823a8fc31fac67146938ac6421a0f9c061031e19b427981f3185516360fd87e08957131480540e78ac6030c34987371a8e039c2c6865d095523b6100801291bf16fc4e648a39b2a000c5e74861886a4102421c1fd002520ae101871490430c7418b88ee902719cc86547cb809e49522cfc9bd1382272c4e288610f9622ea26dc4c50bd2101426d859e8fab31ac00b882a8f470ca429d87a30d4e2f5c238846f0c42189c84e8de704b613240b2c659095228640b247a383c60ca428689cd09c51cfe39f8d7318ad155e0fc825c876346bc2c041e38652078c1d885570f3714ec33885010a0e237a2ebcbeb2031155e19483b109c748cc21743b18bd20ec419484e30aae11c45b0455797d624ea286c64b1041138e1d883be83c70ca40f183df898e09720f1c1e3065248d41d8851283c740fc73d83b11cde00241ef90c703c50f7e1d882f30bae0ca40b186210c4e14ec32c880d244e00320f1c32907be19c4410832903c6204c1d887f1222d0f7e19481e310260ec428687ed09b20f7c67944db8c4e188440a84e2823304640ed8c48876300f41db87a3065240fc2e2898306521e8c2a0879b08e240fc2ab84c70a22136c1d8909d04b1155e339853b0aae2f4c60447a38652) (ReplayFast.packedGroup 6 0x11c21a83d9002e11cc20c862718d500665518aaf07222a9c001847f08fa0ed453b843720120ea42544003803200ac001802d955e0e6c555402b80062a8a00cc003154600645498003155e00c418383f707222a9c23f89c1154a0a14556824d1552490c354870f179e0dc43808a95151a12b45f58ecd152d00660018aaf00322a540158aa9005a0e44553402d880210d483b80cc805700cc0018aaf060e0fac1e181b7054a00aa00cc00300322aa4001802b060e0fac1e1870d0e921c4437c8003155e12e430c8d4705362a7454d822f01962ab439780f5151900660018401003203340168aa6819b000c550840108fe11f421a886106862a6417b8a9b05be2942016c00307222aba015d1471541006606690b8800700b41cf801900060c1c0168acf049e2b441e187130d9a00ac82081d5157900ae00c8acf060e00b412783b5074e0ea41d5800307422b4c01584390a8a0e04086846b02ad04361d08ad3090211f412d846d021a2a044a6852d011e29fc01e8892821b2b3456883c30e1e1c040d284812052108c08681751696131c56a828715862a3c10182d8821b12b455c81a50902013c0c187e5021a2b5401b8287151d096e23e8a7b0c3214cc56589ef04a209a2127c02d049e0e84569424f80322b3c001824d88fe11f421a83f914ed00ae1838ab7005a000c00c8acf00562b441d08ad3049a10d4430825706a500ae1d08ad3005611fc1e18bcf036e2acc1529147159500661cc802c80070f8c183802d091e0d5c1da84bb00062b441f780191565055e2428bd2803300b41da800308fa0f5c4e083a92566109c904903517a610840ab81090a760064043909d0ee20b145358245104a006a00cc15b1596093c29d902907ae11fc23e8abd00322a144ff838104b600e4562401988fe11f4338846f1ec60a541598a50800711fc23e83d7086a0d0c43083ab08e611d40018e8f157a0064528815905be2b2a25dc39f005912b62418481229d0d5e1ab84ad0059123e1ab802d091e12b61cf8ad2891f00b430a83e3076a11cc24783a9086e10bc122839f1585123e01683d787320e7c5674357874200b656b802d15b60e4c4e08adc805b0f5c571802d06e22a4440d8ac6805b00b418383930d522b7456f835708570e74570435788fe11f41ab43d7805a0c1c23f847d06de0a141c986a907e22b7456f8ae106af10d4532435388fe11f44fc4349882e0d92142c36f050a39c41ab4307860e2b9218cc4830902010c1b88358860f2ac41cf8ad885e7208c86289c685670b7c001426580ea3072115ccb5073e32fa0fac46b0f0d07ce5f591d2835f441466a411785e6168a051c94f14260c1c516408380c20d4a032c16f0db901860518061013e01940099019010600f429d87a50a9a3ddc73081c9022e06bc53c8a5904ea07ca0d7c09f0026406408b821d03923cd401e81af088e08ac30281f504ca19c43fe858684cb31048ab87da83eb327c21741af9d02439c13a8936822f23844669157114d028e04f806500264064079808308f61b0408b8275014630e40bfc8e12502251208bc03d128e29f48b88a7881471b04847808380ca267c04f80132032020c47b88b3031e00f44d0866d08be3c54247408391ee0c544ba406180ca028c0308083062625d2041c99f1166063c01e89a10cda020c7908f2880c300f4032808300c208d453c406180c2065c0c788e080c3028c01e806501063a2c376874300c2045c46c406180ca018452c803d010608d2030c03d00ca020c74586ef0e5a1bac36280a300c213cc7ae81f5035e28a208bc4f30aa9028e01e806513e2258c460866d095a1bbc3968f5d13dd020e03a89f104ea258a032c03d0a760194051808300ea234c4f881d3039e274408b89e1039201d4460919d22c227cc2ec84b2822f020c2b581168107020c01e817f21a609940e984ab1725099601e82490d5608420bfc17f1fea020c0bf8a3d007a296c46c85530dd61d4c36d866d0afa099452e8fc11c261732132c09f007a296c46c85530dd61b6c0bf8a3d0202460c4f08265007a296c12481d31a6a12cc297426593c2296c2a58547001a14bc69a417f807a27845df8a1d062612ea041c09f02fe073c1598265172210ac05c808282ff434c0348059007a0d2418c81c70d0205fc51e87c111b105fe5f58d2b0d9605fc665434993e223044e8818f1e82154a18cc2ff013e0c4c18c80c712410ace5f5906d1b25028e032853b0145045e03a8ba88147028c08b82b30e2a0ade4218902856722a401e8b7f175243b403a89451032205c4708a791a6e0cd433686eb09e210bc21386db234e290c080917d056614dc1a4879e8567040403a8249039234d415982b7097214a47f385650b6a1dba08bc903013e40640518843025607e40cc809f0306066404f87c52152111c54f90e713dd031e0cc80c6814748e408b82ff01460f5c2b5c56b06260c6c516456b93ea0c5c4e143d78332027c7479019019e16a208bc1170632246a08bc17306262482063cb61018d019604f853b11a601940cc902316c201a40fc818324263052032c8d3085e019442181f9168e2fac04f8117139a16e4137d1d90eb1019646981d1039e074c217809f0a7601943f285070eb2129c87490c104ba09bc1978f3504320bf42a690a51cfa2d2c213426f807a2d646054065885e01944778117202e))) (q (q (ReplayFast.packedGroup 6 0x1344c1806b009e282416b406b8be619c40b08841077d01360278161009a0ca40f18e2107623e4a026c161009e01ac026807f241218da026c203041207f429d8671099601fc02684e880ff0ba47c3406b809e058429d806b00fe2f6c027806b02b642547ec816a80ff1e6c28385010bbe056c5f4406b89c6013c29d815b00d603ac027806b03fe056c84a8155064e099c946824280d7056c76a8327009e01ac7b68e43093641bc16b82cf03022822035d165009f0784027904300d602640aa815b212a03a464682d305ba327c33881ef057a01fa074c04f0132056c84a806b0026078482181610a7603a41f180ed05a60b7464f85cb0ce208bc38184cf21962d045858b2f14762bb2074c04f0132056c84a806b03c2058407490cb102617d2074c0e9009e026417f801303c2410c0b0812312c627bc4348f1d0dce1b8412687bb00b62302091c04f002602640ad81e1088a058426740e983c20584074409980d60b740b0853b18121d6c1df406b809e0784821816100d608f431b9233235e1434223904301321964300860720de388c074c9c510f60d2c4e1409990260fcc479406b809e056c353404f83c2013c07c809900ea07e41938c8d176a075a027c1f9009e02640f083270ce208b403a81bf0382001c24c822705ba1b0a027c09900ea078402781bf0382001c24c806b08de096a035c1e1009e06fc0fc83270382001c24c822702c242542b08230809f07940098e1f024601ac02782b1013201d40fc81e1212a18bc38582c700fe054c07441e580d6013c04c81f905fe05842238075046e2f841dd81531eed048e646809881d3026403a81f9064e0bfc30a813d12f625c478e86e70dc209940918af307ea2f82035c09903ca01ac1308c8c80d7013c0f2806b057e195a035c1e103f20c9c04c804f03ca0a1c03a815302c2185409e81bd0cb2323425882810e160b1c301822707ea01ac70f80e8850f0b0c40f8659191a005c4e44123914630b46498d1f09820fd455f8e5f0d6e048c33f4265864e25c417f827d0ec23a14242897882a70ffc15c8c2e809f013c329809903f20bfc0f09095088e05642378153104e079403a8be104ca01d41ff8c8d0a3e1fba027c09903f2013c312828580ea1f1a03fc65100fe09aa027c1e103f20c9c04c8075051e18bc32c844702b211bc0a9828509ca013c0ed428585fe07945f083ff04cb06fc0e080070932096e1c581d68133078404c816103f20bfc876824f90da09cc4b3422f8eb6204204cc1f9064e0bfc0f08161045e093c1ff81c1093206fc00382270e560ffc07c82371cc21ea411a8ba71e1627ac02d8098849f07e419387610ed605840f081f905fe0c9c13e8761090a093c0c983350dce1b84295824c849f21b4432886b0dc63c72126c32713ba0bfc13e87611d0a12144f6422f83f20bfc0f089c51e3a1bbc3968f5d138907e68d7898304d248cc0f08161122a432c1d88b9f085d078619481e3076205ae0b083be8123113c04841618332474c0b5816102b614ec2388013016e031a0b0c19903c214ec71481610c3a40620f0c329064e0ed47308bb5072d05ae0b58e3b218214ec30e416b88e206648e9801300d2019c3c5919d206a06f20abc5070bba1cea0a5cdc119760a7c6b640f580ea055c0c280df01ea21b4780845b1dd205ac39386a32376052a07ac0f5233a1d5407a81a5007a055c49781b780ea06dc4b341a5807a46743aa8264821b01d401e88c5233a09d43aa88ac81eb01d407a810d034a230c22d81e12376439a0f0c075007a075613a88c4834b01d407a810d034a21b401e81b784ea27ea0d2c0751e020404431803d04ea275a07ac07502ae03d47808101125e26f207ac07510da275403a803d13f6037c1f1813d233a03cc4e280f513fa2dc4124818910860ccc19581e10c0e2bc20abc0751186116c03a8839007a231433587af0e621bc48e188ba821b22b44b3922312b503d633291aa819729ac444893f13c6198c3d6816d0d6503161688a70808f131440a84ae805727a4439805d1191006620e836480070ed40d28019000603141d483e8803306941da80cb08da11bc01580470032000c23e8393073e2b7455a83a7086a2b6c93d8a5906de17f457140cb808e000c23f847d14ca0d3472e402b8056031600c804707260e7c56e402b80560692016c2ef06d100ae00183b508161a2c1d383a925520314023801908fa0e7c56d8adf158200b43878701063212b45488abb002607e42ab802b047a0d344f740c5800638b408680c5076a000c954848108fa0e9c8148a62818b000c7169071021a11fc24080cb1f9e03d40628a608197000c0ab80ca834b011c00c839f0855055e2048002821b000c204810d0006011c838856f1c5a28940028007006a055c2df81a50b4e181c3388c9f16a20ea41c441a58006131457183751521055e2b78ff705de1c84594410d808e0e7c00c40f5890611fc23e8a728197100c2b780cb1c5a0f742e483b507521d7c2f28faa818b0e9c81440478032011c0628ad6819b13142af87f9101a1442062c3b500320f5c00183a9080a402425486211625011e56983a115ad00b62b380c5079100ae001847f08fa299490484370951006600180191526244c54e4019954600b400c84050005006600c8aab155e0e6c5514019954600641f68aa9000615b45578391154e) (ReplayFast.packedGroup 6 0x14ec2a786150e4a145c2f140638bc6124c28b858f1ca6228a021c0250b8a1414284807504663524021924f1a51010e6a286c90e7100c601280d3004f0ed40b58f76804b17140cd81dd0a9e24ec2038405061e009c018804318662c14163802503661ad436880e71711010e2e28031076624ec2028079024a00c449d83f9080a01e46f880c3068a07741f180270a12066c2e28407005e0c3c0d9806b0d621c340e086b90d0e06742ae855f088e27046f180430cf201dc16286590b5600bc01e8a2317f2018c7cc8113203e439c44c407983ba24ec1f183f9080a009c018854f0a12066c2e28407005e0c3c0d9806b0d621c340e086b50da21ae434a807917e2039e055827a80d71ae434a86b10e1a00bc6a580791a8500c601381dd0b8a24ec2038031058e0f8c37e819b00d62704607839f12822b9a035c93b080e2e34018c93b080a01ac092819b12760f8c1fc8405004e077427585c5006201d437e806b13822dec1cf8b0080d7009c0ee84eb0336171449d83e307f2101401880750d221ae434a86b10e1a0ed4019807900d60e9c3278391073e3012035c0330d221ac438686b90d2a01e437e806b06e237fc1cf8bfa80d700cc34886b10e1a1ae434a807916ee0e7c57c403180660c3c01886b10d721adc38686950df60d3c1da806b074e183403c8d4d06e22ce203cc2a90ac60f1c8418e6508624172035c033069e01ac1548079072238746ad835101cd01e659b8d5506e2039a035cd6507223562018c691157e1c2a013c5c512761014187840707c6066c013806b1932328c0188391193900c664c89c1076a0cc464d83a3069e1bd464a867b03fe2e0a013c5c512761014187840707c6066c28484eb03ca27041da83a300f200c46118b030086009c0fc403189d61424282819b0b8a24ec0f28079076a0e8c4e08405061e0fe41f18031035e07bc66b8b15008607e61b8834f0dea19ec89e835883df07bc0fc41af806206bc1a786f50cf60d6c9278cc083f344f43e441ef8062270418787110df20d3c58c839f173a0dc45744079876a0e8c4e08075080a0c3c1fc840707c6077401e8b111842333466a8cd31992008c0618043173602ac3a680790e261c3c0f787010822134c1af40799736158c1a28cd3240a0f14218904104ae323c43387770a3201e41aa86ac83df008c01e868900c63d34876889883cb171423b40e78ac6030c07341c1960a2d8c0e08b6a838f00bc0e341e184ae3234439845d10d906fe01e853b20821e440df41cd838e073405583a11ab5073655f86b70e6e0aa45e08c0d0c2e1d1424980750bc5071e55f86b90d2a1ac438682a92106490c22a8e648383030c2b1913d078906fe44a90af1092117c234889a835710841d78718833708044814179922e29141998b2c8277142409d416b8a12141492792090d4d058e20386a682c3095c0a4c4ff098a0e5c2a1855f102a3b3a09dc61f0b45048e2f486ab251a0de426d40ed8c260c5450d406580ca1674869408583562ffc05b80b90efe1052032c56f00ca181c091406580ca04ec0768671010904ee2b78123a0fe291a074c0e90cb103b6188863481d3189c1cb40858ade169416b806506220e5c04283a72261034e6328c6907422e22032c0d30c5a18a41cb8065233a0aec353406581a615bc173862d03561d8414986bf002e20bc03283a70399034e074859d0ade0a447fc801705ca39f4173862d01a606ac3f040e98ade0a440048ff9064a071c00b83270c5a133471686290c4606ac62d85d501d20e52069c2210c5a00fc076819b01a503b61d5839681d30e2c6f3849902c90196314862310221e0c519404f858613940ed80110529013629d8772807f0194027804d02c214ec757803f01d203b411b83bd02f21e0c41440ed809a019409d803e81d3432c09d8236807f0134032804f02c200fc8658237173e13143c7403f809a01947578013007e013c0b0824b0e6900fe032804f141a0132001c003007d01fe001873280cb019403f823480cb01fc091804d01da1664074919d02c20514027857d07ca1bbc347814920ae058c0bb85ab202a29a4543889911ce019417a4149809a03b42cc816b233a08f454f842d029205de31486230cb105ae03f8123009a03b42cc8161028a013c1f286ef0e5a3d745d789fb09e2278a03fc04f024605844f28075009a03b42cc88910cd22c6c074919d0afa054c8768f5d05fe0c04394887d0ea617443ba886f13be23144eb8fcd025a3b4406d807f02bd054e03a8b5a8247013407685990b2a1674074919d02c20514027853b0b0220c427584ff05fe1e742d5812300ea416c5af412382c201340768599233a1604074883105fe013c0918ba70f52295c60f8bae824746742c085c5233a19cc026858109fe14ec02380ed0b322a7c16b84bd085903b68ce804d01da19cc7ec8bed0b0103b621780ed01d20134091862302c5048e026919d095103b60768913009903b6027804d20ae46740b090010a763e1c109820b09ba112c94240e9a33a0134310862708e22dcc2c0816a8133084c1078af1142901ae03585c3193101ae019802f1865013e0f181610ba605aa026c16b009a013c111806b08e210ba035c1610a76013c84a86371daa01ac1df407f82ee4514135404d82c20efc027804d1fa607fc481404d809a013c29d854300d706f40758580809b)) (q (ReplayFast.packedGroup 6 0x4947248e7b21b9045e09284dd00a6076c1608e49022e39ec0a48b970c7a388c83e839d0295045e26e805303b60b04724813b022e0baa09dc4dd00a6076c1608e49030204ec08bc1170a86135209dc4c701f21cfc8ed825104d23c1c8e2411789ba069c2258116824b04ec0d684dd00a6076c1608e49030205d400981250292008460d829d168607ac0098b4301762f2c055885701c220da0a4c0f3007e17f2092c4dd027606b402981db0582392409282ea827706b426e805303b60b0472483e302920bac09d894a829306040a0c4c5027b3b64262813c8277049426e8e6d1cf6014c0ed82c1021e392409d822908121efc48281eb0dfa0dc42038f2f17aa0e742ac413d890e164c02682688277004420487be824b137473d805303b60b0472480f3007e049400885fd0f7d049673d825d20fa1a9a08dc49f0932030a04ace1b0129044e0c8866709221ca438b8fd10d3616c4798837321b503fe33886ae81fb19a43318a8a81ef17cc00082dc81d749ac93640e7904a030a012c449004a26ba069ccaf136a118c4cf40cd969a0b72061c5110002142a056c7971049024673983970c0a4102023c01312be0242010c02118a900a62558001107d0086626839f17090046008803d11a6302c009825f036e008403a8029203205ca014c03d00ea463a010c011007a06dc010804700ea09d4014806108462594056817309a22562056c0110147234c605825f0113004c80c402984ea004401e81b7008e234c605825f002601d480c848902e50086008803d036e011c014802100ea06640b991570349011e008803d00ea07544564029802200f40db88d3039201d4014804722d643f2023c07521c900a603a896913ae1b3c50040218022004c8e94011a33a14ec86580211026022401492630022011c06684dd0c0e4962008c021102602b404480a300520084409803f00ea0ed47bb8e6114de38d492a8ee320822ed40fa80050022156c17280f710f60b5417540a3811200a401088130a76467448181d924c6011c00983b50146030c30286af164e1962061ce6120822f5a056c62f0c0a0ed41cb83a71285028e010803f233a204c7ca89030112123432c86052196202c0148ed9098e01d40b983b514ce250c1d389330612466a044c02110263bdc86540298042204c865853b233a313c2b04021805202243c284670846029400990cb233a0ed44a18a490c220084122801a811301d4127866f032e124439886f1011201d44b688ad1f3e01d443d40898cde065c24887290d36432c01486750a76467403a80c304e6116404484670146218c40884a30e3e2192051d0ad107102268ce8015219500a60148075011225b405680a3115902b603a84ce8147456443d4029805201d40b980a310e645c412740a380ea09cc5e4402980ea119c2678089109a1ee43da896b12da22b45c0824f027a43b48ad8f57015a0c5c07e80ff0051022623380a301a6030a014c0290112403a069c4f500ea09cc41c901310f5030e03a88a4814709cc62140338aca00cc5ca40818c42189c32c4079830a45e203bc0010b02285c3c6406b88761f52031c17710ea2bc2021c001041d00c62c6826104ad009e07981990f89009622e89a88043140c27e853b104a108c3c88956803319442de836a801f19643c88c6a8007028c48c4001804a0a1400080030002009c01080250b8a066c28484ff03ba14ec0a483970a86157c12b804716a200640b883e30f2a00f401f8173001e168428a83710dfa02045d2400f87360e7c0358ba08007150c09d40018002009414240018b8a0084000800307360e745d2400380421714000802519ca0e7c5d04001800200841cd802500420004001839f1825000e01281dd004200041c8853b01d614241cf80030b061bf2001c19b004a00840018bfd06e21fca001c0250a0a13fc603855f001d000601080250336141428484ff03ba00040218c7b1c32000c70883eb0dfa243c2af8397001f24241b283a7001e00c2021c00100420e740138b8e80070ff4217400183ba008434886b70e6e1ae434a80250b8a066c0e186fd0002000c1c78043071e071c0318d8d1b1e0d245a440638c6611a43ef400381b61a4435b87370d721a5435886d300660d045bc8e1917ca364425f8633093a1f7c14182a1018206c40c2865d0202000a000c509000210ba021cb7b1382383a018c41d0de5000606d8021004a141427f81dd07c6103437e80d71ca615e429e803100020aa415187610522376c6e2855f057500c60108025033614242168417121e0e3c01e853b004a03ac0cd85091f5621fc44a805d0abe2d445ba4001804207741f186fd004a036c20686910d721a5429d80eb0336000401884170796292c48740318a1210b2010c0250f8e01e4018819b1326010c01285c50a0a13fc0ee853b0a9e150c1cb855f004203ac18780c310020e8403b8b9b17f2046c1fa82a9039a185c35b89770e6e018a061c5c500420c3c01280430062066c0ee854f199e234408d86b50da209ea010c02500f2066c0ee854f0292030c5f988d10042344a061c4ff0a12150c29d855f008e145c03c80310336264c02185c503ba153c1d08b9b0bc618540b84079808600c401285c50336141427f853b1a9237d45b48bf70a860e5c05581410abe01dc01f80eb02c205ca03bc03d03c23b3c2b881be80d7) (ReplayFast.packedGroup 6 0x9da023c01105ae2efc00683b680773b5c2e74031801a2c6c03a8031062a0c5c0b9803f017500c600690ed02a5009e03a90f11189003600e800d00ea00fc522400d803a00448ce824903a63c7c29d802f004e07fc0fb871522ca1ecc0064027803a00448ce824903a614ec0138157002246743aa8f1f049207240e9801d004e3b8c029803d06f201d4217842d007600fc0fa8ed5006100ee03a803f233a1074018c5e1054e416431e84e1037a0e6c0a54027805e00448ce824903a6074400d8369074e2f5a00cc6711e5e00642598d14803b00bc0138031233a007412481c9013e011c01e8075203205cc01d9161137e2812023d19d00221d5412481c9004e0bb2018c027233a092401e807500622fac42188bf115e17e46e1403180ea232404f8075203205cc8b888c2804f009c03a80311185009e0138011233a09240e98f1f0a76011c05684f70e2902b602391d3008e009c008919d0492074403a8199015a108c7f88178815b0664013804700ea108c48580a50035018e0568f8f1049011e8ce82491086004402c8027003a04040e4875500ea011c031866d190d018e03180750846063c5f589f7020a43ea031c05922e9011e02c803d22b627ea013c09f004e00bc030809f203201d4054817301be03d4010401d805e01d48ce80110eaa00f44eb80bd13b219b445e8f1f0492074c04f853b00c6030401f801d0ce226f402380dd23860c542cc86af0dde275461b89d281834674008875500ea26f403a919d00221d544ed803d13ae19b445e818f1f3a1bbc396910313a9018e03a8011007a275c45e919d03fe07dc38a84f7137a15f42f385db15e2018c01382f1096617dc0f689db0aa2186a05ed19d00221d5403a88bd031e02f48f386ef0e5a3d744ea40bd802246743aa807522c601d401f89db062e26f205dc07512b9021672285251075014e26280c2808f17540798020807727ec8b88a02805f00bc03a82b71cc500ce7db916d05e500be0098beb056e411c02c8047006200cc7ae87290d36203c4de81a51e460bfc01782b70076004c0238031006601647ae87290d36203c4de81a51e460bfc2df8beb208e019c03489170606237c67b8135184e164408780848067004c5f5904700b219bc019403191763d7439886f100620ab44644047856e2714461803d13f619b40098beb208e016483c8173007e04ac4ff83171e8603ec5ff403b856e2fac02c803d0076271446189e313fa27ec27786651b863a7c01f9079003900ee01e801317d60adc8238059100e10b402381911e9e124407d87290e0a02ec05e8053007609da05ec42d0bde2e6205dc03d0bde2f62029c05909de342c86d837b06a216ac89d876c808f00f446288c7117e011c0cb84ef225222f2023c10d174d00ee02c80339e9e3d5c07d80dd17fe04ac0b94031807e455c0b9402f825602dc05e80c6804702a41df4003808e05d40178023006600ec08b8161006239240c081c900a6034406780bb03c6094c6288002817709dc01084eb1156199462888cd1c9e282a029c053008e495401781610279011e0e78107021e008c019803b022e05840188e4909d61fb441980611456233443c8975144e067c13b403b80a6137400091bd03b500ce0118117005e058401880531c9206040ba84dd034e00cc01e80010cea140c03981db0a86043c783882518ea086c3c8860918a2011c07582988067008c018818102ea03ec01d88cd1456287405d806100660bd443c40bb839e00c4011803b143a233472484ed00c221e495787bc8077008c01d810f084d00ee08b8e4902c200846de805301a2483a019c84f11da02ea011c1490046014c26e91e903b5008e724805302c200bc08b814909ba076c08382c102ea060447680bb07c608a401080310b9600cc01d884f004500ee01d868480671374029814903b60b047248161005e069c0ba818111da043c018817b098e143c7f885431e0e313c128815d03ce2cb43e140239662346c64a8d3700461272017c033005e000407c402f91da137402980330002076c16082b1002200f40b080311c922cc40108d1b0182325401780291a6e03ac4658fb8806723b426e91231c920584029858d005204440ed80110a261fc408781070582172c4198c951a6e486469480331a35044608891e909ba23b40889123006239240e484eb04ee05ac03a8d35243214c4510416b9176271c71e89bc8223077426e80290b1a39240b08021006205d42e5811103e62c6a088c053192a34dc017921f036a1ac435b86d30e6e1a4c697841b01a2044415882c108a1058626e8053029239240ed810f0d4e101c213414982ea060410080bb028300041df413d840207ec12b803b132d00c609e82c10062080426e81750302033c14885770936000405d850b21c2209209ec4dd005200c410081fb03ba392426e87bf00ea02ac09e8cc105d6388c89191470c7a39e40a583f10a4d04f6724803103f608043df80ab024a01d40ee84dd027a448c31e84c305f636d209ece49006207ec10081250f7e02ac0ee84dd09820a7c09d91231ad504ee03a82fb129502ae0928bdf01562f2c14f8b96824b2414587411789ba00a2018c4dd00a6076c1608e490302049409d80f9022e1cfc8ed825104d23c1c0184117830204ec263813d022d04ee724812509ba045c02981db058206040a082ea824b)))) (q (q (ReplayFast.packedGroup 6 0x150c7ca83cb021e1084097876909ce1c8204fc645011e11743e7897b011a21640c9809f01474324016409f88ba198c02ec8590846265445a89a700ba464a047c08d0076009442f89b5032a19bc24887310de23a1c8768011216a225c4c0408d814600ea03cc2ff24f100ee3d38035888e00ec0468465105a267c05288b5013e21640478035136209e479586ef0d1e22dc0574035916a181403c8047192e00b4192897b0cd2262c06e803480f318140238c9712f60cac03c8fce814b0c544bd4079916a0f2c4d38103005a029438d869f00f1027e45a8185007a26c404f801112ce488479580930a621bbc35280a7023a422c0a340a7807a26c40088f2b0dd61c5c45a8e4d07820f2c4d38103082619143a3409f808e027a052c3c10796353c4d3409f805a00f44d8866d116a06144ca84ef076a398410a82191316487408f833911ba416a046c8fd0077111c22f88fb08ae1814450819116de00b4333803b11fe459c39487050ea623d43ee808d022643441cd88f911e20ddc1e5920680772dbc01687a11ce6325c29f857d02ee16ac01d910e811b23fc01687dd0ff501de18a831302e500c607b85f3006201dc40e80be806303dc018853b24ae02344898123028502362f9807786160efa027c64b009d01060f4804080c714ec3f040558cda03f2023c59901fd00e61fd80388087126c1ea403983022442016c02d136500d608f8928805b00d401c8901008600b4023896b064a015444e90b3089a4a7476e4055805a011c4b5801321823f22023c0391202117c0218a41136e00e4480818b008e1cc478240478de23f92016c98f0072240408f804314820c1422f802d0c8d010e01c8901007a2174337804700aa010c337803d10ba00e44808607064a325c13b846b062a26b40908bee80ab00e448089a308b6010c0c58f030e4e1a8c13b8ea7131e150c11c4047931e0c142bf4043807224044b58043007a21744b580391202117c04680110316011c7b380b0808f00e4480816d1a7d010e18f8276807300fc01ac9bb239a027c4dd402d917246fc480402b8fce1b94004c009007223ac12e401d96da0b22004c02d0012007400580b50055007601c8009005a00d4021800f85ba002e2f9806e801300b4015801d007200d412e800f168e002c7bb804700120b4440e87150771011e0168039006a261c01c801d168e03cc77780470c562dba004c00b1eee00e400e802b006a002428987f10b7e2c7c48683b8801700e400e800f005a2d1c12b825d0056002c15f919d02ee015427c84ca80ab07640e7821d16a60b72023c0f3228e39541fe80ff0dfd00b601c801d04ba451c353402b80560b5c023402b808e17cc00e803904ae00b401a8039041e007410c825f00aa03cc15a825d23b200ac1974055806a00b401c83d11fb2003a023c02d007200d410980550bae011a02ac02d006a00e40a08212805b0b4c02a801d0072095c01a8009000a01dc71a81a300c6213c10c8f77051a3aec01680ab10b6214c428907504fe15446b7402d803a00e412e8005081200b42ec836909be05dc186407780aa007401c8257006a0024002807724aa068c031884f04320a34052840909a9029618781250156214c428827f194e04ec6b5407780aa00d400d885500c700d4811804680ab00e400e825d05fe095c01a800505a631242a1925503b616047e38bbd04320b82023c16301e5003e01a80472046003a023c0470016001c0028b8b003a00e4004805505a2097412b907d0646053c1cb81cf177e08741c68e670851015601c8035039e082a023c0352046002c00380051716020c01f801d0072215444f884f0b12011c12e825720fa0e5c7fe803512261f5c29140478016001c0028b8b010600fc44f884f0b12215401a804700aa0c34014801a80ab00d48fe40478016001c0028b8b0106007400482cd06ce02940538219021e39a40a8905f20de15e41f3400f803a00e412e800f006a002c003800517160b4c42a8083007e227c427858900c6029420b815b029e05540238f7700aa0c341f34063803610f48fe404785a638d4023400f803a00e412e800702b60e5c5a28155029e056c007806304be05840c14063803a00e412b400f803a00e401a800b000e084c12b82d704c20e5c12f81d3030608ec2f88167001d011e42a87cb003500ae10e891c803b004400e8027800200c200ec035002200e41098987006a00e4008820f003a03bc20384231e5e009c03b8030804f01d419980ac803b46740088039006a002406d8063001a244c079803f008e261c00e8fd9004d00768ce80110be20314168820f039201d40c780bb003a276c080811500561a6414b86d924921fa205dc01105a201d42cf401d8cc6172c03a801d062e1fa408089ce808f00440008027163602ec02389e480c7003401a80390022084c0088001233a002c003842f00c608c2075cbeb000201ca063c5010895030e8d78f3681831e646d64047803a161490580c1003a161432e80c300ea21b40c6805d149e395c4ea89f70b92043c008804721b1030601e801d00ea030488e89fa818300742779012803b030c30a80c1003a2242061d0490c2a004403a8f9f0dd61a6c00e886d18523c5c4fb91a713a9030603a803d10e218544fe8661236e16da05ec075117e49a44f3807513c627a43e98c88815b245c601409f862e) (q (ReplayFast.packedGroup 6 0x2d72006c005007e007c01989070ce21f64192803101e600f40338c3b1452029452689450cda1aea002c03b001a00140218041005e0154033c03f253e00c423a8b1d186901560208060805f00bc020c041080e00343e3404180820084021800d000a00f401f8d351a520904298839b0cda2714461914302e50106002803b003e241c02386710086108c1da80a1008242543a7840d03320f82020c03b003e241c59585bf000a011c00684710082075c1be8de70379010e006823480770034002803b0b32010c1a580608087001401d803f0b3203cc01880410066062403285db0c5a0cac0bb83951bce43545d1404180ee304201dc03b001a4024698403b876a0b5c16e854d0ea900ce07980210063023c0bf402f805e001600680051a6a00f40028fb7008634a2002c031000a00cc00681d7003e02241da83a70022077a002c03d00763edc03a80330b96007c0548b3f178e35240498055034201046b181f71c8600141ba8a0d0d2d015600f90e9047a2f74050832c807701d411a4033807a00ec0198075003e241c2be82d705ba00f403380690636015419b86e90e821fdc4728a31188a2a1a034c0750fa1019e03480671f8501a603a803d151228d418980e50a6e1d52033c075129245b446a403b807a00ec033800d096e1ec403487d113f901a632f83170c85019e01e803b0a5a00343d8404f8a9a3cda022c4230ded010e1cd8e808083358c59f8cf50082352201cc199203205f40af402f807e03ca00fc013003e00e4017882b015900be01780b7003e00e45f5879f04d100be017801f00262fac12b820312de0ed421685490086272c5eb4043881e0ed41d18013003e095c4b7820303ba013c0228bd50f2636ca00fc1a90072004c0338069016e02e40218071010e410429288e3003e3bfc4018109085a027421b807f005e004c05b803917d609ba04ec0b70352004c0348067003e02e477f81091006110c32480a68087010c0d4801300ce01a404e8b61026e32a204ec3b50e0e2ffc1da8013013a448a021c0b7017200fc009802f0fea06a401c806700d22fac10d801f019e200c02191d9081a1d6423583b512a20f4c3008f7312ad010e05c80b70352004c0348067005e086c00f8803019e00fc3fa803917d601848ec80490eb211d40218426814f00e405b8beb0ca2194c135884320d500e605a80ad007202c405385a30026019c03480b9035202ec20487aa817700bc05a80a7168d02d6058801304061a9a058c0a71d5a00e600980b7005e0ad4017801317d617ac82385d90bca029c0338069017200f418680b1026e2ffc01c9123016a004c05b80b9076a109c1c087b6816b0e5c81b865319f502c619d90411bce095c40a924c815b095c01740a7816e004c05685970b22029a056c42f0b3a165400980b7014f1d6401740918c0e0c94604400980123fb2027cbab19fa0e7c67c4027804e2bbc4e08bd6804f009c1cf8e2b13822d52013cd29009e009c008404f9a5217b45a780911892000c26e8001009e00f43538e2b0aba0ed405384370a42410423c883b02b20962053c6a7076a38ac41280e70236131c41d822b04ba05640f583da81231a9c6d58e2b14722704014919d076a36b41df83ab20322f4c20383f9004207d46d283b5233a270423c8431086e15145e78825196a144c33b842d03762012047c8cf01be03844924029811e00a42f4803d0eae144a014c5e90052135c252811b0942136c353408f877e00a426e8c4880bf017c0ff808f0a060b72047c4f900bf017c263825704c20f7c28386a7037a2c240fa842e80bf017c281804f007a0f7c0f1855d0d4e06f47318b0903ea10944af85c9083231443ae925480bf1a9c1ef85130c4a4674412404f989202c401884dd005231e429d80010aba029c047805f009e0c745db91de809f0b94027405f8002004463c8ed9098e00fc2ae8673007a32342cd82c3101610fc34e8c2f108a017c576408f816200c4000801118f23b6426384dd005200fc2ae8673007a1efc4228bc717760e6c5e183b5012200fc318808f1771024600881bd015a0e9c00988e8809f013c0de8090816331e40008ed9098e097412b84dd0052157401f83b5012206f4056904108d62f4a056ca6f0e0e172479740ab92ae0ed2053c4a1094e126c5a992a2814b29b401f89471456455c53c40a381e622ac010409f8002459204ec1d31eed023e1818607122d02262f5871480f3170474080ca804b0efc4d8802500f223fc337809f029901e601f8079131a14ec04789a101120272046c19902fa023204ec1990252004c860901902be03bc3bc408d813602745c5815e811326e42fd8663011e26840a6818f08da26c44d5812708662674050808880f3023c4d0808d005a0d744d88079080e2df400887891e4501e6096807901460044191927881473c8c4d8408d811a05344be83171f3e1bac37487530e8200945d8408f811e26c204fd14312f9023e0a6897d125e463447f808d807e26e203fc5b90af501763f580e2800b071400287fe807727ec01d805d08be05ca02ec03f08ba280a01dc9c721ce36e4873803f00ed009601d803f01a60234047845d0cc621640c9897b0f9e0094320805d01450096047845d0f9e0234331805d011e111c01d808d08ba00941df809f0f9e198c42c8193005a3a94373807f0b5616cc2d88985134e) (ReplayFast.packedGroup 6 0x3cdc197813f15ed003600c801f001216fc595802b001a00bc32a8007000a00f4410864d1e6e0cbc0128b0c801b00ac00680090caa192c003803115ea13242df8b168063001400486550c96005c2df8f37051d005e01780170057007c8118033003e006438a8007007a00ac01080311b5203046948dab0aa2014488f40338012003400281bb0ae62b22018c01f0012194432580190e2a12d4006800503761954003803105fe04fc860848a8063006400f8715001a00243288007003e43043a58d9d073e2f42015c009001a00140dc81bb0032007c328864b0e2a12d4003802b01e203243a5828b027e2f446ce839f1b2d006600680090caa1944325800709522bd2006c0090caa194400f800d013223ba006c0090caa194401780190952001c017801f001200642b4800d0cae20842be88a90b56407c016402f803e408a00cc4cb0012001c00280170a761f8c2dd4017801219540028f37000e04fc197801f007a241c00c8d26801b195432885db05ba3ac404c4009803e408c0048007003e00f4006813108f2270421b86590cee005c41285f10035005e004800d0262005c2238007000a3cdc017832f027e0622017c27121ce4a0a006c009000e0034004800708f500361fc800c802f3bbc004400d88f225fc79e8c1880130e5c00f90231816002400680170936125c00f90e9208200bc216842f079610347e7842103561f9c3658c25074e0db2017c02f000a094482082150012131c003801f0062194c308813f04921b2c1a390ed026500c6017800504a2410400484c7001a005c00f90c121d2001c22190b3027e1d8401882490d960d1c190824515ed00c600f82610f3e0b3c595402f800e2d1c0024017800e001401e81bb23b2097412b8507233a0cbc4c49040801b0024003800509922d1a004c009001a005c353401995ee009200bc00709421b7a006c009003e1a9c59581d90012128452340098012001451c801f2182001c257800d0ada04e4820884b04b100360048005147212bc00f90c1000e00341e7904104b20cbc17e8e5300561032006c009000e00145a380f3000a28e400f90c1000e003412c832f002e0bf2006c005147212bc00f90c1000e094400c813f0019006607980070c160be400bce5324fe0062006c0f3000e00340c44009800e00f40048397134a2d42004c397000a005c004821f04ae06e400f90c1011628e401783831f9e133406b810a805f129c0028009043e183c00f90c1011628dc12b91e1000e00f45a886770a3a12a400c8045081900668ff804900c100260028a39003e43048748007003209641978199203245cc0af809b011a002411040198a4a0e5a00bc499000a007c00380171d3a408c3f14017800e001400f8039002e0cbc1cb852504b1005e2538499000a087c031400d8f020062003c007001a17ac00b4019a1ce00c200bc007001a019400f82d705ba1d540e790e912c1003600b842d006600f400680190a76001c00287a3005e16744aa8655083a0ed467d837f1285006669880050f46006420280068067003400287a3000e14ec353844701021df4019802f1d01009601280ed23dd00be01e80f30146020c010827500b9005e00385970b22013400b4019846a00ca00bc0070bb200143d180070b3219c4006803d0cb2181c01980a3046a43b413a80ec801b001c00f91c1005e166400b800d084d005e8ce80c6801b007c8e08017005e0034108801908420ed400385990b2e19c43c18ce100d6059200cc057075a0d8c1b08018805f001c014800d003e001c1088213099210b401786cb00ae0eb47d880e8805f005c3918420802f007c874400d800e00343258005003e194425a856900a6084c2648ac8801b1764003c007231200fc00684fb0c6d0036002876511520f8c1da80070c2a00f4337801705fe18dc28691af088e3c143948753005e00d400681dd007624dc220804104ee1744277846121ee1fec2d685af0972163c3a486bd03963b445038a108083110401e8937000a24e42308095125900ee1da804f00090036002803d009e003201ac2ff0c6e11ac2118956805f0bfc31b8447000e001400f803d0e2a241c048800c802f43b4003400d81da423c49b4007807e001400f8007001a241c0488935233a007c38a80cd0ec618941cb400d97ae001e01780db001a001c023846b0ea1001e01780db001a00fc002801f2082379c01a87151656241c0668671012216fc91b893518d60e9c0038017250605a431282551cde0d1a01ac035070a08941c34035803e0e9c9418027804e006a017c00d005e058c010402f801a00fc002801f1656241c2df8671008e00bc0488935006a00ec10388108077011c33886530c06189401d8169081a0e5406880d501b100ee7898b22806b18dc60481891e260b143b1402f801a007c48380470e2a00fc002802f064a030a017c03d126a00bc4a98a5308a62a0c77086a10dc21c747998f47042a398453a400d807e001400f803d006603cc0188715120e19c43ec8325001a00ec0208035005e28c2020cb070be607c463f403b805e009201ac03f006203cc1e6800d00c2162c002801f0066241c33887d9064a0bfc38a803d0c2a0014114802f11ca254c52984650d7608fc08f863b0c7e1a84370870905c6085428c8e610a6a29d439e86c7042e01f403d83a4805f19b413a88fd006a))) (q (q (ReplayFast.packedGroup 5 0x31e40058f950bfe312477b8543043a171c001811880330a2471a85c70039005e29d8790801f003c00f4005801e001c0028023003220d44ca888911b624fc02d80170d1a1bb419a8315143d00660078023132a001444488db00b6001c50f803f14d6334418b816f0da9005e00380af127d003e0038235067e2864003803d1112064c19e86e90e821bac3a98a69001e00fc5358017088e287c18b8bb0802f29ac007833f1432001c01e888903260cf437586d714d2005c0d68001143e3f4c18b8585055e0aac06d827d2152006416781f705950066535802b14d1003e49f8019001e170200cc33f1432001c01e888903260cf43778a1f062a061a00bc03d000e003c00b8b4700f1005e0078007004a0cfc00380170fa229a200bc0170c92196c19f803d000e00640c9833d0dd61b6c014809702de394434181c91f7e1f4451f402b800e08d463e90c90b6628fa014c0170cb60cfc0038193067a1bbc3478001016601648b24019911221dc30a85850a36006482988871109009611a8a6a8047001c11a4021800a0efa00fc023000a222a006c03d00e600044208673083e0ed45eb8e631382001c00f894306fe003200fc029007a0004012820d00963e1c12e82ff0392210432d81dd003e01642168c3d17ae10bc1f1844704ae051411489c1010a125407d90dd0042439c19c8f430dd6235c0d88fb2805300040128257076a3f4c918801f072e10b41d390411f563852012c03d00023f4c00f803700da10b489982630d4d007e075806e8033223443b8889111e220c18b819708b2467a00bc0011ded003e0008236801b00f4861838b0d4e0b14404846d0666245c517400980020842003c0050012001c00780091892002400380110032007c0068016803f00240038019003e13ac0128273005a22c48098972804b223441e901310ed007e30a80250012001c0088029005645c4423920d003d00ae0148009000e004413983210c72483416d4029a4620022012c009000e00944444019801219d400c8ef6804b09cc4ca401f911246d444040198012150c412853b0a0613f43c88c4f0032108c055401988e61a9a00bc009000e266c139888e801b150c2c08ed90052017a004c855077e001e0008543000e160419f80bc800f19f4000806f143248c47e9853b0a8614e40048889147e1f3450f8a6b062e064c19c8219000e1bac133857514c500262a180010a7614e49188009241a09c48764009848e43b2003cf35043205f40c083670ecd0016004800d0bba002400684d90caa19440038005002e039c0dd81f303322d1a00bca55001b006400b8019005e002432a8007000a007c2df8b2b001a) (ReplayFast.packedGroup 2 0x34004800f0022150c000923117ae002c003400f801a0ed400781d680230cfc04f800d801a07f4481400f80020e9c2a78b35001d002e365801b09ba131c073400385ba008433a854300163bdc63c8c490bba140c5de8825002e0064001925f18d61c1c1da40038cea004477b8503177a150c41280170bba)) (q (ReplayFast.packedGroup 1 0x75a003cbd7000b0ed41d380050012001c7314009800a00240134005876a150407b8015076a03dc1d3800900020014102826c8013004c000c0111896) (ReplayFast.packedGroup 0 0x42001c00280010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23842 : (runProg 6 (evenMask 217) (s23842,get4 s23842 0) p23842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h70 h76 h87 h88 h90 h96 h98 h100 h102 h104 h108 h112 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s23842 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4500 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1006,Z5415,Z1006,Z1006⟩,⟨Z2169,(R (R Z7007 u70 70) u118 118),Z2169,Z2169⟩,⟨(R u127 Z3151 127),(R Z7792 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4839 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R Z5859 u112 112),Z1254,Z1254⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7171,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325⟩,⟨⟨(R u15 Z518 15),Z5071,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1501 32),(R Z6730 u70 70),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2682,(R Z7395 u118 118),Z2682,Z2682⟩,Z3644⟩,⟨⟨(R u79 Z751 79),(R Z5234 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,(R Z6884 u70 70),Z1912,Z1912⟩,⟨Z2976,(R Z7594 u98 98),Z2976,Z2976⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1063 87),(R (R Z5548 u90 90) u100 100),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2241,(R Z7043 u98 98),Z2241,Z2241⟩,Z3209⟩,⟨⟨(R u79 Z335 79),(R Z4904 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,(R Z6059 u70 70),Z1298,Z1298⟩,⟨(R u113 Z2531 113),(R Z7212 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3451⟩,⟨⟨(R u15 Z622 15),(R Z5108 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R Z6769 u98 98),Z1519,Z1519⟩,⟨(R u113 Z2743 113),(R Z7498 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5295,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1944 38),(R Z6913 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z3013 u90 90),(R (R Z7643 u28 28) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4751,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1089,(R Z5616 u100 100),Z1089,Z1089⟩,⟨Z2343,Z7096,Z2343,Z2343⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z414 1),(R Z4945 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R Z6443 u118 118),Z1381,Z1381⟩,⟨(R u49 Z2550 49),(R Z7237 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3501⟩,⟨⟨Z689,(R Z5156 u100 100),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6805 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2840 127),(R (R Z7523 u88 88) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩,⟨⟨(R Z912 u90 90),(R (R Z5330 u90 90) u100 100),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2083,(R (R Z6953 u70 70) u88 88),Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R Z7684 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4224⟩⟩,⟨⟨⟨Z161,(R Z4785 u90 90),Z161,Z161⟩,⟨(R u87 Z1168 87),(R Z5774 u100 100),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2364,(R Z7129 u98 98),Z2364,Z2364⟩,(R u63 Z3267 63)⟩,⟨⟨Z475,(R (R Z5038 u76 76) u112 112),Z475,Z475⟩,⟨(R Z1470 u31 31),(R Z6695 u118 118),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2633 113),(R Z7270 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩,⟨⟨(R Z721 u70 70),Z5200,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1808,(R Z6840 u98 98),Z1808,Z1808⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7563 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3874⟩,⟨⟨Z973,(R Z5375 u100 100),Z973,Z973⟩,⟨Z2135,(R (R Z6982 u70 70) u98 98),Z2135,Z2135⟩,⟨(R u108 Z3107 108),(R (R Z7739 u98 98) u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4392 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4560 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,(R (R Z5511 u90 90) u100 100),Z1016,Z1016⟩,⟨(R u108 Z2178 108),(R (R Z7014 u70 70) u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3162 127),(R Z7796 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4864 u100 100) u112 112),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1274,(R Z5870 u112 112),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7185,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3359⟩,⟨⟨(R u79 Z551 79),Z5076,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1505,Z6748,Z1505,Z1505⟩,⟨Z2691,(R (R Z7409 u88 88) u118 118),Z2691,Z2691⟩,Z3680⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5251,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1920 u102 102),(R (R Z6891 u70 70) u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2984,(R Z7603 u118 118),Z2984,Z2984⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4712 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R (R Z5568 u90 90) u112 112),Z1076,Z1076⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z7050,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,Z3216⟩,⟨⟨Z353,(R (R Z4917 u76 76) u112 112),Z353,Z353⟩,⟨Z1308,(R Z6079 u70 70),Z1308,Z1308⟩,⟨(R u113 Z2535 113),Z7216,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3460⟩,⟨⟨(R u79 Z645 79),(R Z5113 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1546,(R Z6783 u98 98),Z1546,Z1546⟩,⟨Z2757,(R (R (R Z7502 u28 28) u88 88) u98 98),Z2757,Z2757⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5303 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2006 104),(R (R Z6918 u70 70) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3017 u90 90),(R (R Z7649 u28 28) u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4764 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1093,(R Z5669 u100 100),Z1093,Z1093⟩,⟨(R u38 Z2350 38),Z7106,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z437 65),(R Z4951 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1389 u95 95),(R (R Z6488 u28 28) u118 118),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2576 113),(R Z7248 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3519⟩,⟨⟨Z693,Z5176,Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6816 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2849 127),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨Z917,(R Z5338 u90 90),Z917,Z917⟩,⟨Z2109,(R (R Z6958 u70 70) u88 88),Z2109,Z2109⟩,⟨(R u127 Z3063 127),(R Z7689 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4248⟩⟩,⟨⟨⟨Z179,Z4792,Z179,Z179⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z5784 u100 100) u112 112),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u38 Z2368 38),(R (R Z7135 u98 98) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z484,(R Z5054 u76 76),Z484,Z484⟩,⟨Z1480,(R Z6714 u70 70),Z1480,Z1480⟩,⟨Z2645,(R Z7290 u118 118),Z2645,Z2645⟩,Z3615⟩,⟨⟨(R u15 Z728 15),Z5205,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1814 u100 100),(R (R Z6846 u98 98) u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2940 113),(R (R Z7568 u28 28) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩,⟨⟨Z980,(R Z5381 u100 100),Z980,Z980⟩,⟨Z2143,(R (R Z6990 u70 70) u118 118),Z2143,Z2143⟩,⟨(R u108 Z3111 108),(R Z7747 u98 98),(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R Z4412 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4636 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1021 u88 88),(R (R Z5522 u90 90) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2203,(R (R Z7032 u70 70) u118 118),Z2203,Z2203⟩,⟨(R u127 Z3166 127),(R Z7838 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u38 Z263 38),Z4886,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1285 u90 90),(R Z6023 u118 118),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7200 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3412⟩,⟨⟨(R Z562 u76 76),(R Z5084 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1510,(R Z6754 u98 98),Z1510,Z1510⟩,⟨(R Z2697 u100 100),(R Z7444 u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3703⟩,⟨⟨(R u15 Z765 15),Z5257,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1930 38),(R Z6900 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2992,(R Z7628 u118 118),Z2992,Z2992⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4728,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1080,(R (R Z5581 u90 90) u112 112),Z1080,Z1080⟩,⟨Z2295,(R Z7084 u88 88),Z2295,Z2295⟩,(R Z3225 u118 118)⟩,⟨⟨(R Z377 u40 40),(R (R Z4927 u76 76) u100 100),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1341,(R Z6099 u70 70),Z1341,Z1341⟩,⟨(R u49 Z2542 49),Z7226,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3488⟩,⟨⟨(R u79 Z656 79),Z5126,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1550 u96 96),(R (R Z6794 u28 28) u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u38 Z2769 38),(R (R Z7508 u28 28) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3764⟩,⟨⟨Z885,(R Z5307 u112 112),Z885,Z885⟩,⟨Z2029,(R Z6935 u70 70),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R Z7657 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4771,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R Z5698 u112 112),Z1107,Z1107⟩,⟨(R u38 Z2356 38),(R Z7112 u28 28),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4976 u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1429,(R Z6547 u98 98),Z1429,Z1429⟩,⟨(R u49 Z2598 49),(R Z7254 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3547⟩,⟨⟨Z704,Z5184,Z704,Z704⟩,⟨Z1765,(R Z6820 u28 28),Z1765,Z1765⟩,⟨Z2872,(R (R Z7537 u88 88) u118 118),Z2872,Z2872⟩,Z3858⟩,⟨⟨(R u87 Z949 87),Z5345,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2116,(R (R Z6971 u28 28) u70 70),Z2116,Z2116⟩,⟨(R (R Z3095 u28 28) u44 44),Z7702,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4274 u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4797,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u32 Z1197 32),(R Z5788 u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2393,Z7148,Z2393,Z2393⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5060,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1491,(R Z6720 u70 70),Z1491,Z1491⟩,⟨Z2665,(R (R Z7310 u88 88) u98 98),Z2665,Z2665⟩,Z3619⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5223 u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1822,Z6855,Z1822,Z1822⟩,⟨(R u113 Z2952 113),(R (R Z7576 u28 28) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3918 u90 90)⟩,⟨⟨Z989,Z5400,Z989,Z989⟩,⟨Z2153,(R (R Z6995 u70 70) u98 98),Z2153,Z2153⟩,⟨(R u108 Z3116 108),(R Z7758 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4659 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1051 87),(R Z5530 u90 90),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u108 Z2218 108),(R Z7039 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3195,(R Z7851 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z309 15),(R Z4899 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1294,(R Z6043 u70 70),Z1294,Z1294⟩,⟨(R u113 Z2526 113),(R (R Z7205 u88 88) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3432⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5102 u90 90),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u32 Z1514 32),(R Z6762 u118 118),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2707 49),Z7458,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3722⟩,⟨⟨(R u79 Z786 79),(R Z5275 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1934 38),(R Z6906 u70 70),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3003,(R Z7634 u28 28),Z3003,Z3003⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4735 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1085,(R Z5585 u90 90),Z1085,Z1085⟩,⟨Z2330,(R Z7091 u88 88),Z2330,Z2330⟩,(R Z3229 u118 118)⟩,⟨⟨(R u104 Z397 104),(R Z4935 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1369,(R Z6255 u98 98),Z1369,Z1369⟩,⟨(R u49 Z2546 49),(R Z7230 u28 28),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3495⟩,⟨⟨(R u79 Z660 79),Z5136,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z6800 u88 88),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u63 Z2814 63),(R (R Z7512 u88 88) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3794⟩,⟨⟨Z902,Z5311,Z902,Z902⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z6948 u70 70) u88 88),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z3045 127),(R (R Z7665 u28 28) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4191⟩⟩,⟨⟨⟨Z141,(R Z4780 u112 112),Z141,Z141⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5770 u100 100) u112 112),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2360,(R Z7118 u98 98),Z2360,Z2360⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z455,(R (R Z5014 u76 76) u100 100),Z455,Z455⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6567 u98 98),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2622 113),Z7261,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3572⟩,⟨⟨Z713,(R Z5194 u90 90),Z713,Z713⟩,⟨Z1787,(R Z6829 u98 98),Z1787,Z1787⟩,⟨(R Z2884 u40 40),(R Z7545 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3864⟩,⟨⟨(R u87 Z961 87),Z5350,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2130,(R (R Z6978 u28 28) u70 70),Z2130,Z2130⟩,⟨(R u108 Z3100 108),(R Z7730 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4819 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1202 32),(R Z5847 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2398 u102 102) u112 112),Z7167,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3317⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5067,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1496 u95 95),(R Z6725 u70 70),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2670,(R (R Z7333 u28 28) u98 98),Z2670,Z2670⟩,Z3637⟩,⟨⟨(R u79 Z746 79),(R Z5230 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6879 u118 118),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2958 113),(R Z7588 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4000⟩,⟨⟨Z999,(R Z5408 u112 112),Z999,Z999⟩,⟨(R u108 Z2163 108),(R (R Z7000 u70 70) u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3127 63),(R (R Z7766 u98 98) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4456 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4504,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1010,Z5416,Z1010,Z1010⟩,⟨Z2172,(R Z7008 u70 70),Z2172,Z2172⟩,⟨(R u127 Z3152 127),Z7793,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4861 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1259,(R Z5863 u112 112),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7172 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3351⟩,⟨⟨(R u15 Z519 15),Z5072,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1502 32),Z6731,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2684,(R (R Z7399 u28 28) u88 88),Z2684,Z2684⟩,Z3649⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5237 u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1917,(R (R Z6887 u70 70) u88 88),Z1917,Z1917⟩,⟨Z2977,(R (R Z7595 u98 98) u118 118),Z2977,Z2977⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1064 87),(R (R Z5550 u90 90) u100 100),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u108 Z2271 108),Z7044,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3210⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4905 u76 76),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1305,(R (R Z6063 u70 70) u98 98),Z1305,Z1305⟩,⟨(R u113 Z2532 113),(R (R Z7213 u88 88) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3452⟩,⟨⟨(R u15 Z630 15),(R Z5110 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1534,Z6776,Z1534,Z1534⟩,⟨(R u113 Z2744 113),(R (R Z7499 u88 88) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5296,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R Z6914 u70 70),Z1977,Z1977⟩,⟨(R Z3014 u90 90),(R (R Z7644 u28 28) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4752,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1090,(R Z5634 u112 112),Z1090,Z1090⟩,⟨Z2344,(R Z7097 u98 98),Z2344,Z2344⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z4948 u76 76) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z6455 u28 28) u98 98),Z1382,Z1382⟩,⟨(R u49 Z2551 49),Z7245,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3505⟩,⟨⟨Z690,Z5173,Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6806 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R (R Z7525 u88 88) u98 98),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3829⟩,⟨⟨Z913,(R Z5333 u90 90),Z913,Z913⟩,⟨Z2104,(R (R Z6955 u70 70) u88 88),Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R (R Z7685 u28 28) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4232⟩⟩,⟨⟨⟨Z162,Z4786,Z162,Z162⟩,⟨(R u87 Z1171 87),(R (R Z5775 u100 100) u112 112),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u38 Z2365 38),(R Z7131 u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z478,(R Z5039 u76 76),Z478,Z478⟩,⟨(R Z1471 u31 31),(R Z6703 u118 118),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2634 113),Z7279,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩,⟨⟨(R Z722 u70 70),Z5201,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1809,(R Z6842 u98 98),Z1809,Z1809⟩,⟨(R u49 Z2920 49),(R (R Z7564 u88 88) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩,⟨⟨Z974,(R (R Z5378 u100 100) u112 112),Z974,Z974⟩,⟨Z2136,(R Z6984 u70 70),Z2136,Z2136⟩,⟨Z3108,(R Z7740 u98 98),Z3108,Z3108⟩,(R Z4400 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4568 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1017 u88 88),(R Z5514 u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2181,(R Z7015 u70 70),Z2181,Z2181⟩,⟨(R u127 Z3163 127),(R Z7806 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4865 u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1280,Z5872,Z1280,Z1280⟩,⟨(R (R Z2475 u40 40) u44 44),Z7187,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3372⟩,⟨⟨(R u79 Z555 79),(R Z5078 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1506,(R Z6750 u88 88),Z1506,Z1506⟩,⟨(R Z2694 u100 100),(R Z7410 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3686⟩,⟨⟨(R u15 Z762 15),(R Z5254 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),(R Z6892 u70 70),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2985,Z7604,Z2985,Z2985⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4716 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5569 u90 90),Z1077,Z1077⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z7052,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3219⟩,⟨⟨Z365,(R Z4918 u76 76),Z365,Z365⟩,⟨(R Z1310 u28 28),(R Z6087 u70 70),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u113 Z2537 113),(R Z7217 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3463⟩,⟨⟨(R u79 Z646 79),(R Z5114 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6784,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2762,(R (R Z7503 u28 28) u88 88),Z2762,Z2762⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5304,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2007 104),(R (R Z6920 u28 28) u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3018,(R (R (R Z7650 u28 28) u98 98) u118 118),Z3018,Z3018⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1094,(R Z5671 u100 100),Z1094,Z1094⟩,⟨Z2351,(R Z7107 u28 28),Z2351,Z2351⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1390 u95 95),(R Z6495 u98 98),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z7249 u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3524⟩,⟨⟨Z694,Z5177,Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6817,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z7530 u88 88) u98 98),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3847⟩,⟨⟨(R Z939 u23 23),(R Z5339 u90 90),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z2110,(R (R Z6959 u28 28) u70 70),Z2110,Z2110⟩,⟨Z3071,(R Z7693 u98 98),Z3071,Z3071⟩,Z4252⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4794,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z5785 u100 100) u112 112),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2380,(R Z7136 u98 98),Z2380,Z2380⟩,(R u63 Z3272 63)⟩,⟨⟨Z485,(R Z5055 u76 76),Z485,Z485⟩,⟨Z1481,(R Z6715 u70 70),Z1481,Z1481⟩,⟨Z2647,Z7291,Z2647,Z2647⟩,Z3616⟩,⟨⟨(R u15 Z731 15),Z5206,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1815 u100 100),(R Z6847 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2943 113),(R Z7569 u28 28),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3881⟩,⟨⟨Z982,(R Z5393 u112 112),Z982,Z982⟩,⟨Z2144,(R Z6991 u70 70),Z2144,Z2144⟩,⟨(R u108 Z3113 108),(R Z7755 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4414 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4640,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1022 u88 88),(R Z5525 u90 90),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2212 u44 44),(R Z7033 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,Z7839,Z3175,Z3175⟩⟩,⟨⟨(R u38 Z267 38),(R Z4890 u112 112),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1286 u90 90),(R Z6031 u70 70),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2518 49),(R Z7202 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3417⟩,⟨⟨Z576,Z5085,Z576,Z576⟩,⟨(R u32 Z1511 32),Z6755,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2698 u100 100),(R Z7449 u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3706⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5270 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1931 38),(R Z6902 u70 70),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2994,Z7631,Z2994,Z2994⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4732,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R (R Z5582 u90 90) u112 112),Z1082,Z1082⟩,⟨Z2319,(R (R Z7085 u88 88) u98 98),Z2319,Z2319⟩,Z3226⟩,⟨⟨(R Z378 u40 40),(R Z4930 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z6131 u98 98),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u49 Z2543 49),(R Z7227 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3489⟩,⟨⟨(R u79 Z657 79),(R Z5128 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z6796 u88 88) u98 98),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u38 Z2773 38),(R (R Z7509 u28 28) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3765⟩,⟨⟨Z887,(R Z5308 u112 112),Z887,Z887⟩,⟨(R u104 Z2066 104),(R (R Z6936 u70 70) u98 98),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3025 63),(R (R Z7658 u28 28) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4772,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1123 u70 70) u88 88),(R Z5702 u112 112),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u38 Z2357 38),(R Z7115 u28 28),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4977 u76 76) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6555 u98 98),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2608 49),(R (R Z7255 u98 98) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3553⟩,⟨⟨Z707,(R Z5187 u112 112),Z707,Z707⟩,⟨Z1770,(R Z6826 u28 28),Z1770,Z1770⟩,⟨(R Z2880 u40 40),(R Z7538 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3860⟩,⟨⟨(R u87 Z950 87),Z5347,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2119,(R (R (R Z6972 u28 28) u70 70) u98 98),Z2119,Z2119⟩,⟨(R (R Z3096 u28 28) u44 44),Z7708,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4276 u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4798,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u32 Z1199 32),(R Z5828 u112 112),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7150 u118 118),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5061,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1493,(R (R Z6721 u70 70) u98 98),Z1493,Z1493⟩,⟨Z2666,(R Z7317 u88 88),Z2666,Z2666⟩,Z3620⟩,⟨⟨(R u79 Z742 79),(R (R Z5225 u90 90) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1828,Z6859,Z1828,Z1828⟩,⟨(R u113 Z2953 113),(R Z7577 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z995 u28 28),Z5401,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2154,(R (R Z6997 u70 70) u98 98),Z2154,Z2154⟩,⟨(R u108 Z3117 108),(R Z7763 u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4432 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4676,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1052 87),(R Z5531 u90 90),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u108 Z2219 108),Z7040,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3199⟩,⟨⟨(R u79 Z328 79),(R Z4900 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1295,(R Z6051 u70 70),Z1295,Z1295⟩,⟨(R u113 Z2527 113),(R Z7206 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3434⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5103 u90 90),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u32 Z1515 32),Z6763,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2719 49),(R (R Z7489 u28 28) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3724⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5276 u100 100),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u38 Z1941 38),(R (R Z6907 u70 70) u98 98),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3005,(R Z7640 u28 28),Z3005,Z3005⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R (R Z4737 u76 76) u90 90),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1086,(R Z5586 u90 90),Z1086,Z1086⟩,⟨Z2338,(R (R Z7093 u88 88) u118 118),Z2338,Z2338⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4938 u76 76) u90 90),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1371,(R Z6287 u118 118),Z1371,Z1371⟩,⟨(R u49 Z2547 49),(R Z7234 u28 28),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3496⟩,⟨⟨Z669,Z5137,Z669,Z669⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6802 u88 88),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u63 Z2820 63),(R Z7518 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3799⟩,⟨⟨Z903,Z5312,Z903,Z903⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R (R Z6949 u70 70) u88 88) u98 98),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3049 127),(R Z7674 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4200 u90 90)⟩⟩,⟨⟨⟨Z158,Z4781,Z158,Z158⟩,⟨(R (R Z1127 u70 70) u118 118),(R Z5771 u100 100),(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2361,Z7125,Z2361,Z2361⟩,Z3264⟩,⟨⟨Z459,(R (R (R Z5017 u76 76) u100 100) u112 112),Z459,Z459⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6595 u118 118),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2623 113),Z7262,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩,⟨⟨Z716,Z5195,Z716,Z716⟩,⟨Z1788,Z6830,Z1788,Z1788⟩,⟨(R Z2885 u40 40),(R (R Z7555 u88 88) u118 118),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3866⟩,⟨⟨Z967,Z5351,Z967,Z967⟩,⟨Z2131,(R (R Z6979 u28 28) u70 70),Z2131,Z2131⟩,⟨Z3101,(R Z7732 u118 118),Z3101,Z3101⟩,Z4312⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4823 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1205 u23 23),(R Z5849 u112 112),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7168 u118 118),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3318⟩,⟨⟨Z512,Z5068,Z512,Z512⟩,⟨(R Z1497 u95 95),(R Z6727 u70 70),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2671,(R Z7340 u28 28),Z2671,Z2671⟩,Z3639⟩,⟨⟨(R u79 Z747 79),(R (R Z5231 u90 90) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6881 u118 118),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2961,(R Z7589 u98 98),Z2961,Z2961⟩,(R Z4012 u100 100)⟩,⟨⟨Z1000,(R Z5412 u112 112),Z1000,Z1000⟩,⟨(R u108 Z2165 108),(R Z7003 u70 70),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3128 63),(R Z7767 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4508,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1011,Z5417,Z1011,Z1011⟩,⟨(R u108 Z2174 108),(R Z7010 u70 70),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3153 127),(R Z7794 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4862 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1260,(R Z5865 u112 112),Z1260,Z1260⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7174 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3352⟩,⟨⟨(R u15 Z531 15),(R Z5074 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1503 32),(R Z6738 u98 98),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2686,(R (R Z7401 u88 88) u98 98),Z2686,Z2686⟩,Z3654⟩,⟨⟨(R u15 Z759 15),(R Z5243 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),(R (R Z6889 u28 28) u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2978,(R Z7596 u98 98),Z2978,Z2978⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4696 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1065 87),(R Z5564 u90 90),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z7047,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,Z3213⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z4907 u76 76) u90 90),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1306,(R Z6067 u70 70),Z1306,Z1306⟩,⟨(R u113 Z2533 113),(R Z7214 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3456⟩,⟨⟨(R u15 Z632 15),(R (R Z5111 u90 90) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1535,(R Z6777 u118 118),Z1535,Z1535⟩,⟨(R u113 Z2745 113),(R Z7500 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5297,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2001 u40 40),(R (R Z6915 u70 70) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3015 u90 90),(R (R Z7646 u28 28) u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4754 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1091,(R Z5647 u112 112),Z1091,Z1091⟩,⟨Z2347,Z7098,Z2347,Z2347⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z426 1),(R Z4949 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1387,(R (R Z6456 u28 28) u98 98),Z1387,Z1387⟩,⟨(R u113 Z2569 113),(R Z7246 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3510⟩,⟨⟨Z691,(R Z5174 u112 112),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6808 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2846 127),(R (R Z7527 u88 88) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩,⟨⟨(R Z914 u90 90),(R (R Z5336 u90 90) u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2107,(R (R Z6956 u70 70) u88 88),Z2107,Z2107⟩,⟨(R u127 Z3061 127),(R (R Z7687 u28 28) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4240 u112 112)⟩⟩,⟨⟨⟨Z164,Z4787,Z164,Z164⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z5779 u100 100) u112 112),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u38 Z2366 38),(R Z7133 u98 98),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3269 63)⟩,⟨⟨Z482,(R (R Z5051 u76 76) u112 112),Z482,Z482⟩,⟨Z1478,(R Z6711 u118 118),Z1478,Z1478⟩,⟨(R u113 Z2635 113),(R Z7288 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3613⟩,⟨⟨(R Z723 u70 70),Z5202,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1812 u100 100),(R Z6844 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2921 49),(R (R Z7566 u88 88) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3878⟩,⟨⟨Z976,(R Z5379 u100 100),Z976,Z976⟩,⟨Z2141,(R Z6988 u70 70),Z2141,Z2141⟩,⟨(R u108 Z3109 108),(R Z7744 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R Z4404 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4576 u100 100) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1018 u88 88),(R Z5519 u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2187 u98 98),(R (R Z7025 u70 70) u118 118),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3164 127),(R Z7813 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z261,(R Z4866 u100 100),Z261,Z261⟩,⟨(R Z1282 u90 90),(R Z5955 u70 70),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2477 u44 44),(R Z7188 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3395⟩,⟨⟨(R u79 Z556 79),Z5081,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1507,Z6751,Z1507,Z1507⟩,⟨Z2695,(R Z7413 u98 98),Z2695,Z2695⟩,Z3697⟩,⟨⟨(R u15 Z763 15),Z5255,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,(R Z6893 u70 70),Z1923,Z1923⟩,⟨Z2989,(R Z7610 u118 118),Z2989,Z2989⟩,(R (R Z4068 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4720 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1078,(R Z5571 u90 90),Z1078,Z1078⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R Z7082 u88 88),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,Z3222⟩,⟨⟨(R Z375 u40 40),(R Z4921 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1311 u28 28),(R Z6091 u70 70),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u113 Z2538 113),Z7218,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3465⟩,⟨⟨(R u79 Z647 79),Z5115,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6790,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u38 Z2767 38),(R (R Z7504 u28 28) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3762⟩,⟨⟨Z864,Z5305,Z864,Z864⟩,⟨(R u104 Z2009 104),(R Z6929 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3019 63),(R (R Z7651 u28 28) u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4768,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R Z5689 u112 112),Z1095,Z1095⟩,⟨Z2352,(R (R Z7108 u28 28) u98 98),Z2352,Z2352⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4972 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1392 u95 95),(R Z6535 u98 98),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2595 49),(R Z7251 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3525⟩,⟨⟨Z695,(R Z5179 u112 112),Z695,Z695⟩,⟨(R u38 Z1723 38),(R Z6818 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z7533 u88 88),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3848⟩,⟨⟨(R Z940 u23 23),Z5340,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2113,(R Z6960 u70 70),Z2113,Z2113⟩,⟨(R Z3093 u28 28),(R Z7694 u98 98),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4795 u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u32 Z1193 32),(R Z5786 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2381,(R Z7143 u118 118),Z2381,Z2381⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z492,Z5057,Z492,Z492⟩,⟨Z1482,(R (R Z6717 u70 70) u88 88),Z1482,Z1482⟩,⟨Z2661,(R Z7292 u118 118),Z2661,Z2661⟩,Z3617⟩,⟨⟨(R u15 Z732 15),Z5207,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,Z6853,Z1817,Z1817⟩,⟨(R u113 Z2946 113),(R Z7574 u28 28),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3885⟩,⟨⟨Z983,Z5398,Z983,Z983⟩,⟨Z2145,(R (R Z6992 u70 70) u98 98),Z2145,Z2145⟩,⟨(R u108 Z3114 108),(R Z7756 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R Z4416 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z5528 u90 90) u112 112),Z1023,Z1023⟩,⟨(R Z2214 u44 44),(R (R Z7034 u70 70) u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,Z7841,Z3177,Z3177⟩⟩,⟨⟨Z268,(R Z4894 u112 112),Z268,Z268⟩,⟨Z1287,(R Z6035 u70 70),Z1287,Z1287⟩,⟨(R u49 Z2524 49),(R (R Z7203 u28 28) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3418⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5086,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u32 Z1512 32),Z6758,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2699 u100 100),(R Z7450 u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3716⟩,⟨⟨(R u15 Z767 15),(R (R Z5273 u100 100) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1932 38),(R (R Z6903 u70 70) u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2997,(R Z7632 u118 118),Z2997,Z2997⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4733 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1083,(R (R Z5583 u90 90) u112 112),Z1083,Z1083⟩,⟨Z2326,(R Z7087 u88 88),Z2326,Z2326⟩,(R Z3227 u118 118)⟩,⟨⟨(R Z379 u40 40),(R (R Z4933 u76 76) u112 112),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6163 u118 118),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u49 Z2544 49),(R (R Z7228 u28 28) u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3491⟩,⟨⟨(R u79 Z658 79),(R Z5134 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z6797 u88 88),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨Z2775,(R (R (R Z7510 u28 28) u88 88) u118 118),Z2775,Z2775⟩,Z3771⟩,⟨⟨Z888,(R Z5309 u112 112),Z888,Z888⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R Z6944 u70 70) u118 118),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨(R u63 Z3036 63),(R Z7659 u28 28),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4189⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4774 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5761 u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2358,(R (R Z7116 u28 28) u118 118),Z2358,Z2358⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4978 u76 76) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6559 u98 98),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),(R Z7256 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3559⟩,⟨⟨Z709,(R Z5189 u112 112),Z709,Z709⟩,⟨Z1773,(R (R Z6827 u28 28) u118 118),Z1773,Z1773⟩,⟨(R Z2882 u40 40),(R Z7540 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3861⟩,⟨⟨Z951,(R Z5348 u112 112),Z951,Z951⟩,⟨Z2121,(R (R Z6973 u28 28) u70 70),Z2121,Z2121⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7710 u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,Z4292⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4813 u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u32 Z1200 32),(R Z5832 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2396 u102 102) u112 112),Z7159,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5063 u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1494 u95 95),(R Z6722 u70 70),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2667,(R (R Z7318 u88 88) u118 118),Z2667,Z2667⟩,Z3632⟩,⟨⟨(R u79 Z743 79),(R Z5228 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1834,(R Z6861 u118 118),Z1834,Z1834⟩,⟨(R u113 Z2955 113),Z7585,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3984⟩,⟨⟨(R Z996 u28 28),Z5402,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2155,(R (R Z6998 u70 70) u98 98),Z2155,Z2155⟩,⟨Z3119,(R (R Z7764 u98 98) u118 118),Z3119,Z3119⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4680 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1053 87),(R (R Z5544 u90 90) u100 100),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u108 Z2223 108),(R Z7041 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3200⟩,⟨⟨(R u79 Z331 79),Z4901,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1296,(R (R Z6055 u28 28) u70 70),Z1296,Z1296⟩,⟨(R u113 Z2528 113),(R Z7207 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3437⟩,⟨⟨Z618,(R (R Z5105 u90 90) u100 100),Z618,Z618⟩,⟨(R u32 Z1516 32),(R Z6765 u88 88),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2738 113),(R (R Z7491 u88 88) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5289,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1942 38),(R Z6908 u70 70),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3008,(R (R Z7641 u28 28) u118 118),Z3008,Z3008⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4741 u76 76) u100 100),Z88,Z88⟩,⟨Z1087,(R Z5610 u100 100),Z1087,Z1087⟩,⟨Z2340,(R Z7094 u88 88),Z2340,Z2340⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z408 1),(R Z4939 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,(R Z6311 u98 98),Z1375,Z1375⟩,⟨(R u49 Z2548 49),(R Z7235 u28 28),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3498⟩,⟨⟨Z671,(R Z5150 u100 100),Z671,Z671⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),(R Z6803 u88 88),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u127 Z2834 127),(R (R Z7520 u88 88) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3810⟩,⟨⟨Z906,(R Z5327 u90 90),Z906,Z906⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z6950 u70 70) u88 88),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z3050 127),(R Z7677 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4204⟩⟩,⟨⟨⟨Z159,Z4782,Z159,Z159⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z5772 u100 100),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨(R u38 Z2362 38),(R Z7126 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3265 63)⟩,⟨⟨Z471,(R (R Z5018 u76 76) u100 100),Z471,Z471⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6623 u118 118),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2624 113),(R Z7263 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3578⟩,⟨⟨(R Z718 u70 70),Z5196,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1789,Z6836,Z1789,Z1789⟩,⟨(R u104 Z2891 104),(R Z7556 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3868⟩,⟨⟨Z970,Z5356,Z970,Z970⟩,⟨Z2133,(R (R (R Z6980 u28 28) u70 70) u118 118),Z2133,Z2133⟩,⟨(R u108 Z3105 108),(R Z7735 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4376 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4824 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,Z5851,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7169,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3320⟩,⟨⟨(R u15 Z513 15),(R Z5069 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1499 u95 95),(R Z6728 u70 70),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2678,(R (R Z7341 u28 28) u118 118),Z2678,Z2678⟩,Z3641⟩,⟨⟨(R u79 Z748 79),(R Z5232 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1873 38),Z6882,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2965,(R Z7591 u98 98),Z2965,Z2965⟩,Z4020⟩,⟨⟨Z1004,(R Z5413 u112 112),Z1004,Z1004⟩,⟨(R u108 Z2166 108),(R Z7005 u70 70),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3137 63),(R (R Z7768 u98 98) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4468⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1012,(R Z5509 u90 90),Z1012,Z1012⟩,⟨(R u108 Z2175 108),(R Z7012 u70 70),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3154 127),Z7795,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4863 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1261,(R Z5869 u112 112),Z1261,Z1261⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7176 u28 28),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3357⟩,⟨⟨(R u79 Z550 79),Z5075,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1504 32),(R Z6746 u118 118),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2688,(R Z7408 u88 88),Z2688,Z2688⟩,Z3656⟩,⟨⟨(R u15 Z760 15),(R Z5248 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),(R Z6890 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2981,Z7601,Z2981,Z2981⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4704,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1074,(R Z5566 u90 90),Z1074,Z1074⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z7049,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,Z3215⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4914 u76 76),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1307,(R Z6071 u70 70),Z1307,Z1307⟩,⟨(R u113 Z2534 113),(R Z7215 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩,⟨⟨(R u15 Z634 15),(R Z5112 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,(R Z6779 u88 88),Z1536,Z1536⟩,⟨(R Z2750 u118 118),(R (R Z7501 u28 28) u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5299 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2004 104),(R Z6916 u70 70),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3016 u90 90),(R (R Z7648 u28 28) u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4758 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1092,(R (R Z5668 u100 100) u112 112),Z1092,Z1092⟩,⟨Z2348,Z7104,Z2348,Z2348⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u65 Z434 65),(R Z4950 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1388 u95 95),(R (R Z6487 u28 28) u118 118),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2571 113),Z7247,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3517⟩,⟨⟨Z692,Z5175,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6815,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z7528 u88 88) u98 98),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3832⟩,⟨⟨(R Z915 u90 90),(R Z5337 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2108,(R (R (R Z6957 u70 70) u88 88) u118 118),Z2108,Z2108⟩,⟨(R u127 Z3062 127),(R Z7688 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4244⟩⟩,⟨⟨⟨Z173,(R Z4789 u100 100),Z173,Z173⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R Z5783 u100 100) u112 112),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2367,(R Z7134 u98 98),Z2367,Z2367⟩,(R u63 Z3270 63)⟩,⟨⟨Z483,(R (R Z5052 u76 76) u112 112),Z483,Z483⟩,⟨Z1479,(R Z6713 u70 70),Z1479,Z1479⟩,⟨(R u113 Z2636 113),Z7289,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3614⟩,⟨⟨(R u15 Z727 15),(R Z5204 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1813 u100 100),(R Z6845 u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2932 49),(R Z7567 u28 28),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩,⟨⟨Z977,(R Z5380 u100 100),Z977,Z977⟩,⟨Z2142,(R Z6989 u70 70),Z2142,Z2142⟩,⟨Z3110,(R (R Z7746 u98 98) u118 118),Z3110,Z3110⟩,(R (R Z4408 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4580 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1019 u88 88),(R Z5520 u90 90),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2189,(R Z7031 u70 70),Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z7817 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4867 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1283 u90 90),(R Z5991 u98 98),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2478 u40 40),(R Z7192 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3397⟩,⟨⟨(R u79 Z557 79),Z5082,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1508,(R Z6752 u28 28),Z1508,Z1508⟩,⟨(R Z2696 u100 100),(R Z7442 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3699⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5256,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1929 38),(R (R Z6899 u70 70) u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2990,(R Z7621 u118 118),Z2990,Z2990⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,(R Z5579 u90 90),Z1079,Z1079⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R Z7083 u28 28) u88 88),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,(R Z3224 u118 118)⟩,⟨⟨(R Z376 u40 40),(R (R Z4923 u76 76) u90 90),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1314 u28 28),(R (R Z6095 u70 70) u118 118),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u113 Z2540 113),Z7224,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3467⟩,⟨⟨(R u79 Z648 79),Z5120,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6793 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2768,(R (R Z7506 u28 28) u88 88),Z2768,Z2768⟩,Z3763⟩,⟨⟨Z875,Z5306,Z875,Z875⟩,⟨(R u104 Z2010 104),(R (R Z6932 u70 70) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3023 63),(R Z7652 u28 28),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4770 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,Z5692,Z1096,Z1096⟩,⟨(R u38 Z2353 38),(R Z7109 u28 28),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1393 u95 95),(R Z6539 u98 98),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2597 49),(R Z7253 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3546⟩,⟨⟨Z703,(R Z5183 u112 112),Z703,Z703⟩,⟨Z1736,(R (R Z6819 u28 28) u98 98),Z1736,Z1736⟩,⟨Z2859,(R Z7536 u88 88),Z2859,Z2859⟩,Z3854⟩,⟨⟨(R u87 Z948 87),(R Z5342 u100 100),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2115,(R Z6970 u70 70),Z2115,Z2115⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7695 u98 98) u118 118),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,Z4264⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4796,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u32 Z1196 32),(R Z5787 u100 100),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2384,Z7144,Z2384,Z2384⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z503,(R Z5059 u90 90),Z503,Z503⟩,⟨Z1490,(R (R Z6719 u28 28) u70 70),Z1490,Z1490⟩,⟨Z2664,(R (R Z7308 u28 28) u88 88),Z2664,Z2664⟩,Z3618⟩,⟨⟨(R u15 Z735 15),(R Z5222 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,(R Z6854 u118 118),Z1821,Z1821⟩,⟨(R u113 Z2947 113),(R Z7575 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3886⟩,⟨⟨Z986,(R Z5399 u112 112),Z986,Z986⟩,⟨Z2146,(R (R Z6993 u70 70) u98 98),Z2146,Z2146⟩,⟨Z3115,(R (R Z7757 u98 98) u118 118),Z3115,Z3115⟩,(R Z4420 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4657 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u23 23),(R Z5529 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u108 Z2217 108),(R (R Z7036 u70 70) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3194,Z7850,Z3194,Z3194⟩⟩,⟨⟨Z300,Z4897,Z300,Z300⟩,⟨Z1293,(R Z6039 u70 70),Z1293,Z1293⟩,⟨(R u113 Z2525 113),(R Z7204 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3420⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5087,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u32 Z1513 32),Z6761,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2700,(R (R Z7451 u98 98) u118 118),Z2700,Z2700⟩,Z3719⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5274 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1933 38),(R (R Z6905 u28 28) u70 70),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3002,(R (R Z7633 u28 28) u98 98),Z3002,Z3002⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4734 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1084,(R Z5584 u90 90),Z1084,Z1084⟩,⟨Z2329,(R Z7089 u88 88),Z2329,Z2329⟩,(R Z3228 u118 118)⟩,⟨⟨(R u104 Z386 104),(R Z4934 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z6195 u98 98),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2545 49),(R Z7229 u28 28),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3493⟩,⟨⟨(R u79 Z659 79),Z5135,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z6798 u88 88),(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨Z2806,(R (R Z7511 u28 28) u88 88),Z2806,Z2806⟩,Z3773⟩,⟨⟨Z889,Z5310,Z889,Z889⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R (R Z6947 u28 28) u70 70) u88 88),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨(R u63 Z3037 63),(R Z7664 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4777,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R Z5764 u100 100) u112 112),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R u38 Z2359 38),(R Z7117 u28 28),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4987 u76 76) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z6563 u98 98) u118 118),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2621 113),Z7259,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3566⟩,⟨⟨Z710,Z5190,Z710,Z710⟩,⟨Z1786,(R Z6828 u28 28),Z1786,Z1786⟩,⟨(R Z2883 u40 40),(R (R Z7544 u88 88) u118 118),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3863⟩,⟨⟨(R u87 Z960 87),Z5349,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2125,(R (R Z6974 u28 28) u70 70),Z2125,Z2125⟩,⟨Z3099,(R Z7728 u118 118),Z3099,Z3099⟩,Z4306⟩⟩,⟨⟨⟨Z194,(R (R Z4816 u90 90) u100 100),Z194,Z194⟩,⟨Z1201,(R Z5843 u112 112),Z1201,Z1201⟩,⟨(R Z2397 u112 112),Z7162,(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R Z510 u90 90),Z5066,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1495 u95 95),(R Z6723 u70 70),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2669,(R Z7322 u98 98),Z2669,Z2669⟩,Z3633⟩,⟨⟨(R u79 Z744 79),(R Z5229 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6872 u118 118),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2956 113),Z7587,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3985⟩,⟨⟨Z998,(R Z5404 u112 112),Z998,Z998⟩,⟨Z2156,(R (R (R Z6999 u70 70) u98 98) u118 118),Z2156,Z2156⟩,⟨Z3124,(R Z7765 u98 98),Z3124,Z3124⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4684,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1058,(R (R (R Z5547 u90 90) u100 100) u112 112),Z1058,Z1058⟩,⟨(R u108 Z2224 108),Z7042,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3201⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4902,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1297,(R (R Z6056 u28 28) u70 70),Z1297,Z1297⟩,⟨(R u113 Z2530 113),(R Z7211 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3439⟩,⟨⟨(R u15 Z621 15),(R Z5107 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1517,(R Z6767 u28 28),Z1517,Z1517⟩,⟨(R u113 Z2739 113),(R Z7497 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5294 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1943 38),(R Z6909 u70 70),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3012,(R Z7642 u28 28),Z3012,Z3012⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4747 u76 76) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1088,(R (R Z5613 u100 100) u112 112),Z1088,Z1088⟩,⟨Z2342,(R Z7095 u28 28),Z2342,Z2342⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z411 1),(R (R Z4942 u76 76) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1376,(R Z6412 u98 98),Z1376,Z1376⟩,⟨(R u49 Z2549 49),(R (R Z7236 u28 28) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3500⟩,⟨⟨Z688,(R (R Z5153 u100 100) u112 112),Z688,Z688⟩,⟨Z1659,(R (R Z6804 u88 88) u118 118),Z1659,Z1659⟩,⟨(R u127 Z2837 127),(R (R Z7522 u88 88) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3813⟩,⟨⟨(R Z911 u90 90),(R Z5328 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R Z6951 u70 70) u88 88),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨(R u127 Z3051 127),(R (R Z7683 u28 28) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨Z160,Z4783,Z160,Z160⟩,⟨(R u87 Z1167 87),(R Z5773 u100 100),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u38 Z2363 38),Z7127,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3266 63)⟩,⟨⟨Z472,(R (R Z5020 u76 76) u100 100),Z472,Z472⟩,⟨Z1452,(R Z6667 u118 118),Z1452,Z1452⟩,⟨(R u113 Z2632 113),Z7264,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3579⟩,⟨⟨(R Z719 u70 70),(R Z5198 u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1791,(R Z6837 u118 118),Z1791,Z1791⟩,⟨(R u104 Z2902 104),(R (R Z7562 u88 88) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3873⟩,⟨⟨Z971,Z5360,Z971,Z971⟩,⟨Z2134,(R (R Z6981 u28 28) u70 70),Z2134,Z2134⟩,⟨Z3106,(R Z7737 u98 98),Z3106,Z3106⟩,(R (R Z4384 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4828 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R Z5857 u112 112),Z1236,Z1236⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7170 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324⟩,⟨⟨(R u15 Z517 15),Z5070,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1500,(R (R Z6729 u70 70) u118 118),Z1500,Z1500⟩,⟨Z2680,(R Z7359 u98 98),Z2680,Z2680⟩,Z3642⟩,⟨⟨(R u79 Z750 79),(R Z5233 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R Z6883 u118 118),Z1911,Z1911⟩,⟨Z2966,(R Z7593 u98 98),Z2966,Z2966⟩,Z4028⟩,⟨⟨Z1005,(R Z5414 u112 112),Z1005,Z1005⟩,⟨Z2168,(R Z7006 u70 70),Z2168,Z2168⟩,⟨(R u63 Z3140 63),(R Z7785 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4476 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23842 ok23842)
