import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s29186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304193596047406) (lf 936849884811231288) (lf 57349)) (node (lf 2214830097) (lf 119860592590926) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967755) (lf 122610043519032) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905641107641) (lf 118756651794444) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 92368641532036) (lf 1080977169930895376) (lf 134148203970628) (lf 92368641532036)) (node (lf 15771984011) (lf 1117012562409160794) (lf 15771984011) (lf 15771984011)) (node (lf 1761367) (lf 1098989367538212938) (lf 1761367) (lf 1761367)) (node (lf 8658034785) (lf 1098959680724238356) (lf 8658034785) (lf 8658034785))) (node (node (lf 82209907429036952849072140) (lf 8043537106642709839900) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 66524816023607) (lf 122604942295052) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 6272640657369000624136) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 936842186350690346) (lf 3211569) (lf 3211569))) (node (node (lf 3959644179) (lf 954855486422417448) (lf 3959644179) (lf 3959644179)) (node (lf 96718788228421268019740704) (lf 860285396771553322) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990771) (lf 74773770567688) (lf 1990771) (lf 1990771)) (node (lf 3539297) (lf 114356189265968) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597579) (lf 1966275) (lf 909830483788464188) (lf 1597579)) (node (lf 1384581) (lf 136354072559706) (lf 1384581) (lf 1384581)) (node (lf 14027448465) (lf 105015977771068) (lf 14027448465) (lf 14027448465)) (node (lf 16846315739) (lf 846758097833033748) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624500363) (lf 864776894657298456) (lf 118760812642378) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 1004393985495842824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16644776150) (lf 14497079388) (lf 16644776150) (lf 16644776150)) (node (lf 3285391) (lf 1098969576328527910) (lf 3285391) (lf 3285391))) (node (node (lf 3422773267) (lf 117658213859356) (lf 3422773267) (lf 3422773267)) (node (lf 136352328261800) (lf 1098955282677751820) (lf 136352328261800) (lf 136352328261800)) (node (lf 7852564549) (lf 972870987127537672) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 1098971775352242218) (lf 3350935) (lf 3350935))) (node (node (lf 33537051025429) (lf 16107552814) (lf 33537051025429) (lf 33537051025429)) (node (lf 11953940565910645915652) (lf 93465736896554) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727597867123) (lf 945830695518486536) (lf 68727597867123) (lf 68727597867123)) (node (lf 3482023) (lf 828760194950823986) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 138554572824700) (lf 118759873019964) (lf 1105927)) (node (lf 127005875364007) (lf 1135039059975962682) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211795902611) (lf 122609640030276) (lf 118211795902611) (lf 118211795902611)) (node (lf 140754468946164) (lf 828743701471100948) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10537279629) (lf 12214255640) (lf 134148204101736) (lf 10537279629)) (node (lf 63225878437907) (lf 1004417075240370184) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725987057755) (lf 12818677864) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490065) (lf 91266444984358) (lf 3490065) (lf 3490065))) (node (node (lf 83418980732527781374738436) (lf 954848889352650780) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 945837291984273428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255283307) (lf 801715505026449416) (lf 8255283307) (lf 8255283307)) (node (lf 3227975) (lf 118759604289584) (lf 3227975) (lf 3227975))) (node (node (lf 88521223348365) (lf 1080983769014026286) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047012421) (lf 12818546736) (lf 7047012421) (lf 7047012421)) (node (lf 9298276040563618513108) (lf 6789149493632830849036) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3359103) (lf 1098976173398655026) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13745036271623) (lf 9150341744470226436112) (lf 111057922768964) (lf 13745036271623)) (node (lf 57728185999369) (lf 1080980472626577486) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734814781461) (lf 108858027245638) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105535) (lf 81370035027988) (lf 2105535) (lf 2105535))) (node (node (lf 13892722831) (lf 1116998268757737496) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 860268902083624972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 972854494452875272) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 936842186350526506) (lf 3490079) (lf 3490079))) (node (node (lf 5838921751) (lf 105564391079976) (lf 5838921751) (lf 5838921751)) (node (lf 16980091037) (lf 860290894061338662) (lf 16980091037) (lf 16980091037)) (node (lf 7449927727) (lf 846751501300236296) (lf 7449927727) (lf 7449927727)) (node (lf 3490135) (lf 14496071728) (lf 3490135) (lf 3490135))) (node (node (lf 1319063) (lf 105565599039546) (lf 1319063) (lf 1319063)) (node (lf 15772278987) (lf 122610043469874) (lf 15772278987) (lf 15772278987)) (node (lf 16577880247) (lf 972878683977482252) (lf 16577880247) (lf 16577880247)) (node (lf 107215269134360) (lf 101161244327992) (lf 107215269134360) (lf 107215269134360))))) (node (node (node (node (lf 90119) (lf 13087752250) (lf 9002956965054864048184) (lf 90119)) (node (lf 4362346521) (lf 138552290541646) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717255) (lf 122607895412792) (lf 131405532717255) (lf 131405532717255)) (node (lf 1121531563521802424) (lf 1098955282677825548) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2885787659) (lf 9298113855443775946768) (lf 972888583474593862) (lf 2885787659)) (node (lf 1548459) (lf 136355548954720) (lf 1548459) (lf 1548459)) (node (lf 135804250415315) (lf 114356189388880) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249050865) (lf 765703203097755686) (lf 17249050865) (lf 17249050865))) (node (node (lf 114908697043081) (lf 95667980976156) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953443865) (lf 945832893937762316) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990887) (lf 747672309497905160) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 93465468239914) (lf 3162419) (lf 3162419))) (node (node (lf 10537361555) (lf 9298122875837170237480) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151800) (lf 105014769516586) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7718199347) (lf 7674737322161552801800) (lf 7718199347) (lf 7718199347)) (node (lf 3342691) (lf 115455700910128) (lf 3342691) (lf 3342691)))) (node (node (node (lf 872488965) (lf 16912449603) (lf 103360267583548) (lf 872488965)) (node (lf 1368103) (lf 16644964472) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1098983325056270396) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 945837291111579668) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944059559941) (lf 1134992876326060056) (lf 1098997070428012626) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 1004400582565707784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 67626072694859) (lf 14496366687) (lf 67626072694859) (lf 67626072694859)) (node (lf 3350935) (lf 972878685722312742) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 136349911810076) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 105013292957716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 828737101985349640) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 97861098684464) (lf 3473729) (lf 3473729))) (node (node (lf 18143888187405) (lf 8043618181331607306286) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834057990151) (lf 105015306240048) (lf 47834057990151) (lf 47834057990151)) (node (lf 13724936103172250681444) (lf 118756383490056) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3309941) (lf 9002857882564526833714) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4765048839) (lf 7084252365015470014480) (lf 103361341521980) (lf 4765048839)) (node (lf 1035927981128999046) (lf 963875879816708160) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605092909203) (lf 14966030404) (lf 133605092909203) (lf 133605092909203)) (node (lf 139105000128700) (lf 846758098370002964) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10537246853) (lf 14227767320) (lf 10537246853) (lf 10537246853)) (node (lf 133603213631667) (lf 122610043125768) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 134148204068959) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293461) (lf 118758396624934) (lf 3293461) (lf 3293461))) (node (node (lf 117108525670533) (lf 9150566931048665137180) (lf 117108525670533) (lf 117108525670533)) (node (lf 68723570860061) (lf 81370236551188) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943819) (lf 801715507442368520) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 1098979471933243440) (lf 3293515) (lf 3293515))) (node (node (lf 846764701413228692) (lf 1117024660661141550) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7047012361) (lf 12818677808) (lf 7047012361) (lf 7047012361)) (node (lf 1135041812513980628) (lf 765688909446594572) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 107212047581200) (lf 7305757431078695960632) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 22541666230281) (lf 100065222246416) (lf 114356457701444) (lf 22541666230281)) (node (lf 101716168335497) (lf 131955220545614) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327672045589) (lf 108858899685446) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056383) (lf 972886381095862292) (lf 2056383) (lf 2056383))) (node (node (lf 13892706439) (lf 131955623100440) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 747674510333100044) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695248) (lf 6272559592575707807752) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3227943) (lf 1098971775351783466) (lf 3227943) (lf 3227943))) (node (node (lf 14429642887) (lf 11275075624) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 122606687125542) (lf 516155) (lf 516155)) (node (lf 16175194319) (lf 7748479262460251439112) (lf 16175194319) (lf 16175194319)) (node (lf 3490139) (lf 134148203774000) (lf 3490139) (lf 3490139))) (node (node (lf 1269911) (lf 12483035194) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 122607492759602) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150697582724241866934) (lf 9002839847275296391180) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 16107724824) (lf 7674737348549831868472) (lf 16107724824) (lf 16107724824))))) (node (node (node (node (lf 1106053) (lf 13825064995) (lf 1098997068683182136) (lf 1106053)) (node (lf 6510092321) (lf 16107864148) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125265038) (lf 103360468910140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389615723) (lf 747678906567671828) (lf 8389615723) (lf 8389615723))) (node (node (lf 5033517067) (lf 131951059795984) (lf 118760544206918) (lf 5033517067)) (node (lf 12617859212) (lf 14966128703) (lf 12617859212) (lf 12617859212)) (node (lf 135804116164807) (lf 118761350226002) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248952513) (lf 91264028901414) (lf 17248952513) (lf 17248952513))) (node (node (lf 7674566190327676371080) (lf 1080959578549895196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11511308769138242404392) (lf 122604942491660) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1990851) (lf 747672311913824264) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 891806191956049962) (lf 3424567) (lf 3424567))) (node (node (lf 12550627475) (lf 1134999473396383784) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 909820589593149482) (lf 1597507) (lf 1597507)) (node (lf 16443662515) (lf 891787500258377736) (lf 16443662515) (lf 16443662515)) (node (lf 3342697) (lf 134154915053616) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630618117) (lf 107214598307894) (lf 972886383780216892) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1080969475899523126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618214931) (lf 122608834625604) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329366109) (lf 1098959680723877908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1206980094170578948) (lf 864783491727163416) (lf 14496366684) (lf 1206980094170578948)) (node (lf 26941189333009) (lf 105012487815176) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003407855819) (lf 14967046252) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195149) (lf 846767993974652966) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 7600923335263932383260) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 1004406080929234964) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040911015) (lf 936823494652854280) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 97863514603568) (lf 3178821) (lf 3178821))) (node (node (lf 51129237020685) (lf 7600923345159537033262) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486173319) (lf 12818350128) (lf 127007486173319) (lf 127007486173319)) (node (lf 13724936103172250566740) (lf 74774039298056) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3424633) (lf 97863514751026) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13355786375) (lf 1080949682139791376) (lf 1098981670956924988) (lf 13355786375)) (node (lf 26940786663433) (lf 9298140903429819285568) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929188018558074372242) (lf 12818677828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1007727) (lf 846758099980615700) (lf 1007727) (lf 1007727))) (node (node (lf 3154255887) (lf 1966104) (lf 3154255887) (lf 3154255887)) (node (lf 133053390700723) (lf 74773770788872) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725718556701) (lf 134155384815724) (lf 68725718556701) (lf 68725718556701)) (node (lf 3473689) (lf 91266445180966) (lf 3473689) (lf 3473689))) (node (node (lf 116558232961156) (lf 1134992876326617116) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559227) (lf 81371108990996) (lf 12953559227) (lf 12953559227)) (node (lf 15772246187) (lf 7305739390291907379208) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 118759872757808) (lf 3490127) (lf 3490127))) (node (node (lf 270359) (lf 105565330604086) (lf 270359) (lf 270359)) (node (lf 7047094281) (lf 134148203995184) (lf 7047094281) (lf 7047094281)) (node (lf 8121147447) (lf 891789696731316236) (lf 8121147447) (lf 8121147447)) (node (lf 878301992559493136) (lf 846777891189915704) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 79790579942186610048679940) (lf 116557896908816) (lf 115455969345604) (lf 79790579942186610048679940)) (node (lf 58827831894059) (lf 9298140914424935563348) (lf 58827831894059) (lf 58827831894059)) (node (lf 134704470319253) (lf 936859779543466058) (lf 134704470319253) (lf 134704470319253)) (node (lf 1958111) (lf 9002947938064399990804) (lf 1958111) (lf 1958111))) (node (node (lf 26939175854089) (lf 1135026961187029016) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010591510958326464662) (lf 105012756086796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450596896) (lf 666607516205088776) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162411) (lf 7453313361573549899818) (lf 3162411) (lf 3162411))) (node (node (lf 10330320810210796666888) (lf 7084369471799921393704) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564859) (lf 122610043371558) (lf 1564859) (lf 1564859)) (node (lf 16040911055) (lf 846751503984590856) (lf 16040911055) (lf 16040911055)) (node (lf 3277149) (lf 108858631045168) (lf 3277149) (lf 3277149))) (node (node (lf 1237135) (lf 113262583201856) (lf 1237135) (lf 1237135)) (node (lf 13960298636) (lf 860290895269298232) (lf 13960298636) (lf 13960298636)) (node (lf 70926621024313) (lf 936825693676273676) (lf 70926621024313) (lf 70926621024313)) (node (lf 13087506460) (lf 891813888537444408) (lf 13087506460) (lf 13087506460))))) (node (node (node (node (lf 1138823) (lf 14631329882) (lf 101162318364728) (lf 1138823)) (node (lf 105563922071696) (lf 136353804124246) (lf 105563922071696) (lf 105563922071696)) (node (lf 5436465169) (lf 118760075132988) (lf 5436465169) (lf 5436465169)) (node (lf 16980599027) (lf 6936741465019331723284) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624254603) (lf 9298275985030361579536) (lf 108858899759174) (lf 13624254603)) (node (lf 26941189316623) (lf 666607518017028104) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798001593970114710) (lf 115455701016658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 118758396264486) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (node (lf 136902151184553) (lf 105012756578316) (lf 136902151184553) (lf 136902151184553)) (node (lf 7852597349) (lf 6789167505832317108232) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 118758665158698) (lf 3359035) (lf 3359035))) (node (node (lf 14698373275) (lf 105564793733166) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 122606955757610) (lf 680003) (lf 680003)) (node (lf 16846315699) (lf 936823495458422792) (lf 16846315699) (lf 16846315699)) (node (lf 3260781) (lf 7248609328) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1122437) (lf 1116999922857476160) (lf 936852083566051388) (lf 1122437)) (node (lf 127005338443943) (lf 1117024661198012470) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020455122562727954) (lf 114355585286212) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 114852675792889672658288700) (lf 7453313349478921994260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537246859) (lf 1116985074618007576) (lf 134154915053672) (lf 10537246859)) (node (lf 1369129474381430824) (lf 891787499385962504) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1126021967331868826) (lf 14966128732) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326221) (lf 936839987327434790) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 9298023790048298139676) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 891794096455729172) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1108016365720617126) (lf 74773770403848) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293509) (lf 101159633616944) (lf 3293509) (lf 3293509))) (node (node (lf 85837127663781805736280076) (lf 927837187193028654) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035941177349128326) (lf 111057050353712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104933028069) (lf 666609715228344332) (lf 139104933028069) (lf 139104933028069)) (node (lf 3219847) (lf 9002902918560800620594) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 7084306408210998558736) (lf 108857825738820) (lf 13355901063)) (node (lf 57727112241161) (lf 1117024661869101120) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 134148203995204) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105595) (lf 891794094777991188) (lf 2105595) (lf 2105595))) (node (node (lf 5301985295) (lf 954863182198259736) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 122604674187272) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 6789032397843495747592) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 828755793683021866) (lf 3490077) (lf 3490077))) (node (node (lf 1677910035) (lf 95668786282536) (lf 1677910035) (lf 1677910035)) (node (lf 16980091067) (lf 801731999512805414) (lf 16980091067) (lf 16980091067)) (node (lf 200119438647402) (lf 828737104401334280) (lf 200119438647402) (lf 200119438647402)) (node (lf 3293523) (lf 1098981670956531760) (lf 3293523) (lf 3293523))) (node (node (lf 188431) (lf 12214599734) (lf 188431) (lf 188431)) (node (lf 12175328513094792527882) (lf 122607492431922) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130791) (lf 9002812825677532119052) (lf 16712130791) (lf 16712130791)) (node (lf 286744) (lf 891813885987291192) (lf 286744) (lf 286744)))) (node (node (node (lf 79174032212100) (lf 16107307024) (lf 14496399428) (lf 79174032212100)) (node (lf 11745452171) (lf 1135039061720793172) (lf 11745452171) (lf 11745452171)) (node (lf 1098997070630109332) (lf 111063493050442) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2105473) (lf 118757188665364) (lf 2105473) (lf 2105473))) (node (node (lf 26940249612301) (lf 92369446043676) (lf 26940249612301) (lf 26940249612301)) (node (lf 9076653868811560468630) (lf 1004403881369075724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 666607517815701512) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 9002839863767970807850) (lf 3326251) (lf 3326251))) (node (node (lf 10330428900450345582600) (lf 7822284270745919422504) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222010417) (lf 122606687453222) (lf 35738222010417) (lf 35738222010417)) (node (lf 17181843694) (lf 936823494653018120) (lf 17181843694) (lf 17181843694)) (node (lf 3440993) (lf 111057654333488) (lf 3440993) (lf 3440993))) (node (node (lf 1826959) (lf 12885688384) (lf 1826959) (lf 1826959)) (node (lf 100948774286038799349235726) (lf 101161445654584) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905775554745) (lf 76973062258700) (lf 136905775554745) (lf 136905775554745)) (node (lf 11677319203) (lf 909828285973217336) (lf 11677319203) (lf 11677319203)))))) (node (node (node (node (node (lf 90117) (lf 12214255651) (lf 972892980581646392) (lf 90117)) (node (lf 4362346525) (lf 13825212494) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967751) (lf 122607895281720) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303956054201) (lf 118756651892748) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1138699) (lf 9150512881256066826256) (lf 7248609348) (lf 1138699)) (node (lf 102816082649227) (lf 1135026961187078234) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248672278) (lf 945870277333106768) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658034753) (lf 81371109064724) (lf 8658034753) (lf 8658034753))) (node (node (lf 82209907429036952849072136) (lf 756690505747988508) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772715033) (lf 891789698409218060) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990885) (lf 747672308155727880) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 945849385739649066) (lf 3244337) (lf 3244337))) (node (node (lf 6107127827) (lf 1080980470076440616) (lf 6107127827) (lf 6107127827)) (node (lf 106115557171361) (lf 860288695306485802) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852679251) (lf 74774039003144) (lf 7852679251) (lf 7852679251)) (node (lf 3162467) (lf 114356457701424) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1597587) (lf 16643981347) (lf 936852081955340348) (lf 1597587)) (node (lf 1876137) (lf 1966176) (lf 1876137) (lf 1876137)) (node (lf 132505178595473) (lf 122608163815484) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315707) (lf 81368424251412) (lf 16846315707) (lf 16846315707))) (node (node (lf 7453250302387237781643) (lf 981870486713761816) (lf 118761215295568) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 765686709819359240) (lf 96218744414351) (lf 96218744414351)) (node (lf 16644776148) (lf 14496292956) (lf 16644776148) (lf 16644776148)) (node (lf 3293443) (lf 801732000116785190) (lf 3293443) (lf 3293443))) (node (node (lf 5570453523) (lf 119857237147676) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 1099000914021089292) (lf 1531963) (lf 1531963)) (node (lf 2007269) (lf 765686710423339016) (lf 2007269) (lf 2007269)) (node (lf 3375425) (lf 1098971775352274986) (lf 3375425) (lf 3375425))) (node (node (lf 51129237069845) (lf 136351119769646) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 122606955888682) (lf 1630279) (lf 1630279)) (node (lf 68727597867109) (lf 9002956938666584981512) (lf 68727597867109) (lf 68727597867109)) (node (lf 3178869) (lf 9002839868166017318962) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2617319431) (lf 9663873040) (lf 118759873118268) (lf 2617319431)) (node (lf 819750800968704134) (lf 927847082797678656) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133605361361107) (lf 14496292932) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153060609606975676) (lf 828743702276407316) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537279629) (lf 12482723864) (lf 10537279629) (lf 10537279629)) (node (lf 11289920813158002606098) (lf 945830694914506760) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555816989) (lf 7248609375) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178773) (lf 91266713419814) (lf 3178773) (lf 3178773))) (node (node (lf 10182981044251920580612) (lf 1080980469271134236) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 118760074805268) (lf 1548349) (lf 1548349)) (node (lf 7315742795) (lf 7305712368694143107080) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 101161244229680) (lf 3162443) (lf 3162443))) (node (node (lf 103914654638229) (lf 131953073061934) (lf 103914654638229) (lf 103914654638229)) (node (lf 4765294601) (lf 6376095792) (lf 4765294601) (lf 4765294601)) (node (lf 1135043461982863588) (lf 747674510131773452) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3383707) (lf 1098976173398753330) (lf 3383707) (lf 3383707)))) (node (node (node (lf 22541129293831) (lf 9297915697060171284496) (lf 118761215098948) (lf 22541129293831)) (node (lf 10920940896786848227336) (lf 9298113889528636407886) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 64327135158293) (lf 122608834805830) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056439) (lf 81370840334356) (lf 2056439) (lf 2056439))) (node (node (lf 11745222795) (lf 1135012667535654936) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 666609717040283660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 630578720796672008) (lf 1827035) (lf 1827035)) (node (lf 3522847) (lf 93464662769706) (lf 3522847) (lf 3522847))) (node (node (lf 12282159251) (lf 113260972589096) (lf 12282159251) (lf 12282159251)) (node (lf 1135012671898730652) (lf 846767995786592294) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449731119) (lf 7305757404690416893960) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 6174572592) (lf 3359067) (lf 3359067))) (node (node (lf 1319055) (lf 113262180548666) (lf 1319055) (lf 1319055)) (node (lf 15772377291) (lf 122607492628530) (lf 15772377291) (lf 15772377291)) (node (lf 16577781975) (lf 828739303424589836) (lf 16577781975) (lf 16577781975)) (node (lf 113262784528408) (lf 101162049634360) (lf 113262784528408) (lf 113262784528408))))) (node (node (node (node (lf 155655) (lf 12885426211) (lf 118759604584504) (lf 155655)) (node (lf 6509830169) (lf 117661971955796) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125297862) (lf 1098983324787834936) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058410315055288) (lf 1098955282677858316) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5033271307) (lf 1080981567977472016) (lf 972891882009526342) (lf 5033271307)) (node (lf 1400973) (lf 138554572243040) (lf 1400973) (lf 1400973)) (node (lf 119311441748119) (lf 122609505992784) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249050817) (lf 801731996492890150) (lf 17249050817) (lf 17249050817))) (node (node (lf 114909770817677) (lf 7084333436405832597532) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524816023593) (lf 118760074739724) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 7748380183268449107976) (lf 1892547) (lf 1892547)) (node (lf 3309875) (lf 93465736675370) (lf 3309875) (lf 3309875))) (node (node (lf 10537361547) (lf 981877084186689576) (lf 10537361547) (lf 10537361547)) (node (lf 9445602264933595545760) (lf 93464864260138) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577896691) (lf 972886380290555912) (lf 16577896691) (lf 16577896691)) (node (lf 3178857) (lf 1098993765584617520) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 103361072889916) (lf 1409359877)) (node (lf 56628540203047) (lf 16913399932) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618231379) (lf 1099000917242314812) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298289549712696230074) (lf 118757188304916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9887580933094851559428) (lf 783718697226534936) (lf 115455700992082) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 1004403881100640264) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357961242) (lf 14967046248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 828753597075750950) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 138548935098396) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 81370236190740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449927719) (lf 846751500763267080) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 891810587452260400) (lf 3506497) (lf 3506497))) (node (node (lf 33537319477261) (lf 837765194645454894) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821735768159698950) (lf 105015708942384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13724936103172250681428) (lf 1098997065461956616) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3342709) (lf 891810587452407858) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9597689991) (lf 7822122127965194256400) (lf 1098981670956793916) (lf 9597689991)) (node (lf 1035927981531652230) (lf 1080981571198697536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605361344659) (lf 12818645060) (lf 133605361344659) (lf 133605361344659)) (node (lf 140754468896956) (lf 7305757411287486660628) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1155205) (lf 14362001432) (lf 1155205) (lf 1155205)) (node (lf 133602945163411) (lf 74773166784520) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057749) (lf 134155384815720) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326229) (lf 118758396723238) (lf 3326229) (lf 3326229))) (node (node (lf 85771907383428) (lf 9298140883638609985564) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311901) (lf 122605479362580) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943787) (lf 9002812823478508863496) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 103358656905264) (lf 3359055) (lf 3359055))) (node (node (lf 846764701413228684) (lf 1135039059170656302) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7047094341) (lf 7248535600) (lf 7047094341) (lf 7047094341)) (node (lf 1135043461982748884) (lf 828739301008605196) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 9663963152) (lf 7453331383668640809016) (lf 9663963152) (lf 9663963152)))) (node (node (node (lf 1677860873) (lf 102264245534736) (lf 118761349333060) (lf 1677860873)) (node (lf 12416524425) (lf 1117024662808625230) (lf 12416524425) (lf 12416524425)) (node (lf 64327135043605) (lf 122608834936902) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023663) (lf 891794097059708948) (lf 2023663) (lf 2023663))) (node (node (lf 13892968591) (lf 1135023662652096536) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 1004393985764278284) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600452128) (lf 666607514862911496) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309863) (lf 9002812842170206535722) (lf 3309863) (lf 3309863))) (node (node (lf 14429905047) (lf 16107503656) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 1004411579695415334) (lf 516151) (lf 516151)) (node (lf 16175194287) (lf 972880882732335112) (lf 16175194287) (lf 16175194287)) (node (lf 3539291) (lf 936857579513495600) (lf 3539291) (lf 3539291))) (node (node (lf 1269903) (lf 16107651130) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 1098976173398417458) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2039929) (lf 972880883000770572) (lf 2039929) (lf 2039929)) (node (lf 136352529055768) (lf 972886383511781432) (lf 136352529055768) (lf 136352529055768))))) (node (node (node (node (lf 1138821) (lf 13825065027) (lf 101162049830968) (lf 1138821)) (node (lf 10805813393) (lf 136353669906516) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 122608163520572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615707) (lf 747678908983590932) (lf 8389615707) (lf 8389615707))) (node (node (lf 9597722763) (lf 1134986279256850448) (lf 118760544239686) (lf 9597722763)) (node (lf 1433647) (lf 860264503768612872) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 122610043732050) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1157563659344281792) (lf 891803990382477350) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 936828446616682632) (lf 9150368772665060474908) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106115288719529) (lf 105012756545548) (lf 106115288719529) (lf 106115288719529)) (node (lf 1089999768121016514) (lf 747672312182259720) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3506487) (lf 945849386410852394) (lf 3506487) (lf 3506487))) (node (node (lf 14698111123) (lf 1135039058768003112) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 936842187357421610) (lf 565315) (lf 565315)) (node (lf 16577880275) (lf 9002902895471056437256) (lf 16577880275) (lf 16577880275)) (node (lf 3178861) (lf 6980075568) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630683653) (lf 131954483052598) (lf 891816087292264508) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 9150449851752004452406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020456222141603906) (lf 111063492804676) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329366077) (lf 6936804515414115024916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1206980094371930116) (lf 954855485616750616) (lf 14496399452) (lf 1206980094371930116)) (node (lf 35737416622097) (lf 74773166587912) (lf 35737416622097) (lf 35737416622097)) (node (lf 138003407855771) (lf 134154915668084) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244301) (lf 846767995585265702) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 8043645193033766928412) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 105013293121556) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 945830694041813000) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 97863783039024) (lf 3195205) (lf 3195205))) (node (node (lf 51131384569877) (lf 7822284274044454305838) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023044231) (lf 6375899184) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104933028083) (lf 1098953083654569992) (lf 139104933028083) (lf 139104933028083)) (node (lf 3449251) (lf 97863783186482) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 9150287701274697891856) (lf 936857579513495620) (lf 11208351879)) (node (lf 57727649128487) (lf 131954281021504) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929206032956583854226) (lf 7248535620) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 974959) (lf 846758100785922068) (lf 974959) (lf 974959))) (node (node (lf 5301739535) (lf 16643981336) (lf 5301739535) (lf 5301739535)) (node (lf 133053122240658) (lf 122604674154504) (lf 133053122240658) (lf 133053122240658)) (node (lf 12839492374438441861204) (lf 5460866824533992112136) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3490073) (lf 91266713714726) (lf 3490073) (lf 3490073))) (node (node (lf 954848892909928580) (lf 1117024659453181980) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557187741) (lf 122605479493652) (lf 106115557187741) (lf 106115557187741)) (node (lf 1126030764498567338) (lf 7453313342881852227592) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162451) (lf 103360267518000) (lf 3162451) (lf 3162451))) (node (node (lf 778273) (lf 113261912113206) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 860288695843356722) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 936825693676109836) (lf 7986798647) (lf 7986798647)) (node (lf 131954482741264) (lf 846777891995222072) (lf 131954482741264) (lf 131954482741264)))) (node (node (node (lf 92918464454791) (lf 117657408552976) (lf 1098993765584617540) (lf 92918464454791)) (node (lf 10994736874783047434250) (lf 131955623198804) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134704738771093) (lf 118760813355082) (lf 134704738771093) (lf 134704738771093)) (node (lf 1958079) (lf 972892978165727252) (lf 1958079) (lf 1958079))) (node (node (lf 44533509398543) (lf 16106913816) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653869361651925158) (lf 122604942131212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 7305577260705321746440) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 972878685990748202) (lf 3195179) (lf 3195179))) (node (node (lf 10330428900450345598996) (lf 7822239234749645635624) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564855) (lf 122606687322150) (lf 1564855) (lf 1564855)) (node (lf 16040911023) (lf 9002857859474782650376) (lf 16040911023) (lf 16040911023)) (node (lf 3318163) (lf 108858899480624) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 116561118134336) (lf 1564823) (lf 1564823)) (node (lf 1654924) (lf 1004406083345154104) (lf 1654924) (lf 1654924)) (node (lf 13872528070710259515448) (lf 118756651597836) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 11274616867) (lf 9002902921859335503928) (lf 11274616867) (lf 11274616867))))) (node (node (node (node (lf 1204359) (lf 1597536) (lf 1098979471933636664) (lf 1204359)) (node (lf 319523) (lf 138552827412566) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 122610043551804) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599019) (lf 765693305077186580) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476787339) (lf 756690501989793816) (lf 1098987168515031110) (lf 11476787339)) (node (lf 61026184060967) (lf 1004384089891045384) (lf 61026184060967) (lf 61026184060967)) (node (lf 136903762043093) (lf 122609640210514) (lf 136903762043093) (lf 136903762043093)) (node (lf 3219847) (lf 91265639514150) (lf 3219847) (lf 3219847))) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897448) (lf 76973062479884) (lf 105565532897448) (lf 105565532897448)) (node (lf 7047258181) (lf 6936741458422261956616) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 1098997067743658026) (lf 3506491) (lf 3506491))) (node (node (lf 8043618171440365453450) (lf 113261375242286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 105014769811498) (lf 1630403) (lf 1630403)) (node (lf 16309182643) (lf 936823496263729160) (lf 16309182643) (lf 16309182643)) (node (lf 3309933) (lf 134148204068912) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10000375941) (lf 131955221356622) (lf 945859282015502396) (lf 10000375941)) (node (lf 100616656707719) (lf 1135039059707527222) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020456222074355730) (lf 122609505796164) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 114852675792889672121417788) (lf 7674674278363839266836) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1155211) (lf 11677319192) (lf 134154915053676) (lf 1155211)) (node (lf 1369121227842846736) (lf 1004411577682149384) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1126021967331803290) (lf 7248535644) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3375377) (lf 945847186716393510) (lf 3375377) (lf 3375377))) (node (node (lf 15944596496403) (lf 7896134290838605381660) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150620029098) (lf 1004411578487455764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8121032745) (lf 74774038839304) (lf 8121032745) (lf 8121032745)) (node (lf 3342661) (lf 891813885987192880) (lf 3342661) (lf 3342661))) (node (node (lf 85837127663781805736230924) (lf 1080980470479093806) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575395639430) (lf 114355585286192) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104933028053) (lf 972858892767887372) (lf 139104933028053) (lf 139104933028053)) (node (lf 3391869) (lf 9002947954557074407474) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13356032135) (lf 7822176171160722800656) (lf 108858631045188) (lf 13356032135)) (node (lf 31339370061833) (lf 1135039060378615872) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045651) (lf 134155384815684) (lf 64327672045651) (lf 64327672045651)) (node (lf 2105591) (lf 936830091722784788) (lf 2105591) (lf 2105591))) (node (node (lf 9731956875) (lf 1116992771199516696) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 1098983321566609416) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 6936606350433440595976) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 846770192460939306) (lf 3522845) (lf 3522845))) (node (node (lf 1677910023) (lf 7822203205952626606120) (lf 1677910023) (lf 1677910023)) (node (lf 12953559197) (lf 1004400584578973734) (lf 12953559197) (lf 12953559197)) (node (lf 1639378441399517284) (lf 828737105206640648) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342675) (lf 108856349327408) (lf 3342675) (lf 3342675))) (node (node (lf 778263) (lf 16107618358) (lf 778263) (lf 778263)) (node (lf 12175328519691862294538) (lf 1004411580500721714) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130775) (lf 6936804511016068513804) (lf 16712130775) (lf 16712130775)) (node (lf 548888) (lf 936849882932084792) (lf 548888) (lf 548888)))) (node (node (node (lf 756683911430455428) (lf 136349106503696) (lf 134154915053636) (lf 756683911430455428)) (node (lf 15772016811) (lf 981902372954128470) (lf 15772016811) (lf 15772016811)) (node (lf 1098997070630109332) (lf 111057654505546) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8658067577) (lf 118757188763668) (lf 8658067577) (lf 8658067577))) (node (node (lf 44533509398541) (lf 7084306414808068325404) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515577) (lf 1004406080392364044) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 666607518621007880) (lf 942187) (lf 942187)) (node (lf 3359023) (lf 846770192997908522) (lf 3359023) (lf 3359023))) (node (node (lf 1269787) (lf 1080969474959999016) (lf 1269787) (lf 1269787)) (node (lf 96716463925156082222497824) (lf 1098969576328912934) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16175186128) (lf 945830694041976840) (lf 16175186128) (lf 16175186128)) (node (lf 3473761) (lf 945870276460675120) (lf 3473761) (lf 3473761))) (node (node (lf 8191210140627507527822) (lf 16107700288) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 122607895085112) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905775325369) (lf 972886380558991372) (lf 136905775325369) (lf 136905775325369)) (node (lf 11677491246) (lf 909828286778523704) (lf 11677491246) (lf 11677491246)))))) (node (node (node (node (node (lf 155653) (lf 12214362166) (lf 945857082992246840) (lf 155653)) (node (lf 6509830173) (lf 16107814990) (lf 6509830173) (lf 6509830173)) (node (lf 114912858267791) (lf 122607895380024) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153058410315284696) (lf 76972794019852) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1006739467) (lf 954842292282884112) (lf 134148204068932) (lf 1006739467)) (node (lf 129205167022219) (lf 1135039062123446362) (lf 129205167022219) (lf 129205167022219)) (node (lf 12618104422856248573974) (lf 118761215221840) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8657838145) (lf 1098959680724336660) (lf 8657838145) (lf 8657838145))) (node (node (lf 114908697059469) (lf 1080956280014962716) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279136297) (lf 1004411577950584844) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 6789149491433807593480) (lf 1876163) (lf 1876163)) (node (lf 3309873) (lf 118758664863786) (lf 3309873) (lf 3309873))) (node (node (lf 6107127819) (lf 9298113868637915480104) (lf 6107127819) (lf 6107127819)) (node (lf 141300197728441) (lf 860290894329774122) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852679219) (lf 1098953083654275080) (lf 7852679219) (lf 7852679219)) (node (lf 3228003) (lf 1098992666072973360) (lf 3228003) (lf 3228003)))) (node (node (node (lf 873778601320824964) (lf 16643981379) (lf 945859281344299068) (lf 873778601320824964)) (node (lf 1876101) (lf 16643981408) (lf 1876101) (lf 1876101)) (node (lf 16174948497) (lf 105015977803836) (lf 16174948497) (lf 16174948497)) (node (lf 16846250203) (lf 891794094777827348) (lf 16846250203) (lf 16846250203))) (node (node (lf 1155085) (lf 85768349646872) (lf 114356189364304) (lf 1155085)) (node (lf 131403384971431) (lf 105012487651336) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 14967046236) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 9002812839971183280166) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 10469769244) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 1004393986301149204) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 765686710691774472) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 828760191729549360) (lf 3408193) (lf 3408193))) (node (node (lf 33537051025421) (lf 138550143057966) (lf 33537051025421) (lf 33537051025421)) (node (lf 5839118407) (lf 1098983323848310826) (lf 5839118407) (lf 5839118407)) (node (lf 68727597867093) (lf 118756383358984) (lf 68727597867093) (lf 68727597867093)) (node (lf 3228021) (lf 972880885550907442) (lf 3228021) (lf 3228021)))) (node (node (node (lf 4764803079) (lf 6198808649475800924176) (lf 118759873151036) (lf 4764803079)) (node (lf 1035927981531660455) (lf 1080977173152120896) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 133605361377491) (lf 14967046212) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153060609606975676) (lf 828743702544842772) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1187981) (lf 12885426200) (lf 1187981) (lf 1187981)) (node (lf 11289920815357025861650) (lf 118760074706952) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605909) (lf 14966161512) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227925) (lf 1098969576328691750) (lf 3227925) (lf 3227925))) (node (node (lf 10182981046450943836164) (lf 9298113862040845713436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 118757188689940) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742763) (lf 7748434226463977652232) (lf 7315742763) (lf 7315742763)) (node (lf 3195211) (lf 101162049536048) (lf 3195211) (lf 3195211))) (node (node (lf 6936696433977169445004) (lf 1116988373153349678) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7047094343) (lf 14966030384) (lf 7047094343) (lf 7047094343)) (node (lf 1135043461982863572) (lf 747674510937079820) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3506559) (lf 1098976173398786098) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13745036271621) (lf 95667175669776) (lf 114355383959620) (lf 13745036271621)) (node (lf 12416524455) (lf 963883576398102606) (lf 12416524455) (lf 12416524455)) (node (lf 64327672045637) (lf 108864469794886) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056431) (lf 81371108769812) (lf 2056431) (lf 2056431))) (node (node (lf 13892706443) (lf 131955220398104) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 1004384090159480844) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 630578721601978376) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 93465468076074) (lf 3162407) (lf 3162407))) (node (node (lf 14429642899) (lf 116559507521576) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 1004406082137194534) (lf 1564735) (lf 1564735)) (node (lf 16175194347) (lf 7453331357280361742344) (lf 16175194347) (lf 16175194347)) (node (lf 3391835) (lf 6979878960) (lf 3391835) (lf 3391835))) (node (node (lf 1564833) (lf 117660227125306) (lf 1564833) (lf 1564833)) (node (lf 14698504331) (lf 105015306682418) (lf 14698504331) (lf 14698504331)) (node (lf 16577781943) (lf 828739304229896204) (lf 16577781943) (lf 16577781943)) (node (lf 117660831105048) (lf 101162318069816) (lf 117660831105048) (lf 117660831105048))))) (node (node (node (node (lf 155659) (lf 12885450816) (lf 118759604682808) (lf 155659)) (node (lf 4362346513) (lf 119860995244116) (lf 4362346513) (lf 4362346513)) (node (lf 8191291231262545068174) (lf 1098979471933562936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153058410180837560) (lf 747678905225494548) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 2885804043) (lf 981863890047156240) (lf 936857581124190278) (lf 2885804043)) (node (lf 12684976269) (lf 1135043453861691488) (lf 12684976269) (lf 12684976269)) (node (lf 135804250415303) (lf 114356457824336) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018097) (lf 828753594659766310) (lf 17249018097) (lf 17249018097))) (node (node (lf 114909770817673) (lf 7895990175650529263644) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524816023577) (lf 118756651819020) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 972868788104249352) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 1098971775351947306) (lf 3326259) (lf 3326259))) (node (node (lf 12550643867) (lf 9298140890235679752232) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231151776) (lf 122606955561002) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846332147) (lf 891787499184635912) (lf 16846332147) (lf 16846332147)) (node (lf 3211625) (lf 14496268336) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630585349) (lf 878307492667850806) (lf 103361341325372) (lf 4630585349)) (node (lf 56628540137479) (lf 138555109113976) (lf 56628540137479) (lf 56628540137479)) (node (lf 63228026200147) (lf 108864469516356) (lf 63228026200147) (lf 63228026200147)) (node (lf 2072701) (lf 81370034864148) (lf 2072701) (lf 2072701))) (node (node (lf 1206973497100812292) (lf 11274616856) (lf 1098993765584699474) (lf 1206973497100812292)) (node (lf 1071961176664227982) (lf 860290892048072712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357895706) (lf 14497079404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 828753597881057318) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 1080963976596471836) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 122605479002132) (lf 103916399648939) (lf 103916399648939)) (node (lf 6912794663) (lf 74771354484744) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 936846584397054000) (lf 3522881) (lf 3522881))) (node (node (lf 51129505521677) (lf 1080966176827719726) (lf 51129505521677) (lf 51129505521677)) (node (lf 127008023109831) (lf 105015977410608) (lf 127008023109831) (lf 127008023109831)) (node (lf 13724918087124272316500) (lf 74773770764296) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3252619) (lf 945853783786160178) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 8043483056850111528976) (lf 103361341620284) (lf 10134560903)) (node (lf 1384489) (lf 981890278326222912) (lf 1384489) (lf 1384489)) (node (lf 8929206034056162730178) (lf 6980100164) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1056863) (lf 7453331363877431509012) (lf 1056863) (lf 1056863))) (node (node (lf 1286285) (lf 14630469656) (lf 1286285) (lf 1286285)) (node (lf 133603213598867) (lf 122604674056200) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555767837) (lf 134153237332076) (lf 53332555767837) (lf 53332555767837)) (node (lf 3375385) (lf 118758396756006) (lf 3375385) (lf 3375385))) (node (node (lf 954848892909928580) (lf 131951865102364) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1423205656064114716) (lf 81370840555540) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16846250187) (lf 6936804508817045258248) (lf 16846250187) (lf 16846250187)) (node (lf 3440975) (lf 936852081955274800) (lf 3440975) (lf 3440975))) (node (node (lf 846763051944411276) (lf 9298276001523035996206) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5436383241) (lf 14966161456) (lf 5436383241) (lf 5436383241)) (node (lf 8121147495) (lf 846753699786522636) (lf 8121147495) (lf 8121147495)) (node (lf 9664225296) (lf 7748479288848530505784) (lf 9664225296) (lf 9664225296)))) (node (node (node (lf 2751602697) (lf 105562780467216) (lf 115454895603780) (lf 2751602697)) (node (lf 101166412513416) (lf 1135039061318139982) (lf 101166412513416) (lf 101166412513416)) (node (lf 134704738771155) (lf 1098987168514957382) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023647) (lf 9002902902068126203924) (lf 2023647) (lf 2023647))) (node (node (lf 7600842263877932630150) (lf 119853210615832) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 860280996711710732) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 6789068426640514777096) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326247) (lf 6936804527508742930474) (lf 3326247) (lf 3326247))) (node (node (lf 963870385950048390) (lf 136350717116456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516143) (lf 909818390569893926) (lf 516143) (lf 516143)) (node (lf 16040943823) (lf 846751502910849032) (lf 16040943823) (lf 16040943823)) (node (lf 3178845) (lf 118760543928368) (lf 3178845) (lf 3178845))) (node (node (lf 1564827) (lf 136351925076026) (lf 1564827) (lf 1564827)) (node (lf 14027415693) (lf 1098976173398679602) (lf 14027415693) (lf 14027415693)) (node (lf 70926621122665) (lf 846753702739410956) (lf 70926621122665) (lf 70926621122665)) (node (lf 10469269532) (lf 891813887463702584) (lf 10469269532) (lf 10469269532))))) (node (node (node (node (lf 1204357) (lf 13826023502) (lf 101162318266424) (lf 1204357)) (node (lf 12953329821) (lf 138552693194836) (lf 12953329821) (lf 12953329821)) (node (lf 1712209) (lf 1004411581171810364) (lf 1712209) (lf 1712209)) (node (lf 8389615675) (lf 9002758786880050085908) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403029131) (lf 1117024658647875600) (lf 108858631225414) (lf 10403029131)) (node (lf 26941189349415) (lf 630578720997998600) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061571222) (lf 115455097012306) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 936839987327270950) (lf 3162371) (lf 3162371))) (node (node (lf 936836693155233932) (lf 9297942725255005323292) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 136902151184567) (lf 76972794044428) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 9002758780282980319240) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 945849387216158762) (lf 3522871) (lf 3522871))) (node (node (lf 12550627467) (lf 100067235512366) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 945860936517435434) (lf 581699) (lf 581699)) (node (lf 16577880243) (lf 909801898499457032) (lf 16577880243) (lf 16577880243)) (node (lf 3195245) (lf 7248511024) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9463472261) (lf 1116999922186387510) (lf 909830484996472892) (lf 9463472261)) (node (lf 100617059377319) (lf 954863183003811894) (lf 100617059377319) (lf 100617059377319)) (node (lf 102157552558725185994768402) (lf 111057050353732) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329235005) (lf 828743699860488212) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86321394720907) (lf 981877083783626776) (lf 134154915053660) (lf 86321394720907)) (node (lf 35737416572945) (lf 122604673859592) (lf 35737416572945) (lf 35737416572945)) (node (lf 1126021967331868874) (lf 134155385634932) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260685) (lf 846767996390572070) (lf 3260685) (lf 3260685))) (node (node (lf 14161436819) (lf 864776896805077020) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 81370236354580) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 118756382998536) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 1098976173398310960) (lf 3227973) (lf 3227973))) (node (node (lf 51131384569869) (lf 864786792409727022) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 14965833776) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905641320661) (lf 666609713886167052) (lf 136905641320661) (lf 136905641320661)) (node (lf 3506553) (lf 1098976173398458418) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13355835527) (lf 9297861653864642740240) (lf 945864778902454340) (lf 13355835527)) (node (lf 31338833174537) (lf 1116998268757999680) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056095482002) (lf 14966161476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 974943) (lf 846758101054357524) (lf 974943) (lf 974943))) (node (node (lf 5301723147) (lf 16912449560) (lf 5301723147) (lf 5301723147)) (node (lf 133053390676114) (lf 105012488142856) (lf 133053390676114) (lf 133053390676114)) (node (lf 12839492372788973043740) (lf 6124949611188743929864) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326235) (lf 1098969576328986662) (lf 3326235) (lf 3326235))) (node (node (lf 116558702747780) (lf 1135039057962696732) (lf 116558702747780) (lf 116558702747780)) (node (lf 139101174472891) (lf 765703202493775910) (lf 139101174472891) (lf 139101174472891)) (node (lf 1639378441399517284) (lf 7748461248061741924360) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227987) (lf 103361072824368) (lf 3227987) (lf 3227987))) (node (node (lf 221207) (lf 116560447045686) (lf 221207) (lf 221207)) (node (lf 12175328519692063694914) (lf 1004406082942500914) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986667575) (lf 76971988353036) (lf 7986667575) (lf 7986667575)) (node (lf 107212852920344) (lf 846777892263657528) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 92918464454789) (lf 119856431841296) (lf 14496268356) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 1117009263874277460) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134154915848402) (lf 118760812568650) (lf 134154915848402) (lf 134154915848402)) (node (lf 1827007) (lf 945837291782946836) (lf 1827007) (lf 1827007))) (node (node (lf 18143082815497) (lf 138546787385368) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925142) (lf 1004400582834143244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 7674512142180183867400) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 828755796099006506) (lf 3244331) (lf 3244331))) (node (node (lf 10330428896601853558792) (lf 9150404808059149271080) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564847) (lf 91266445205542) (lf 1564847) (lf 1564847)) (node (lf 16040714415) (lf 891787497708224520) (lf 16040714415) (lf 16040714415)) (node (lf 3375457) (lf 1098987168514752560) (lf 3375457) (lf 3375457))) (node (node (lf 1826967) (lf 117660629778496) (lf 1826967) (lf 1826967)) (node (lf 1704076) (lf 101159633674296) (lf 1704076) (lf 1704076)) (node (lf 13872528070710259417144) (lf 76971988516876) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 11274838056) (lf 7748542339243313807416) (lf 11274838056) (lf 11274838056))))) (node (node (node (node (lf 1597575) (lf 1966115) (lf 1098979471933669432) (lf 1597575)) (node (lf 352291) (lf 14630518874) (lf 352291) (lf 352291)) (node (lf 6510223377) (lf 122608163717180) (lf 6510223377) (lf 6510223377)) (node (lf 16980599003) (lf 9002776801278559600660) (lf 16980599003) (lf 16980599003))) (node (node (lf 11476885643) (lf 783712100156669976) (lf 1098987168515063878) (lf 11476885643)) (node (lf 25841409253391) (lf 860278797419986952) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564376788) (lf 115455969452114) (lf 14564376788) (lf 14564376788)) (node (lf 3227907) (lf 91266444820518) (lf 3227907) (lf 3227907))) (node (node (lf 3422724115) (lf 113260167282716) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261814) (lf 122604942622732) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852630117) (lf 765686708007419912) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 93465468436522) (lf 3522875) (lf 3522875))) (node (node (lf 1286173) (lf 116559910174766) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 122606955855914) (lf 1663171) (lf 1663171)) (node (lf 9224480056519836713138) (lf 972892977360420872) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342701) (lf 134148204101680) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1155205) (lf 981902379597906006) (lf 945859282820808764) (lf 1155205)) (node (lf 127005875314855) (lf 9298140900131284402234) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410953392339) (lf 115461539381316) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067245757) (lf 7748461254658811691028) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86321394720901) (lf 927837185984806936) (lf 7248609372) (lf 86321394720901)) (node (lf 1369129474381381648) (lf 909801897895477256) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 9224371956382669815962) (lf 14966161500) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440913) (lf 118758396428326) (lf 3440913) (lf 3440913))) (node (node (lf 15944596496389) (lf 9150512887853136592924) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150620029082) (lf 909808494965243924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196222757368004648) (lf 1098953083654111240) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162439) (lf 936849882931986480) (lf 3162439) (lf 3162439))) (node (node (lf 86322065875085) (lf 1080981569990737966) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 115461539381296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905641205973) (lf 666609717644263436) (lf 136905641205973) (lf 136905641205973)) (node (lf 3416479) (lf 945853785262669874) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7305658333200028598407) (lf 8043537100045640073232) (lf 108858899480644) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 9298276011418640646208) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132995624981) (lf 1004418178912763974) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105583) (lf 945837291111743508) (lf 2105583) (lf 2105583))) (node (node (lf 9731956871) (lf 105559559241752) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 1098953083654496264) (lf 31339772698647) (lf 31339772698647)) (node (lf 778331) (lf 630578719186059272) (lf 778331) (lf 778331)) (node (lf 3359007) (lf 93463052156970) (lf 3359007) (lf 3359007))) (node (node (lf 3691192343) (lf 100066832859176) (lf 3691192343) (lf 3691192343)) (node (lf 16980123837) (lf 860288695038050342) (lf 16980123837) (lf 16980123837)) (node (lf 200119438647396) (lf 828737105475076104) (lf 200119438647396) (lf 200119438647396)) (node (lf 3359063) (lf 114354578554928) (lf 3359063) (lf 3359063))) (node (node (lf 86441664369572614215221262) (lf 136351656640566) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 1004418177570586674) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 828739301813977100) (lf 16712130743) (lf 16712130743)) (node (lf 1597464) (lf 945857082321043512) (lf 1597464) (lf 1597464)))) (node (node (node (lf 92368171745412) (lf 138548129792016) (lf 6980075588) (lf 92368171745412)) (node (lf 12550758539) (lf 1135039061855010902) (lf 12550758539) (lf 12550758539)) (node (lf 134154714497172) (lf 122609103339594) (lf 134154714497172) (lf 134154714497172)) (node (lf 8658067553) (lf 1098997066267262996) (lf 8658067553) (lf 8658067553))) (node (node (lf 44533509398537) (lf 7822176177757792567324) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558569) (lf 105012756250636) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 666607518889443336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506479) (lf 846770195413827626) (lf 3506479) (lf 3506479))) (node (node (lf 3959660571) (lf 9150449844055423057960) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 1099000915765919782) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140753663541456) (lf 118756383162376) (lf 140753663541456) (lf 140753663541456)) (node (lf 3490145) (lf 118761215098928) (lf 3490145) (lf 3490145))) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 1004411580903374904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303956283609) (lf 891789699013197836) (lf 141303956283609) (lf 141303956283609)) (node (lf 13087653934) (lf 972891881070002232) (lf 13087653934) (lf 13087653934)))))) (node (node (node (node (node (lf 286725) (lf 13087719478) (lf 945857083797553208) (lf 286725)) (node (lf 2214797329) (lf 136353267253326) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967695) (lf 105015709368376) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153058410315284664) (lf 76973062553612) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1812045835) (lf 1080980468465827856) (lf 134148204101700) (lf 1812045835)) (node (lf 1053944579064422538) (lf 9298276025712291807322) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 119311441748167) (lf 114355585384528) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249050873) (lf 765703199339659302) (lf 17249050873) (lf 17249050873))) (node (node (lf 114908697059465) (lf 9297915703657241051164) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136281) (lf 936825694683004940) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 6936723444023752441864) (lf 1925351) (lf 1925351)) (node (lf 3326257) (lf 93464662933546) (lf 3326257) (lf 3326257))) (node (node (lf 85232590957988797898440714) (lf 963862685677174824) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 869299194305118368) (lf 1004406082405629994) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8255332403) (lf 7453376393276635529224) (lf 8255332403) (lf 8255332403)) (node (lf 3309923) (lf 115454895603760) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1089541) (lf 16644595832) (lf 118759872823356) (lf 1089541)) (node (lf 15302197380) (lf 16912449632) (lf 15302197380) (lf 15302197380)) (node (lf 131955422773392) (lf 122608163848252) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846250171) (lf 936830091722620948) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944059559947) (lf 131951864545304) (lf 118761349513298) (lf 15944059559947)) (node (lf 855780147877691534) (lf 74773166424072) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398278219) (lf 14497079400) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326211) (lf 828753595465138214) (lf 3326211) (lf 3326211))) (node (node (lf 10403094675) (lf 16107405340) (lf 10403094675) (lf 10403094675)) (node (lf 33539064422427) (lf 860280997248581652) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047274567) (lf 801715503818473480) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 846774590507466800) (lf 3440961) (lf 3440961))) (node (node (lf 51129237069837) (lf 1080963977804431406) (lf 51129237069837) (lf 51129237069837)) (node (lf 6912860231) (lf 1098971775352168490) (lf 6912860231) (lf 6912860231)) (node (lf 112434676557187077582389332) (lf 118756383457288) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3277173) (lf 846774593460338738) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2617368583) (lf 85771570872336) (lf 103361073086524) (lf 2617368583)) (node (lf 1035923583082487942) (lf 1080980471687053376) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410953375891) (lf 6376095812) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754468946108) (lf 9002839851673342902292) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10537246853) (lf 13825064984) (lf 10537246853) (lf 10537246853)) (node (lf 102816619585683) (lf 118756383383560) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398294557) (lf 134153237332072) (lf 51133398294557) (lf 51133398294557)) (node (lf 3277077) (lf 945847188192903206) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670547) (lf 981870487116922908) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723839311931) (lf 122610043224084) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 972875385174114312) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 101162317971504) (lf 3244363) (lf 3244363))) (node (node (lf 720662262378037388) (lf 1135002771931267118) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5436399625) (lf 12818645040) (lf 5436399625) (lf 5436399625)) (node (lf 1117027414004498644) (lf 765688908641288204) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 1597475) (lf 846777889579302968) (lf 1597475) (lf 1597475)))) (node (node (node (lf 1677795333) (lf 7822203192758487072784) (lf 114356189265988) (lf 1677795333)) (node (lf 11342766217) (lf 981897974907617358) (lf 11342766217) (lf 11342766217)) (node (lf 51132995510293) (lf 122608834904134) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056415) (lf 1098959680724041748) (lf 2056415) (lf 2056415))) (node (node (lf 11745222791) (lf 116554675683352) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 860278797688422412) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 6124985639985762959368) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 93465736511530) (lf 3211559) (lf 3211559))) (node (node (lf 12282159239) (lf 117659019165736) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 91265841004582) (lf 532543) (lf 532543)) (node (lf 16175194343) (lf 7674692286165279014920) (lf 16175194343) (lf 16175194343)) (node (lf 3440987) (lf 7248314416) (lf 3440987) (lf 3440987))) (node (node (lf 1826977) (lf 119859250413626) (lf 1826977) (lf 1826977)) (node (lf 15772246155) (lf 122607492726834) (lf 15772246155) (lf 15772246155)) (node (lf 16577650871) (lf 828739304498331660) (lf 16577650871) (lf 16577650871)) (node (lf 119859854393368) (lf 1098979471933341752) (lf 119859854393368) (lf 119859854393368))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087801408) (lf 118759604715576) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 14227865684) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297806) (lf 105015977476156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056315) (lf 6936723450620822208532) (lf 2056315) (lf 2056315))) (node (node (lf 5033385995) (lf 9298140877041540218896) (lf 118760544108614) (lf 5033385995)) (node (lf 1548429) (lf 14497079391) (lf 1548429) (lf 1548429)) (node (lf 119311441649815) (lf 1098992666073096272) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018049) (lf 846767993437683750) (lf 17249018049) (lf 17249018049))) (node (node (lf 720655664502898824) (lf 783712103512260636) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279021593) (lf 76972190040076) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925315) (lf 747672311108517896) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 891806191687614506) (lf 3359031) (lf 3359031))) (node (node (lf 14698127515) (lf 131952670408744) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 1004411579963850794) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443662547) (lf 891787499989942280) (lf 16443662547) (lf 16443662547)) (node (lf 3228009) (lf 14496366640) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1409392645) (lf 927848737836482614) (lf 1098981670956597308) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 7822284278442500816950) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 50033483997203) (lf 108858027065412) (lf 50033483997203) (lf 50033483997203)) (node (lf 70926889558125) (lf 81370840170516) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1206980094371930122) (lf 819747494782369816) (lf 1098993765584797778) (lf 1206980094371930122)) (node (lf 35737416622121) (lf 846751503112175624) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825607806998102042) (lf 14496399455) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 9002839861568947552294) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 9297996768450533867548) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 860290892853379092) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911047) (lf 891787497708060680) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 97862709297200) (lf 3547567) (lf 3547567))) (node (node (lf 33537050976269) (lf 9297996778346138517550) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151111) (lf 122608163455024) (lf 118211393151111) (lf 118211393151111)) (node (lf 13724936101522781798484) (lf 1098953083654471688) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3375481) (lf 118759201734706) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11208302727) (lf 702640713149677584) (lf 1098981670956892220) (lf 11208302727)) (node (lf 31339370061863) (lf 1080983770221985856) (lf 31339370061863) (lf 31339370061863)) (node (lf 8043744303020015894674) (lf 14966128708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007735) (lf 972880883537641492) (lf 1007735) (lf 1007735))) (node (node (lf 1140973575) (lf 786456) (lf 1140973575) (lf 1140973575)) (node (lf 102266796662930) (lf 105012488110088) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725987057693) (lf 134148204101727) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424537) (lf 1098997067475222566) (lf 3424537) (lf 3424537))) (node (node (lf 116558702747794) (lf 1116978477548699676) (lf 116558702747794) (lf 116558702747794)) (node (lf 1423205656265465884) (lf 122605479460884) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16846250155) (lf 828737102790721544) (lf 16846250155) (lf 16846250155)) (node (lf 3457359) (lf 945859281344233520) (lf 3457359) (lf 3457359))) (node (node (lf 846764701413179532) (lf 102266795671606) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7046995977) (lf 134153237332016) (lf 7046995977) (lf 7046995977)) (node (lf 8121147479) (lf 76970377740300) (lf 8121147479) (lf 8121147479)) (node (lf 13087408144) (lf 972880885953560632) (lf 13087408144) (lf 13087408144)))) (node (node (node (lf 2751668233) (lf 113259361976336) (lf 115455700910148) (lf 2751668233)) (node (lf 1400875) (lf 981901273442500692) (lf 1400875) (lf 1400875)) (node (lf 119311307530389) (lf 1099000917913403462) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023615) (lf 936830093333495828) (lf 2023615) (lf 2023615))) (node (node (lf 1187857) (lf 131956025802776) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 1004396184787566604) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095471648) (lf 6936642379230459625480) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424553) (lf 828755794488393770) (lf 3424553) (lf 3424553))) (node (node (lf 31337759285257) (lf 138549740404776) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 936839988334166054) (lf 1581247) (lf 1581247)) (node (lf 16040943791) (lf 846751503716155400) (lf 16040943791) (lf 16040943791)) (node (lf 3244381) (lf 108857825738800) (lf 3244381) (lf 3244381))) (node (node (lf 1826971) (lf 138550948364346) (lf 1826971) (lf 1826971)) (node (lf 1704138) (lf 1099000916571226162) (lf 1704138) (lf 1704138)) (node (lf 66528306077753) (lf 891789696731480076) (lf 66528306077753) (lf 66528306077753)) (node (lf 10469531676) (lf 891813888269008952) (lf 10469531676) (lf 10469531676))))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1098979471933538360) (lf 1597573)) (node (lf 12953329809) (lf 14362083414) (lf 12953329809) (lf 12953329809)) (node (lf 6510223439) (lf 945860937725395004) (lf 6510223439) (lf 6510223439)) (node (lf 8255332411) (lf 765693303735009300) (lf 8255332411) (lf 8255332411))) (node (node (lf 11476770955) (lf 1135039057157390352) (lf 108858899660870) (lf 11476770955)) (node (lf 61026184060971) (lf 1004379691844468744) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798002144061472918) (lf 122609640112210) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 945847186716229670) (lf 3187075) (lf 3187075))) (node (node (lf 936836693155217544) (lf 100066027552796) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 136901614297257) (lf 122604942589964) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315726437) (lf 765686706665242632) (lf 7315726437) (lf 7315726437)) (node (lf 3309881) (lf 118758665060394) (lf 3309881) (lf 3309881))) (node (node (lf 14698111115) (lf 102266258800686) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 118760074985514) (lf 614467) (lf 614467)) (node (lf 16846315731) (lf 972891877848776712) (lf 16846315731) (lf 16846315731)) (node (lf 3244397) (lf 134148203970608) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10000343173) (lf 107215269396544) (lf 909830485801779260) (lf 10000343173)) (node (lf 96218610196615) (lf 131953609932854) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438002440724053245970) (lf 122609103093828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68726792364093) (lf 7305739396888977145876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731940491) (lf 92365419511832) (lf 14496399464) (lf 9731940491)) (node (lf 11215908654132681310224) (lf 891817738707189768) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 999919527894007962) (lf 6980100188) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293453) (lf 891803990382641190) (lf 3293453) (lf 3293453))) (node (node (lf 7748434236364146507923) (lf 1080969474154692636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 122605479165972) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 74772965097480) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 846777889042399280) (lf 3260741) (lf 3260741))) (node (node (lf 85837127663781805736280084) (lf 1080969475362652206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 963883583311200390) (lf 108864469516336) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104664576213) (lf 6789068428839538032652) (lf 139104664576213) (lf 139104664576213)) (node (lf 3187075) (lf 891810589734125618) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 92368640737296) (lf 118760543928388) (lf 11208417415)) (node (lf 57728185999399) (lf 1135012667535917120) (lf 57728185999399) (lf 57728185999399)) (node (lf 1744981) (lf 134153237332036) (lf 1744981) (lf 1744981)) (node (lf 115457138689183988937637950) (lf 9002857866071852417044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301723143) (lf 864791188308672536) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376620322962) (lf 74774039224328) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12839492374438441811996) (lf 630578717843881992) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3391773) (lf 1098969576329019430) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 9298275991627431346204) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 105014500917286) (lf 12685107357) (lf 12685107357)) (node (lf 200118431989860) (lf 972878683709046792) (lf 200118431989860) (lf 200118431989860)) (node (lf 3277139) (lf 103361341259824) (lf 3277139) (lf 3277139))) (node (node (lf 221199) (lf 117659958689846) (lf 221199) (lf 221199)) (node (lf 12175256455500754599946) (lf 105015306387506) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130803) (lf 76972793659404) (lf 16712130803) (lf 16712130803)) (node (lf 107213658325016) (lf 9002857885863061717048) (lf 107213658325016) (lf 107213658325016)))) (node (node (node (lf 756683911430455428) (lf 9664462864) (lf 14496366660) (lf 756683911430455428)) (node (lf 12550791339) (lf 1135023662652194900) (lf 12550791339) (lf 12550791339)) (node (lf 118761551708308) (lf 111057050501194) (lf 118761551708308) (lf 118761551708308)) (node (lf 9445859000902036996286) (lf 9002956945263654748180) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 26939175837705) (lf 138554572242968) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 860288693293219852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 972858892499451912) (lf 942181) (lf 942181)) (node (lf 3309867) (lf 828755796904312874) (lf 3309867) (lf 3309867))) (node (node (lf 10330428900450345598984) (lf 7084387486198430908456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581121) (lf 91266713640998) (lf 1581121) (lf 1581121)) (node (lf 8855513644349823500462) (lf 909801896486141960) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408225) (lf 111056849027120) (lf 3408225) (lf 3408225))) (node (node (lf 1564815) (lf 119859653066816) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 105015709040696) (lf 1695823) (lf 1695823)) (node (lf 136905775554777) (lf 76972793823244) (lf 136905775554777) (lf 136905775554777)) (node (lf 13087604776) (lf 972888582535069752) (lf 13087604776) (lf 13087604776))))) (node (node (node (node (lf 1204363) (lf 1966147) (lf 891816085010546748) (lf 1204363)) (node (lf 417827) (lf 16107913306) (lf 417827) (lf 417827)) (node (lf 16174948559) (lf 103361072848956) (lf 16174948559) (lf 16174948559)) (node (lf 16980598971) (lf 828743699055116308) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624369291) (lf 10469212184) (lf 118760812544074) (lf 13624369291)) (node (lf 91276186993368266130636814) (lf 747672311309844488) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 136354006221012) (lf 1099000918718709842) (lf 136354006221012) (lf 136354006221012)) (node (lf 3252619) (lf 91266713255974) (lf 3252619) (lf 3252619))) (node (node (lf 5570207763) (lf 116558702215196) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475176) (lf 1098983321835044876) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315693637) (lf 7305676339897124077576) (lf 7315693637) (lf 7315693637)) (node (lf 3326269) (lf 93465736970282) (lf 3326269) (lf 3326269))) (node (node (lf 15944730714125) (lf 11677728814) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 105014769844266) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 945830694713180168) (lf 2007157) (lf 2007157)) (node (lf 3285391) (lf 972878686527619122) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1220741) (lf 16107724896) (lf 9002956967253887303740) (lf 1220741)) (node (lf 100617059360903) (lf 1135009369001033786) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092925651) (lf 115455096930372) (lf 133605092925651) (lf 133605092925651)) (node (lf 141304224719037) (lf 972878684514353172) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9731940485) (lf 1135002771930857496) (lf 134148204068956) (lf 9731940485)) (node (lf 1466419) (lf 936823495659749384) (lf 1466419) (lf 1466419)) (node (lf 53332555817045) (lf 134155384815708) (lf 53332555817045) (lf 53332555817045)) (node (lf 3457297) (lf 91265639677990) (lf 3457297) (lf 3457297))) (node (node (lf 46731190542357) (lf 8043735265026314502172) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 936830092729516052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925227) (lf 6936777487219280986120) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 945857082320945200) (lf 3211591) (lf 3211591))) (node (node (lf 103914386186389) (lf 981880382721572910) (lf 103914386186389) (lf 103914386186389)) (node (lf 5436399685) (lf 14497079344) (lf 5436399685) (lf 5436399685)) (node (lf 139104664461525) (lf 747674507178983436) (lf 139104664461525) (lf 139104664461525)) (node (lf 3506557) (lf 118759202029618) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122313) (lf 756683908678221840) (lf 1098987168514752580) (lf 1122313)) (node (lf 57727649128457) (lf 954876377143345230) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158341) (lf 122610043633734) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105567) (lf 118757188468756) (lf 2105567) (lf 2105567))) (node (node (lf 11745239183) (lf 131954280759320) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508519) (lf 1099000913752653832) (lf 65424767508519) (lf 65424767508519)) (node (lf 778327) (lf 7305541231908302716936) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 891806189405732906) (lf 3440927) (lf 3440927))) (node (node (lf 5838675991) (lf 102265856147496) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472861) (lf 1004403883113906214) (lf 139101174472861) (lf 139101174472861)) (node (lf 1957999) (lf 9002839845076273135624) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 115454224400432) (lf 3424599) (lf 3424599))) (node (node (lf 1319067) (lf 138550679928886) (lf 1319067) (lf 1319067)) (node (lf 14698537163) (lf 118760075051058) (lf 14698537163) (lf 14698537163)) (node (lf 16577880279) (lf 7305739392490930634764) (lf 16577880279) (lf 16577880279)) (node (lf 107214597963800) (lf 118759604387896) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 92368641532038) (lf 7822284257551779889168) (lf 7248511044) (lf 92368641532038)) (node (lf 15772115115) (lf 131956025851994) (lf 15772115115) (lf 15772115115)) (node (lf 134154915848340) (lf 111057922941002) (lf 134154915848340) (lf 134154915848340)) (node (lf 8658067521) (lf 81370840530964) (lf 8658067521) (lf 8658067521))) (node (node (lf 82209907356971112272592904) (lf 7895963154052764991516) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 35737953558553) (lf 76972189843468) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 9002677715489687502856) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 891806189405896746) (lf 3178801) (lf 3178801))) (node (node (lf 6107144219) (lf 9298023796645367906344) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288176160) (lf 105014769352746) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 17181843664) (lf 74772965261320) (lf 17181843664) (lf 17181843664)) (node (lf 3514795) (lf 114355383959600) (lf 3514795) (lf 3514795))) (node (node (lf 2214830105) (lf 138551351017536) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300615) (lf 118760075100216) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303956283577) (lf 945832894541742092) (lf 141303956283577) (lf 141303956283577)) (node (lf 878301994572759086) (lf 936849884542795832) (lf 878301994572759086) (lf 878301994572759086)))))))
set_option maxRecDepth 524288 in
private def p29186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470e28485c28ddf1ecc37747618efe1d82388c7b30e2147062b58578a37f09dc19c51bd831a07128ddc243048a46e600884ff044d46de39c87a8a36b08541c651b38d921ea28d8c5350c0d46be02d8537077946b607380e3004946ae26d868509d946a67168f53035e3752865c195219541ae835846308be397a835ce7308d641aa228c39f08a141b6231906c8db71e040db872f0db528ce1088a32a34f187c19d44f189b613c24b8c5670aca144a46bc7790f631ecc3d848af91ae25c44588301115d25c6186830712e1235e18783050616235a8d2cd6f19ca06bc67d50ada15a46940d981b519a5469667c81af19c542b66778cdb036235b2840ce812102118485648e18cb6198c32044518b36114246dc8e111b5468e0c580b9038940fe72b903f08c240ba228c13508a128ce26d868509da44dc1bf497d873a1544289433d86e20cf24bac039009e01da37cc545011213f413987890e421be2470c8e106120bfc4ba48e192fa0c0c51948db91b622e417e88e0a34304ac229519f809e09228cec5350a6219da161c21f0585466e1cf812b08a144c63449130a3331a2c1c55197873e11428cac2f702ce01f219fc371067d464e1b8861f067d464610980c102290ab61ba82aca31f0dbc10a8386a30b46148c64573855215be2b9856f0a25463610e808904e9462e8c590770792415a8c5c3cf078642428c4c26505ea092a8c3c3eb08020fd28c2d0f90d5d460e8c1918513a20c344ee518585fe0c1c4fe518391a6230418088c4a30300fc0a5517f8cc61964305517d84be09446e2517b9a2634ec1298db0a2f33a4412c8f64a2ef0dc42c68591068143ce1cb854721e645c28bac03122d945ce1b8858d0b220cea8b8c21d012209d28b7c5c50b1e11da8b6c51f074145ae28f854507260874044803104ea1bc41d047398ee61ce28b4c5230b851b263b986c8a2cf0c3c2d65165872606c488786ab22c71cec365c7210d95367e6cf8daf08be35fa8b0c5070a1218aa86fc53721bd457e3458646a2bb0d7c8adc68b0719456633f837ca2af085c1c651559b9e0a3c7a5478d8a3a1e328a9d1450d0e19da8a8c39b09ce13941de4709812209ca08bc7b70e11044e08b81e30225453e01f822682230384088514d826a1152170c36b05c144ce1b39132a2970e6c02a80eb0779452601290e505960bd237dc7c30df5451e3bb86d78f7a1b5a8a2c61b0c32144a8a1c5490aed0e3e1b7868f062a0e3a8a0c36f071d44fe30e8646a27b188422184b8a2770d84324513981be044a89bc72b0efb1dfc3be513586ba190a899c211070144c62b28676a25f138c1b886290ced44b6113803f08fd44ae2cd813505a544a606f81cf842e043a0e6c1cd03be073a3cbc4fd0f2e156a355c46b023a0512306c7b90d5515f62b5857c800b403400290111aad1826306865b0c11449e3448640a22b1d743e186cca0230f3c7ef40218c62156a002c0210009400e27e87978f261edc3c1469f81de01e234bc5430aad001688a85232022141401c80251fbe403c28a91271bc20a3c1458fcf1de618cc2a285550f261e5c34b869f0e121cd41c9910f200638fc00281291f3d449e01890030e6a1a7c3cb84f50aae18cc2a291259f9e0a2477950038726443c1d08e3f08be04ac80151238a8a155a890c63309e9447e01c8078a23b156c88dc73522331eb43cb511580a23fac888c3c11fbd3fde31985ae829b06740a646f1a22a1bc2010c0211fbd1a8635087a70b5d1d0e2f3816b05e9008601091191fed0086806911122361cc434b8743072613fc041802100320f047f583b907ee0f642a1900ea22300c40168de11aae44447fe511ba236148c808511b872614541d084652015446688c8feb0782403288cc4ff004200641dc83ff1ffb3ff41e5900ca22f1d0c88ac7b70e61444e00c801300f1444600c8013021201e2887c521006611ac1d0510d88c6047c0a2510b8bce05ac24a5109840a077427686dd0f861dd2363c79f0d8d441e3a187b70d5d44160d880b28f6b1b4c3bf87b4a20711cc0405101883e15762b4857c8ab3078c0f082ad0cd60bda0aac56b0559053e30e84b88103055400a814e80ff0204008807e85d70bac02b824889eb157427a85588aff43ec0a5457b8af619742bf50ff8a86156a87ec5130aee163433b50fb824e04940fd50f58e121edc3d146ed86ea0aaa325c4e70aea104a324c6490cb2192a207c4e7081d1aa635486ec8e931d24378473d8f6e1d0a003c6970e790016003800521e943e63db86f0a1ef001c001854504e51e36319855a8eaf1a843ab469b8d361e3287ac3250b0a0b1239fc69b0e7d43ce1ec86a58d4a1bda878c7430e931edc3c946e78f721b9a153c375054d1a963528748a1df1b9c3dc86f28dcb1edc37246f58f5a1bd2876c12b08de054a875c77b0d7f1e8435f50e9842602f40e350e782ca05a401250e582ce058c012438d86de0e32871c61d031e12e2870c0d10566040a86fc05b04910d4e1a9821507190dfe1b3837ea1bb04a416945cb80e601d401245c58b96140c2e250db9fbe116480150d99bc603dc6ac50d7825243562c882d2a1a707840f481caa1a314642f785a6a19f078c0f581ca9b170f041e78d8aa19b0b9418e50cb8cc2196413e833ea19304a4012851105a9431e029805703f5431632f8659033212e2861c21106f9) (ReplayFast.packedGroup 6 0x28948fc89fd042228a44b6834324060dfc39586c1240a21ec8f89207883e281c0369108a40b25b44fe9203084a47c2901c2b52406109443d51dba3fe28948fc89fd042228b44b6834312520d8c26791db23c1480e15782b5134621ec900c0df232147fe20a91dca3fb013c12351fb883a21ea8fcca290d22098a8f8c9fd23e225b28fbc18f097547d603681028f7f05fc264861309591c8639087bea3e70f7c25d51f191a60c841848f3ca3df081c46951ed833218a425d457d818a0452131c26306c215f28f5c0df0dd90dfe342837ea3d300e411351e787a60fca8f2c1b11c5d478e8a381b89433106c50c51e18d0a0dfc509d13709dd15f64948a2504c625b446991df10f601a42be91e1099a130c5098a2100fe34d414784a119ae10f40d8814f19d6064c8c051e192da098c8ef887b0afa234c034807f1a6d477e8e391dd8af628a28e3c425145128665149101140d1bbe06283f48afb0ad41ae89fc84c715f41318a2d144a132c2608a131442138c0c7867d12da0d0c469806f0416286443d841d09e21e0439686ef06b627f250cc8d3041619f44b682130186071c09c8149143227f41b7914105f605e4367877909e21054089915900f92866184878902f21b4e369872a8afb234c516896d0686289433e820b23a61e04396857d13fa1bbe184872e8afb0d6c131ca19125228b413191c70af9098e4b688d300de24a40ff8a2d068627f41b183090f121c9c37791db04c634a401c8f3900fa0f040288f3aa3b70ad41578a2910f6268c06f82770ad61bb22bec96d11a601bc49481ff143228b42be8a250cfa474c3bd86bf2282078c10b887b083a040c06980d10512281c4d191cf8aea1bb250cca19064115762778415082e28a42ae8a0694330bec4948a2d1432471e2678a24943325b4469806f125207fc5168a250cfa474c3bc87750eee1b3c3b1878702ee05e40ea815f027204fc50c8a13238e11f41a1859f239e18e28ecc03900f9473e30a91cea3af1d5c39b51cd8ea647328e3c429087a28848dfc613095546563c38776a31343ac08146df8e721b7a8c3cf471db23ce48b58dcaa2db1a9c3ba5165842a45028acc04b009a07ea8a4c6a30dbd44c60ee8656a18715a4208457d86de0d0c8a081fd03c6085c512887b0cfa133c15891c7134628a4137835113da15f40be8615082a430a884c0d30205441633e90f3899e474a870c56b0551430e277832b11b71c743c048af826a166c16a47c58c72147431d46f9843a1be23e1c39d230d1f068c482468f7b0dcc8a447bb89b644223dcc373232915ce1ba85728f6f41ac83d44ed8d0213b23d9c02f2209008628e80208f5b0dc48df47a78c3644c23d0c09121e51e7e45788da8f130d9c8ac477f872645b23b9c03322c91c262a387088ab307942ac46ab80661aaa1c0c36707010a861b682a084eb087413a4273843a09ca1eec39707b91da610690e089df136c27742e386d60b8a119c21b046508be10d822e8463086c118429f86da0a7a1ecc39707b10b1610f82c48e5f0d9c861437d86ce0df21bdc36706f50e861c983a0886f0e6421b43ab872a0eaa219c399086510ee1cc843a886b0e6421a44ad89ba12b21fdc4e107f51b7639786dc8e5b1cbc396471d8e5e1c7238ac72f0e2907763bf81dc8db31dfc36c47518efe1d42390c77f0ed11b063bf86c08da71dfc36941878e42061a007c721001d1c7e390871e8e0f1c8438346b98e421ae2356c7210d591c36390870c8d471dcc35146b78ee61ada3acc7730eb11d3e3d0874e8ebf1ecc3af47878f7a1eea3b2c7bd0ec91e0e3e187828d4f1f0c35347638f861d8a3aec7c30eb91d2e3e1874a8e331f0c38c470f8f861c3a3c2c79f0f4d1dc63cf87708edf1eb43b747478f5a1d1a381c7ad0e051ace3d686b28e031ee438046e38f6e1b8a34ac7b70d291d4e3db87528caf1f1432b47838f82195a27ec78509f91b8e3c184fc8dc31e2427e46df8f0e13f20eec6e103b91b7637181dc8dab1b7c0ee46a78dba07720c3c6d5030d003e353800e8d471a8c007469d8d3a003a34cc699001d1a5634a800ea3ab0fac1ff83f486530da4194432b86d20caa257c4dd095d12ae26e84aa8907137c241448589be12121fcc4e107f10ff627083fc87af0e5c1eb43db872e0f6a1eac39707a910e61cc8438a3a7136c27644e989b613a2275c4db09d546ae10891aaa34f0dc48d3414f89c6053a4bac26712e946661b79198a3430e7c8d051338d0a44ca8b8c54722e145362cd914ca21f0e4c887513d89c644f20aac37502a90aa61ba82a88827139c20944b589c612d21f5c39d07d51036273840c8817139c205441189ce1042179c37305e50bde1b982f685f30dcc17c444d873e11321a0c37106810cee1b8833a86730dc419c4455873e1152227c39f089d0eee1cd83ba8933139424c449789ca125a24ac4e509290bc61b982f085eb0dcc17a435386e20d4a1dec39b07790ee61cd83b8876b0e6c1da43b787360eda229c39f08a5124e272849287130dbc1c4438b86de0e2a1c3c36f070d12f627184bc8973138c25c44b789c612da25dc4e3097546be1cd91aea3a3148c8a7515d842a4572885c4e522151d0e1b98742a39f0d444f651cd8f4616b28e5c17323931de4367c7b30d9d0aae12182490a620aaa8e3c2b1134628a42b582aaa38b0a9c07380df00ed)) (q (ReplayFast.packedGroup 6 0xdc41b982d1059e140c956c015044d4aae1b983752187013c12144238846430a391c3690c2a1e0a387c70f0e454aa628483b90893112424c52a78d1a15e22cac5990b2948ee01291ad24754a962db85bf0add4a8e37682ad04f608e428949ed81b227b2950c65b0cd615e292ac20f01a64954278529f81864a7610981caa537066431484b8a32b19f48ca5299841601ac20e887aa52f036c06e8024a52b05f430a8328a5270d648c9529186b2191a947c5e505f14a363429288a5170d6c1c65289841e10742785287842e4a1618c927ca507133c0dc448382be173c24152819ee20f0c7b2527f899e261293ec68f22811c5638a8780a4f713242638a76a3c708140bf84c323c6474a099c307026505ee0bd84ba85c70c1c0ae85d105c536ee0d981b51b7549e60b58498a4ef13044545275841605da939c5cf0be504ce0ae926e825f04cc09781faa4e3004c00c807ca4df1a0490ac20b242949b61b8818d03f549ae0c6833ea4d31a44880418980d628b2064c0c903120092535c41714d549160b0924486ff08441bf4883883a105c44152678b22171a932c3eb07e5498e0b085d503ba1c4c170423f81ce08fc156455d8cb2157250cc20f1432040a930c43d092945b626d815f22da13c292ed25d03260b3a92fc043046549262ba9248a4bb44ac16885990971496e01b8078a4b30a240e5525782c60bc292ac3fb0e9f1d3c3bd41898312051c0e352538996082c8ca525182520b3a927c16b092d46568e991950c7125b622a847c8ebb1d2c3ae896d07f949368d682aca4970e7c1ce84b6a49303ac156524783b2040a922c5d505c1490e01b8079243b006c0a5440f87be103a3a6d21d0e9949063de8512881f196432e84bb03d6103a91cc3132282196c32e9238a3bf477c07f523f8d9e1b5291ec24705ed48ee13c86eca18b08d415482a70cd6431291cc235055a43160f882f68abb06642ae90c4a46f10f488552358a6e016c1dd418183020ca290fc351243d473e07591cea46702b4918c6b90e7548be3a3869ca45b017c114826ca32303848c8411181860442915c62704fe0cfa514c03722b200920d3ca29034e48a620a857aa3e718748f9522782520542912c5010a1a171a909c27d2425488e3b28776a44301a408141a79452069c2bd521f8da209dc1c681df03c6483a8e3c1e30719069e8e381a6a4270b1c012418b8312062c2e551dd82fa47728f7c189031600928eec34923b928b60ae817693fb085c8ad49a3831e072a4b6c653090921ee27891c902f1209e32d86630c8d1b062ad82638d721e720d3c6c110f6069c1318a29140e27f415a82b312da268c2b58263019a0a4413b827904f6088c1108827145a43263448578904f098c413862d039a433c0aa8239046e144c01290c92382051c095865b0cb217142ce46c1834e03343604a258bbe19da4f6c56307f516562ca86768d83289413181a71452281c4fe868510f647bc36089a313da28b4908c6892381281e10a92068d83098c148826f10f6107c50380d323de0a8436086fca40f1a441c642a18ac60a821c0d205070147868ea83f293db098c86791e113da0d1c90651e1831a487a510c031016124a602880788a9f153c14348d38c4e0cfa412c58b0b8d080610089dd0ac30d242b041a7944a24a40d3887b040228a446986bf0ef627745168689104a13aa4eec4cf0cfa13ba469c96d240e0ad415889fd1346208e34891c08da309dc32c865d067e07ac8ed41a7944a21ec0d389fd0d0a080413186d1145a28a4344882509de208c4f6861f0c8d209613184c30c8e18745104823868a1b44516868904021e04396921306fd1b46342820104c62094411834b099e47842778a29056615844d189ed0ad609dc8ed81eb067e19648e041a789b6080413188d3242228b4345838905f60c4c4ee836b02ba28a420f8a0700d6034c0bb86cd0da21b3c35386bf0ef203fc0d384eaa423234c1008263099e19f427787790d9e28a4348838900d60bec189921102ed487e13b920fa3b6199419f51fb82fa477630a832a8abb44ac19e4263a3ba28a42128a2523f621ec512920f0aba27f415989a3041e28a44fe868504c60d0c27887810e5a1cbc17d91832433486432d91c0a43308d417b81f102a9483e2ae89fd0d0a083c907455d94521574131835f0d2208548a08a2d05f60c4c469867d243148763af84848d83234c360806b0205486e30e818f23e548664ee815d242f083c035921589e247240bb40c9819205240e3521182ba27728efc6cf0d79286687584f08abb15748ef887a8abb28942ae8a290d1228642ae8a290d120d744fe921124270acc8e089a2a42315741ae89fd0d0a24a4101920f86864836902837ea4170df43698176a413439417b52058e56480e3be84f0a3ff03641fe47c58c5212f22aeca290aba18ee212857a8ba702fc05b80248abb28a44948a2d144a133c102887b0aba0d8c4fe867d04c60d0c20e84ef23c21e04159872d13461e242b5827723fe0aa22aeca29099e19f41028343104a208c348835113da15742b0c61502fa0da4267867d040a136c3ba87770e321b5c3c3832b065206dc0dc863b0c721f1404485450b0a04742ab879321f2045c37182730586174c2b08782a3ff08d48c151f98c4606441668340a3e3037c8edc2770dd9098e51491db0d12098a8edd1db23fe) (ReplayFast.packedGroup 6 0x4cd2350c6a10e6d2e965d2873aa6d3138c2739367814215441f553658b220b529adc3bf26b5458e017811f073211848b19174a6c7139424e40d7a67a326a06ac0d501ae1a529b0c47319554d7e3188cc4a6bb1394271933aa6b7319c9a7c4e509c6139c95fc3b5076e141c00c83ea91eb020433381f50cbe19b48c086410252148c2dd835d25ea0be418e48f18cce197c32348cd919a23c49a78cca91e332e427192be9147228c47a88ed099e23c247ac4c3099223d2466ccb909ca138c46788cd098212fc46a88c90b764d662508caaa6af0bd48c1535586c2191a9a9c1c7051e07229a8c60709410a8606c82a0a69f199c32f859f0c814d36272849d1955458e8b18140a6971acc34e534999562b249a3c3cf18894cce9998b16a68b013c03e5343852a08c29a0c12b08a94cf627284e326794cfe0949180a67b04ac227533b873e453299cc5eb09414cde58291af15d54cd602883b6a667139427383c1160a0f3c1db8051152d24fe4a284c1127d4cc63148199067d4cbe2a1932d8a3e4cb22c3c5870c2a0b1293bc4db0996169427688d70be5228e451927711494cae346860aa64b1d643855305835e443297cc61d09694bce04580ac9fef128c2ed849c999b022c2a183d898533fdc0d787a90d924432612c2e50491305e294925e8d331b9c34c4c0b85ca0b4a5d2c6cb02852e7e2f39278972b09f40ca83388e0708c415d87030dd12e168eb83a096af0a545df4b2f8246162421c4b29a5e6195a593c00d05892c7e2a2855a947f18042e34a3d8c021712497ca3d147e130c497422b953a086c334866106e60dd42cf86330c8626943cb822b13bd2c663c2879895e30b14576c70d0dc11b1e0a2808d8d8e011e39b83a0801f086c0468047001d2b861b8837306de273c4e88345122d2b6e34a86c295ab00cc0a24a93a6561e6c2ad45a9953a0dc41b9837526520b3c16892af003e143414385a9260a2c7c5d2828f18522f3c14a8829181609ac56d83cf198d20a61ba836f265d16a61b88373059e0b442868375003e0a1c2c0811915aa4ca49938ccd153a2a4c57085a9051e2bf45768af1052a20a22d4d32726522b541b9837105a214341ba82cf003e0a1c5498ae10b02046466692e30cd2198432185a917122e5458c8b848b532a742a285a90c66303c4148295175920a6235803306e60dd41b7899516ae26622d4ca9d04360dcc1ba836f134a27fc4ef882904560c0437187a30b512b8654e86690cc20dd45708b27051e190c5978c2516512a4e1b88373059e0b442868375003e0a1c56a9329264e2a7433486730cc22a4c5708b27051e190c5978b290af218cc14a89ca95270dc41b982cf05a214341ba801f050e04649578ad5265233349718a9d0cd219845498afd17120a3c3218c0f184a2ec2549ca9d0cd219841ba8a93051e190c5cf8bbd182e2e54612c2950c662692549ca9315ed2e7e33486610c862c645f8826b155a0f3c6104b1988d600cc1b8836f0c663fdc4f789ff0f520d1497c4ad598a22c6456a8c07153a0dc41b9837506de0b442869325051e2e7c612933117912b56957826b15aa0f3c6604a9384d62a4c1e78b12a6630a54997c3791331333666685210a3a3142666c37106e64c1428f92dd19994cb61d0911b0aad4cae39c910ea6530dc41b992dc9fef118c2c18ff6a60b0afc982532786e20dcc92842b9852a0ae2992c37106ea4c0a991c45f0b594c862f785aca63f151401053158116129c1ed52f1899243fa5dbc3c1176d30b6236860a956f2adc016802915f92ade558803115252a7655b8c4b185a2a72632c79b0d6e4c0255bca9d262a2a749788ab7153a4bc41e783c318c94c762c79196a63718c487f531988e6054298bc08901162e2497f8c32985b4bc4616931507922ac298ac26725554c4e34d853ca623048c34a530f8212496a986c7850b594ae695c895ca61717bc0d353098a1a170a567c58f025611c48cb4ab7959e0f0455b53078022006c0a8530586e20dcc62b92dd17ad4c0e04b8286a603022405652ff86e20dd497ec55101420a1a3b0c7610cad4bee2a286e2a5f31b240a252f78a8e0f6297ac265229d480e9018712a5e7138406c81dca5e30dcc1ba92ef8a6e016c12552ed890e4bae02883baa5d302442a383daa5cf121c24e52e386e20dcc8d9c1350b360b5a8b3d1190ab52d5e18082ff16ad2d862c2811d16c20b0c38581170d921e8c8b3814296c30c0c1828b57828646cc2d64a9d86e219cc330836f25c62d8454e857916ae27ec4f580c1068a249a5abcb5725cb19cc330837506de15e496652e3851e2a725aec9fb0566268254eca9d16ba19cc330837306de4ad62bc8ae793b627ec17f88d0953b2b9c5ab92b50ce607dc33081e504d62a74087857925c303dc43c52df8a2e155a96ec59105a14b6e1a289eea5b315e451552d7811202c296ac37913c14b4e00f8150a5a315148c652cf864a0b12966c9fb13420acc43c52cb923624641a3892aa5930c044f052c7890e466a962c589024610da961c471258304ac0a852bf919e233426088d4a57718b40ce8362a56b4aec1b9837506de27444ae92b513294aee1b9836f06364aea95ec5850b594aee1b792b916b946862c791a0a5734ae417e830311894ae645682ff12c14ade33083730cde0dbc18d8606a56b0abc5ab52b380724ac62918226a55f))) (q (q (ReplayFast.packedGroup 6 0x2a6c1e78b16950b14945424a9b89ca139c55d91af15412a5e2728a9708e6127254bc65f09ca19b49a84a8589ca139c1da49c189ca139c5fe91af16bd26ae27284e7266d26a69998b00934f0b9416848f589c6139c04c83ea8dbf0f046224675843a145c97d40d781ae003c333865f09ca07bc27386df0cea18b4320864723a20a24147824d25260d845778b1d15e61d9c2a2851715ea15543c986e511ea2be44d38aeb235e099c58283c9152d269e294829505b608ba33ac6df01ae19c433381f90cbe07bc2718a850cea2704147828b0af21bb419f8a9b15ca148c3b392f5134e32f45bc8bcd184e2e8c5f48295064a26a426089aa934f07bc333833f03f219c437689a7178a2f8c60e8b9916e626b619282951359269e0fc86710dda138c31b8baf16ca269c5c349c18ce207e432f84e316222c74318863716462bec291828925ea1bb4577857915e62bac4d3c295138213044e146758ce207e40fa865f0cda19d417b8af116222c7457c8aeb0c6218dc5918afb21ae0a2457a86ed15de15e457982db052a269a578c66d0cbe2bc4303860b08e62cb6066808095e30a3c54d8ae50b8a11cc6588c1b0c6e3292572ccd1197e18dc61546758cbe079c5728523228219d45788af91812300c147863717e519d632f85230cda182c23985c90a12164401f86750ce207e40fa81e703de19b4040815100361f04376828b24b12bc60fa866d0b8616449ab4ae595362c8c6688cbf0c6e0a3c6154a9b953618c431a8b1d051e309a54dcb11197a18cc1478c1c95230b4c1a04a858ce2197c96c4a01950a255236fcb4b16a6035c57286710cce07e432f81e7051e0a2c0628b310c8e2cb43768579071a18dc52d89cb0566225a0a6c1230b122bc206bc00f15362e7406b9369029a2e349b4800f07824d3c5c744fd8c62169a0a6c00f029a13f42c08a010dbe32d462285811402324c2c48be10ece329422c832322d513f60a6800f188a13f43cbc5290a4e2a4227ec51709fa32920a6c21d001e145c9b4933d0dbe1e5c0a68c4107322df43c98b70829b003c99e86df0f2e151428b83930062053427e85811846327c22c858922d62fbc19186d49847148c2398c230b911e5e9b4800f0cea19c40fc81f50cda138c27385250a52149c533852308e6308c2e4850d0b220fac00c915116d61bb43e044fd80620e4c2a2821d09fa1b8c3cb86b30e624b5c2689174829b087401f800f09c6139c3b58cbf0a4611cc61185c90b02143427e83eb0d66007c0a692d68dbf151410e851718c60e4c627876b192e117c2c186df22e9318e2a2821d0a2e310458b8c49073218c42c18796989f0e4c232931f223645d2611c6670cbe191c1b08080980b0a543814b9d801e2e7406b4be7803e054a5ced34f18d60f0462a4b7d8a8a43e437192d10b12160c1918bd90ece316a542ca8509862a2a5b8cc5522462e3259dc12902952cde1d0923101612c96294804304b208c254dcb37164a2cec9b583cf15352c961e08b368863139427385290a4e2c948d78b3a875310c41d48694969f106c0698a18962f139427385290a4e2b4e5b491af18612a4627284e716e246bc62f4a7b806e09a49a24a6789ca139c5be91af18dd280627284e32681233627284a08f4b4dac631476b89ca139c294852716e646bc63147678b221b5609482d48b0f18dc87f40d7814a0fca007c767189e161c58b8393269a115c00791751989003e2c3800f19722d3c6278b1700621cec35c86d501622e7404580d6801f4d349b0800e8ecf4d34007876726c22d3a3b3c587162e06c465c471d84d647a236ac587162e313c01881b125ad1aae96b92310efd161e627934d001e23342728cab08da11cc64d8cb9169e12843008c0502de2b4c35580510b0e319c25383bf18fa0fb464546ab801e4d346558473169e233427284a10c0230140b78ad3006a313c27383b700f2319c08483bf1915161e007934d195611cc5a788cd09ca12843008c0502de2b4c2c384e309ce014463383a51401161e2c38c7d07da322c9ad8c4e8b0f313c007934d195611cc5a78cb908da326c08f8457094e10d49b78cc489b318dc2a282c58a3e156a0d1c32525a9035e9b48c7c801f313c665800f08ae035a007cccb0a42003c0188033162e2d3c655933d1936160c1628c0503460a3c2f58cc518460a2c3198b9d0b4e12ae2a291670f490b16655865f09ca19b417d9350834700b45698031162e197c0f3826b051e0e3419040d591ae17d2007c00f0bd613949ac400f9996003c2c1852107421cdc3c285a726be32e2007c0d5199614841d087370f0a1cc408b873b119a2a4427284d909c6326c1cf914d17ce003c5a7933d1955003e2c286cb0a420e4c355811d0b5e16b40ff817f0b0e0b1416184c909560d240ae87670ed61c4438e86dd05c6003c8fd40d5999614841d087370f0a1cec3658731022e0e4c4668a9109ca138c99c8c9b073e45345f3821f0b0a32e4655933d169e1aac08e85ad03fe068c16180d5099e16ba06ac4e509b2138c2738a7b14ce058424180d50ebe1b5299ec46f26794ce699c8cb8a6e7057c105867d2396474a99ccccb0a420e8439b87850852160c66285210cce197c27284e30c62190453885a7267211d29b8d1170efd4dbe2a187550eae1d1c39b83db00061dfa9b6c05122a1035e235845f01ae2d3a9b5c4e509ce) (ReplayFast.packedGroup 6 0x17543a64c978942325c251539b82ba3ffe33e92149fd33ffc7f483c11fb5325e21e8b9e98fb148c843464f8416325c2d2864f18f94e660359114a6974d2c058539784164e4c3bc87b10d020bec189886902660f2405953958ba21c8a9c9c68109e11b6e36d84eaa397472c275539182d60be29c7c927027e28429c6c15d0d9e1ec40bb825f01654e2e18a8606a713451c8e94af9a28e2be29c3ca230266276a9c2c65d0cd60c6430353838d7e03fa3a6c74d07f94e060ae936ca6ff084c5a9511582be4ddc88a8176a33f133c1a5919e9cd3397c73483c11cf54df60ae9214a6ef057c9bb537b82ba0b82509c2bf05c11cbe3428a130e5d4de6340918aa6ef0e94242c5cf0909462e105918aa40705740b9518ba4060b8a6c5d18b1b154dd620b91e2a6df43ec0b6523fa47e05ca9b6c68524294da609881fa8f6b1ed40bb50178c6e18cc80b5361894610f4250535f890212829adc52d07554d660cc819108a54d5e340935182ee1ed42f9534d82d60bda9a0d0f917d14a2e3678188a2bb45742e250eb97b6006c03c4f119e3e3c2c1e08f10a13336c484183c321311d9610784f121d603fa392c13125150746101834b0f1105e63b2872482eb05e40e88174a67b2df41f9514d83aa06da741d14d1d0506ee26789dd228e06ea8a5d1af22960a9a99cc3b901ce0a9a65ed2d100b632f299bc1910b954cce341920aa64333646f283cf1bb94c160d389db060e2342682d3051ab6094c682530584be0944756516da2da4062905c20924154bee45782f8a5b3013424c52d583320d02968c05b048d481607192048e1f1a0c104870ea58f291c8f18a72a55327ec8f18a22a547237c8cf88f29b17369c6c58d7c9b27364c6d983c11b094a5602c848f07754a2e19782d4a50727ec51188d124f2281293dc427078d49e6104841722f549de027804d05f1498e3409259841613c292ad11b0efd43be8778230a4a70be418d524f88ae0202387c2e30e1e0df290bc20922f5481604b82a6a3f7472c278435586aa0b528f1c21122f546860f8810ea0bb0f241e7905ca33f46ac89b872ea2f71a14902872ea2eb085c8a0516d9fca0f3c6ae51679aba03dc6f351518bde42ea8a6ccfd079e399287fc25f22f5035606a84f0a1c708d417b508d8c02128a059c5d10be902be0598003015d414e1e6903891af235c2784d9b8426030c0874d8f9daa09446d94d8981be0a9a6bac9fb034e0c344684cd1854a15da56dcadb0289332e0ef81eb021d331610981c4997f01441dc4cbd8aea2dca65cc40316e532d6018932e9963084c0874c25823a2bc2292c2e50a4a30920a6c399029932ae2b792a2994b137c931487b841621ea64fc20b22d91f0e2a487c28f7b14443de4c9b8a324c822c3c51f0b0d13f628e84fc992f19ec93b4c298a3a30a2649c41b24a9322e102928298fb19f49294189840e0622637c41d242d2d7e0988b5e98cf00bc9824c6380620e8262ec51f21fd30ae261927a89db136c2764c278d2245025b4c16716d12cc62f38b30822310840884c1784b2305a224c5df0891308e1a49294983b11bc96349dd840a277260ac39322e91c2610e87088e5f1a143974c098272035a601c4712341108e070842297e7138c8714bef83be07ac08a4be981122f8e2a2827297b700dc0a84bcd8bce493a5e2c21525150b862e882e0975f09dc9984ba389de1d3c1fe4b9d887a2e660c784b8971f19ac332859d12e12e3602c83b6970f07a40f081c694d3006c0b292a8910322045c3841914d12e1e440889096fb15241f54881883a105c4404b738a5e0ee25b8c05503f52da611d82f687f3034c20d83f896cb084c06e81fa878f2dc45b28b6907920f1a5b2cb7116ca35e41e28d8096e32dc45b94b7984d601fa5b8cb6916e20f1a5b9cb651ae92dc65b483d120a50f1e1e3906696d30f345b44b6b8a5208c25b4c3cf078642321e3c3d1078e416a5b2cb651b360f046c44b6587960efc6c74b5f83de07b45adc59505a92d4e27380e103f52d2e1cd853722892cc693c816b08da125a3f2c7e50a251d563b787549647246c4f9813f11892c761a28924962f0d744fe4b118ada144a582c65d0cca190257dc6870c0915f621080e1042e15f2088c21302212be610281b895e71a049394af18b0a0b0a577c753086d2bae27284e31537163c22a4a678b22170a4a0ca67153609a43cb83c9156924fe49f894095a7148c5694ae58a4600f4569c265044d2a8634091e2953709a41e08b68952f09ac03e4a8584ee4a4a533c3c104d1270628182268ed7148c51f426984d22a6c1e7876a93571804466476b89ca139c5694269a6d609a2218c417144509a65b5826909fe099c8f442698cbe19b49b68b6b0ed610c413489c10f2e299c303930a8ed74db45b5804f03ea19b415f876b05ea099c124476ba6da1daa3cbc2672565149600d82d2886313942738430811b2c5c2938529011a149427284e7079e0ed454d876b96d613ce1358039268909a69b58b6b04d2013c612443197b646bc5ad408d8f2e14a42938aa1150a2a5c2188b1726ba149c9b58c5d15d62b9408f85290a4e4dac3b5808d028a06cc0d88c15051e26aa046c4f301192bae2308b1695cb009c294852726d62dac02780d704ce00bc4d580c500f52a162948527150a2dac0fa866d05ea14945728267233d2b9629385291543)) (q (ReplayFast.packedGroup 6 0x2782a14c9090ff61fe41008996926713044995427856624248cf89a4a84b0334a12517b841e0acc8bd8997068e2692a12c2fb1092069c05286650cba0a3c323942514962312a12c20f0d0213c43c0872d149629529c1c20f01fe4e0c06980d1117921269e992291091508e10884f090930334424541d842245ec43e834710d5212641c86650cba4f94a0e884910da44d48bd53d38cba2d749e9941aa7071a04278926f0ef607649c153d396ba508417d831311a2083c32e8bc5034e1a0441c8665284603f4079817b89b626844ed8881124e0db40ae817727a61b3450f86a707be05eaa11c20f27261de4388877509b626844ed892706da03440ae937b0d4e0a3c14582bf02fa0cec4f54b5d96ba508641c8878a83f199432e941d851e191aa0dc28f07114e263408a2b13d64e24493540f8d02211c435938910f9035634085cf01a94ff618682b311754fe609a84529abf357c1e18fe6a7eb27e44cc89f513e21a0410793c8a7cb069c436830d10854eb602a8498a6b701249ad5381806a01e28efc20700d6267c0c480d123bd4dd633e8ba2a2bf0d748af536d841e1a0420e80d4a26b21f41a5884694ab0acc1068683113a0d2c45f4a4b8d0201ac20e8c6f03b21d924e4c6650cba44d24decf1b052a3b3a445c9bd111522464e48890937b26f41598a4a938b27141598a549393294c15989c2912b225452c82b3139121261088848a66f35ac07b8deaa66718dc49552a3863a19aca0590e505924fd26cbcd970ad250245f75283a2823c5e0f082f69b2f3c5c41c84a110f201ac6cb91f3883a288a888c1b112993fae2c791689e2f20e4213840317df12846c54b298fc20c043ef48e59fd6444480648398c76239241ac83905fe20d251cc3c11c6928c687393f891cb3c5c32e88e504d645d2496c925133e289c50189d9165227a2472c8d11e2e23946ba805f0cd624b49d69419147228c2535c6650cba4d5251cca23140a276c20b813294632a2452c8a6b270228e2496cf17018a35d402f815727721054496926f144524b6544936d14b123de13e80a291df065499b48e5818a3c5c02f866b034e35d447b892d146223cc46f88a7254622848bd93750986105447288ef17de47ca518c9fb0cca19749fe86830e4e1b3c0ba938f14461d3420a8a3127ca19042db8b11250524b63358f17034e23dc332865d0686191a47bcd75281e27ec49688f711e524b64fd805f2666055c0ae892d283309ac13382f6a767128c0024b2983fe0db40be86150ba21384594535784164d5a341c68306f928c61cd93b291ef229c8cf88f6925b28c451d892d233e28da9d9c39d2766505e070840ca82b4f844fd47a1864a1e82a09c0dd00b94e260be9388a8231994146833d28154f7699f83570da94ed602b93dca67b110424a4f17a67a4fb2450c211040a082c4504ec99e2e0a54764533d818a108499e93b507e6450c2978d8aa81f249c4fd834b145550368219027079e35aaa05c54b050d279e0bf817d13cd428e6cb9063079e428aa04c52f0769501e4578476a34307848d0540581ba059c02e53e989fe4fa2a01c019002208ec872805ca80304fc52353fd84060824453533d818a4cf29dbc05b16e54e8e33593b6a67b12849da822104464ff49d9933d021e085c9d1533d81ba036c5b9933ca7fb044c33580e10806043c0f093b789324edc1cf8b10a747044c9da8221082a4ecc9fe933d07e6450c05093a327b54ffe17d92a894a324e42618a50a67b128c250866b21ce126421e933ca7fb4ed408984150a5e2dcc02d857704da152c9d1c2fb05220d0c9545031a08640c41e48d6a8f7b2da43de524196d249029cfd3a3273d4fee25093f98cd612649db839f12e14fde46e81ff12694fd69df831ca7e727c48ff8998a7e3128433593efa76e088c4b853ed818a044a9f5c291067a0a1a9dac0c5276906ee10281baa7d314042bb53e794560d2c49353e58b7e2c129f1c9a523fe28229f0c927068a27aa9d9c50b27654f7633986650ce219749ee53df86820d8a84ad095078641f204ac59122d1024e04a809303f50cbe098832f059d015602a83b8a7bb467412553db8a6209b29ecc47708fe163c2e153d788ea04ac0a54ce1879e33829dcc1e127714f563a188af09314f4e261817f0f754f461838994a713133c9c48c8aa79f04fc4b253b7a76e1262509c15d142520b62c785b709464e923f0c7e1060e20b29e6d3cd173e0e6c2b753cd873e15ba9e5c66b16d21d0c0b58b73247212629e4c417074a13c43a791fe82c3036420b8160a78f11142ce53c5841e106c27853c3882a478a9e0c5090a1a15da9dfc26505f14ef617a82f302ce091a9ddc2e506754ee60f88114a76f4e8424b53b5884a044a916c68124594ece2878576a763199432e8646a75f0ee45cf53ad8426038406184210229474e01d814aa29b07fc8e987790eee1b3c36b914d02e52c462b88b10a733081c9cc53aba39205c29d4c16b173e166c17c53a7846a0c5c13653a5892a124c0b483b8a7470e7c1cd8492a4730e7c2cd85128ab30c4c91c82350ab148b68c5922d02654e8621f84a2a73f439c24b40ed81da07ea424c20510912be657c84ea8db7105c10284cd0db5422e85190630782422a9cec1e90931485e09f8908a397082c0ae91ca8bab03640b0c1610ba916962d289648e9b0c3490b45d5874a) (ReplayFast.packedGroup 6 0x1a0426d818701e6023c32e8bc50ad2157c33584bd016627fc9fa942b27e605ac1d193ee830f0484047865d178a20dc090841d034e04840598186824320e442188390cba023c5e2886d1072069c43b80f32452082441c865d011e2f149f28665272650743bc818d06ae0cf438882bf26f604820c3c30d22f502ce04783570cba2f140594121811e0d5c32e8bc510721f3c0908868811f1994047915f030d02ce41b84bd016604843a6922d0566265225ec7fd06fb0acc4074187830e0df41fec8bb056623121bec18701e615a42b385650abe069c111837d05f64ff48c193cb27e90df6079808f030e069c111837d12360acc484437d906e15a42b385650cd60df4424880f0a2620b4582437d8566266c4299278830f20e44218187107203cc9f2856910ee211c437886b10da0d1493c41878f76023a090c0f30ace159435d866b052202cc110822304fa4902059c0f30ace159435d82910442088c13e92a30a25023e04788cf011e03cc2b480b3024210645014121811e2494079837d011e02cc2b486bd144e069c103865d0abe19ac09082fb060e0e248a08a03133e27641a1835103c213841b68186824303cc1be808f0166289c2b486bd034e081c50184e10cf619742af866b133e0db40908313071245041a1835103c2061e4f482f502fa185415f88af06521c6c3a881dd07fa057c1d18b9f142d04864cf836d09c2199432e855f13b205744968351071a077c19e82bf22564dec389875103ba0fec0bf83d3097a2872059d3d3011f0df4079808f0166235420e8569113e27743bc8711099e19f4107865d0cca157c33588c70fb21f6c2b080d31746230c1d1835107120e3417d831303be0784460833d057e44ac9228499119502ce41c8842811f0df443981a71106107407985691006082c9c987750e961a0426d855f121224741b680d119260ff41d180b3122e0c1c04740b38cba157c3358313071245041a881e112320bd439188af0b9e2e7c490408f8fde1fb410593930ef21ec438887750d02136c48b8a310ba205748c5937b01660c8c3c185f30d4e14a42c281210c2618442d1808f030e1b82401c20b27261dd43a587190d02197407985690cca157c335881105f60c1c1c4914106a2077c0f0942906da03449ca8c9307fa0f4c1cb83a3100622f417a4803900615844e7481184164e4c3ba874b0e321a0432e80f30cca157c335881101a6324c1fe83d30746204c189838922820d440ef81e128520bd41b688bd857e22bc6118b9f097a27944f38c9e90271a04105866b1026201c035911518de275c0ab93ee90274a2c3bc48118ef21c4432e85690cca2044409856113c60d441c4838d0626077c4e98a130679220e439841d1256069c439837d01e6082c9c987750e961a0432e85690abe19ac9f18a09134a0e8c069836d11060bec18383892282277c1a881e113de0bd40be88af193e2e7c50d48838ad2282410593930ef21b3c340820b0cba19ac6cb806b222a31bc1898a1b02ae0e243a1849906a222ba439c37d1072069c43e884701e620e42b4886510de105c06c820b099e157c9ba83a30d02082c32e855f0cd64e5c9e48389228248b4439835103c24f54434472b915e2e7a1bec83901e615a41be8837107203cc2b4837d034e220c45f872b1189227602482328e574ff41598a55113a22f4395841b0efa2772441c83901e615a41be81a72706246c2af883901e615a41be81a711424e0c4ff84cf0d02203c4cc80d113e2106c5d183a30e9a15a42af93f5179a05ac9f848538d02292c0d792988e9b0c7491689d086fb21dc9f288a1108621b489a868506fa1cac3be885324521d32429c8531132220c4ee48e38566271a3dac15f0f6a49ca079c65d01e62f145ae40f38cba03cc5ae8313071245041a8835d03fa249c0d38a2b144627ac40e881f0ac2237633d90f28f770d649d840f3907203cc5ae835106ba21e40d388d113b605741b58927134227ac51580d102fa19ec511817b899e1eea079c65d01e60bec1c4918281e7288c4689421041e069c41c866516ba03cc10793930ef21ec438887750cba0e340ef868109b619944ed892713420dac2e8815d02664dec06885f323f603dc15f86a70b3e0cf40d089c9271103ce07980fd0d0205ea45fc8bf0566238a424c9f1273227d241bd42513f11af606980d113711aee35d8849119d1aee35d93b70af6105432e8849014a20e4a0d82fb062621dc8ef89d88d774edc2b48849014a157c33593fb0176032c2bd8415138a509c41b88dd148626d410380d300d603fc35e86bb0ebe1d2c9bb91ff14920e8c873940ea84f21249fd94258566267aa07d3f1273d4fee42493d3907221da4d8c9b1148d4ede4248a2293630acc4dd4849a7a648a432e884928360a2c332828f0cba21241c681df067e07849e98bc5283e088c132831305f626c40d3820f0d0213c43ba874b0ef21b3c2b484db0abe365ca148a31099e3b249fd83a323fe4e5640988110ac2278a6cbc9df03122352518c917272a24624d8c65d1092069c41c8665051e0a2c1c6941f03fa077c19f80a50cba2f14423886b10fa0d24a074849819a4f4c2b488492452509410781a70d020294278877b0d7e26c402f826d0442088ca0f9383017623149db880f1462365a9c1d3fd284d26c610780ff2706034c06889b1061a22f2a15c9d1272a)))) (q (q (q (ReplayFast.packedGroup 6 0xdc497e8c330a864b7c6254ab786ea0dc497e8c3318a20a2c57e85430512303c48e8bd717ee2adc6e692f318ae1ae43ce878c923b0dc41b991b326524c9c61e8c57123a2cca5fbd3830512303c1ba837125fa30cc6288543072e4e24115cbf718ae16141154bf7976219cc330836f23a209ac2bc8bf706f227ea9c4c37506e24bf46198c5105162bf42a18b33005e4bcc35c879d0aad4e0e6288517189537361ba837125fa30cc628828b15fa4c5c1cb8a9d04362ac455b804325e61abc39e86952316048c08e84a5187a300c5994c49803e004c0a54b89953a0a545c44b5fa1f62f6a19bc33716bd17562b185d493cf279c6da81b31b992b3613192d68f4b312400793750f4a2b329bdc21d01121a529bbc47d093921be10d886e8f4b0f043d25375879e003a9a6c6710cbe15e297bc11f08c6160c21c50efa1de09ca976c6910af14b6652480eb22294656267820523294b460f09140a45b16f42da8512832f065c916440f881e49ce26d84e1140549061ad9206881f49049398415081d4a8e10b8386a4e7136c95184dd24e54a8e20a83df07dd0fa6312851307d212ea945c58d0b1e2e62940c1990c520cf2939d10114fd49163c99122a483137426d8a1c97cf0e745f3522d832600925f3c3e10a251036205840d0cd62c360f884988f8b06643e246258c4218942894b0980262f9a581c46519452b8e5848ae316062a542848b0c87bb138426e80910a8e0f7254bc039152d2c369768b0ca3ef0f548fb8754a4531a34906c5db0c090f5e27084dd07ad2b8e5848ae316063074586475589ba136c906443389ba137c2c1843289a7137426f858308b6134c3aa843289a7137426d863108b6134a8ebc4dd09be117c2c191d70efd483631884d2a3af475c21943d589c213742a183d487af022c1eb51fd89ba137c08f8434a3ef1cf43b651f5825600928f2c5890585477e3458388a317150c1ed517ba3d213fc8fe472f84221cba8a4c5b30b722c4289fc3730bba19da88ac05b2229431e2ed86069dff431c1254d1d9dfe3c241e48d1c9bf737cc6fd83c11c0544de42b806b1159445629b83b8a20f01bc0368842a1e7165416850af8b2e164c33b4c018b1a162c33b44198a461722106c2b5041a10648fa4bff98022ffc0fd50538bb2175c28950098ad64a9a7f4c5cf0be93f9e2ed849b0c093dbe9799107199912160af84849edb1a3c8ba4f6b8d0e1902778c4f504c602ba57dc5b315f53a66234910f0ede1352746cd351f1e0f3c7b049b19362221a73ac3b5281237f629986769abf357c7f94d97a46a0ab42ba94089acf116423290ae9a8b00948d6804f05592a6e23f8a9b08ed34de28485c69a633d747bf84671c4d20e641c8f609a5f142402a49b993723d8c7cb846b1c5934a62338f5e80f7014403d4cdf9ec60f3c69b4bb797622edc5e34cd19f123d942308e2e997b3d8c7c384611c59327e33286590af130a606681cc94af0994190438184220e023a8c2a113da1d4437e49419282003a4f3c1b1036a38824bfd1e51bad25de1cd89e691f723ec4bf834912ed293633e8a5a926b24d452b84c914992d764c884c912052486490898e96533e4c7b783c11ec51f667f487d91fc60efc7f7491d805e30a22a5c54b12392be6183937a94d7179c9d44a698ac647fa52ac5df14d1294e30e91f6949f179c9a64a498a6e4b42224c165089108ae28e822a87530e541d44a459bca377c1e08ddc94873d1479c83c11e7528c602892d8943714c465e4a1380a20134504c4990941279e297851293cb093c12e8eca93c7082c9d549d3802a006c03e49c9813a0ccc098819a938f01445b946d382ee1b4c1bd49c58cca19ac24c81e90971270e269876f8ede1cd24dcc9b91c62119471149b988d2119c7b449b5855e26ea4cdc0df021d265680682531d5124b629882449243294c15789c2923b14c466849199a523d1412c8e8c91bf150c2a28ef091b7348c12b8d0091af339412b8cd49197232c6d882571a25232e13082551da5231e29784030aed230e7a28f39079e34a245fc465074122f666f83c119c922961e783c32135228604892f69107119422c8da290e738bc79887731f2521be024914890d338d4723845f1c79214e429846b08c24022429cfe708c63f72424c5830b0a351241ccf9108d638aa41ac5830b5d20b669a8f8f04b23a62409c20515f120465cf84a08fdf1fbc401cd311f020f3c7ae47ef8fde0f2c1e88d2c8fdf34e41e68f648fdb1fb469c8d2f078234b23f6d28107920f3c7ad47eb9cc60f3467d47e18fc235bc6b083cb1acd1f863f083d1079e408a3f0d0532055102620491428f77166c9fc46c18a8a022436080ac829b0874192814c8d7b1eec35e8f65077e3dc23ddcf5d1ed60f047c0420384061eea3edc74f13d91f667f483cb078a3f623ddc8a127ed1b86335852f274a5022090c6e102411d3673a845f1cc11c4e7b68f8f07823d8236dc6db11be500449b46db926e29145238a4f14a605fc36d46e196520c343f046bd878a0f2c7ad46bb9e823e3c2f78f908c230f0c6fe459d84221a14906437fa26e0dfa101c8a10412080c45244bd8946110425043fd825616720c3c9dd11b64772090c8350fd503ce1b0913e81671a0446b8af2811f023c535808f0cba2f1409083fd0242023c32e8bc5106e048420e81a70242081c9c987750e96) (ReplayFast.packedGroup 6 0x2e7c3ef4dfb861e069a437c563279120f626f84dd107919fe1cd839d282d1216015811f221a1b0c3a984370792121231cc6130cfe18e23d5c36706da4fbc3fe469f83de19da217c807173e205a216c5210b0a048c38687ab26450efe2ee82f2874f50c41d393e504d641dc7ef83bf20f6182498543bf874e50c49f282671d7a09ac7ef90771ec20efc216907905121b9c782442d874e50c49f2826b1fbe3d842889027285e0de421643a787360e741d3908907824282216c80f23be45a21d3c3a70a3e146c85b43a7a862007400b8dfb27ca099c34f8543077e022c018839107360e7c0568f6f0d5e1ae439e873b0f3a462c63192df214e4244765842d085e0e9c4374dfb8736424c1e090b6878b063419c43bf877e37cc83b93cb0736415ca188109078a418a1dfd3cb28620e6c6fd810921160efc1e59090a85f409ca178f60a62b1abc39e9314a7974f2ca1853958d1e455a96dd39525b550c61cd8d8aa85f0d0c1bc880f285b1a3c1c4542b8a3e1a5aa14c277218942a625392e8913b14b444e4e7d9cfa118485454278c0e50963318642a843030c1fa4b0d961a104a205c41f08155076143829088170e6c1ce840aa82f1084a0b41878692061aa0dc49d1fee12629f7d3ef281f0e74a00c0c507e54ff65e2868f063d4fee10a9284a7f319ac15453f7803a005c1cd842700f20f1a93ec21524f9466610a835f23314fd62518d8aa7df4fbc40753f3884e0fba9f8c5bb0c914fbe9e9839d07de208c21353e58a0a005c11353e38cb20e329eac56113b94be61ce839f25f14f4e2ba839b073a03ac20953cb803a005c03c53b7a0260f3c6ac440b8ad2102a925c18f24954eae1e490588c9703ac32553a9a6ca22bc098814ea74b0c541c4438f862a177417a81e1071d2be627f850915611c5610588dd0e2a2be29ccc68d0d220c829cbd2d90dd94e561a592caa5b74b6c9655393883e44529c8c5fd0d254e3e9248b7305594e2610b838ea70742bc229536fa5fa0fca8dec35723794bae29985e725d523de0ca88f6a6d31a1c303860b0b7612729a0c42126694cf62b489c6a3b301448ec532982ba0c1c93a40eda33e2112049c09301d94c9e4b0885719170acc4ac4a5b93f6322c43c4897912e0ad452d4a79a71e23424a1c943148e29cc8cf8a78a62f1774984c6870c154b8e2809308a46721441598910a2df078c32e86ec8e93448c3a48708a2a3110423b50f782ca26d2754c58f08a532ce2ed933c995b19ac32e860a994f16cc2dc851299430d6c8c74c91a2a242da645c2b512d5221e4438983056a291a639c36305212dae7ed80fb1bb909ce14a854516d600241394c1984d64aca5efcc15006248ca5dfc3bd0a0e0faa5cbc295134126d62ed8494936726d4523486790ce0ac4157887e90cf26cc15a8866944b14345124b579d520a547794b0981722c225a1c56b011d2c9e1928b2704e92c9606f82ac961748b47f34ae1841e4e4a562c5e727212a3e13f8a2d8c4e0d02512c27b0ae5275e1ff8b8c906b1bcc3b0c70105751b9e12985290a2e0ea414a86f30dce1a6c380822f0a7a0c0415c472b85262fa2371c3ff222918be825846b205116b62ad874922e106e60be83490371161e39587428a57140428685c888570bfc51643dba2de170a1d4c29517d10a3633486610c8d08b60d992ca816308ac0588cac83e7119463140b186e20dcc1168cb301624b745ef40b181622e5c14681f286cb0a54592428d851e30641928a9d06e20dd45ab899683e72c2c01880b1172e147c0f9819d05222a741b8836f06c618b458f8bbf0f260a549a041f3953a4b5c35790f916ae2fa2058c22d1966147c54e81f306e207dc0f281ed06e619bc1ba92fd18e6150c146852b06ca06741458b0b038a022c05886af0d72474439e873b07b60e8425283a918062ffc24a8c9105b610ac4eb452b80620a2c5854365851a30641168cb3153a07cc0fb81e503da0d948e883a917fe12a616d8ae0875309ac56283cf194d0d961468c1906ea0dc497e8c7316860a2c585808b035e02c435c879d0b0e3282146c37506e24bf414683f2845b08b42328ca0845b147c1c9837106ea28945cb92fd18e6150c1458b0b0062305404587310e761cdc39e86cb0f0a0f6c6668c8b16861d4c2a18a9d04362a3c1b2822d17be4b8c6488583023e10dc41a84a907521b8c2d681430b9e1214317852b0ec108b608b821b0b0a04743718695045a2bc2645ca9d04364c9c5ef85850dc614a46534a25991628945854c8b989e3282512c51f153a28943c9879b177e43e439c829521ee0e82512c5450f1a0a3c60c46d989ca28920c3d1dd02fa061c38d84150db204540528c8aa48310f494d5231842a4902911d0fb02a147d676c8f25064a3cda8f2c03723e937361b5815d0db913be27792230959315e348838898a3327c8af4c4b86ba477a619d1151799303e69e8f9b079e3da25fbc68f178921a627f85090b91214e42988688b4b16944b74123824647925ebd36f03f52ec691880ae9713147c28d852121812cce1b9816326d22bf62ee82f4956f47bc0e24ab192e215e234cc699046108ae5d8822b171219cc33083750af2268248ec0f7015908ae1ba837125fa30cc628828b15fa4c5c2a1839717622adc07b8ab10512303c48e8bd717ee1e6c35b8c3d04562cca61ec02f035e02c25fbcc5106ea)) (q (ReplayFast.packedGroup 6 0x5c87e4809802e4392403c01721cd172e00b85ca804b005c0124513802e144a400c63109e91ad63d986310d6a1ae43c2879d0b5e1ffe27d80208ffb4c7c58c84fc8fef053c1b146d384121b4a34fc1ed0d3d1fc61bb92da8fd31874320420d81a6083204bc09728211c3e21f870e8fcf126c65947e58d0a508a3f1c68f274907ce29081f28fbf099c8bd47dd8bae2bea3ebc6851499103e2078b3e8fab103c5dd47d3881e30e23e8c40f157d1f3e2078c888f93103c64347c7881e2dba3e2c40f17251ef62078b068f6f103c64647af881e31c23d6c40f19051e262078c8e8efb103c6424765802e46b23aec30327191cb62f087bc8e1f14249d746fd86d6329233fc1ff11b9173e17f870e8ac7473c8a5451180624b5a287c3192859142e10a89a286f70bec1bd45058cba471a178c2f305e2196c96844e98672077c9f1833a890b177418d43a5874a1d72241c48724691096019852116c1108e2fb85fd0ced105e233846120091036335865d0c090e9e2ec8538873b41ac73e87b6873721246a585891b450e4626384d1099a2a0a0c4c9e7235104061a489fe81b328541a5891e8047008c6b083c92055008e1e183c11add007600b85b50b7a32aa00bc7dd27ca0e440118101003a005c06c883302ba503c03c87d300d606241ce86cf082a1de441f928d1ffe203c42081838632312a06cc183003a2a5c9f2810103060c641cd83c70fda0364212880f0ffa0acc3e7439fa3b607ac3d6439d87360f1a0b0c56302c10e460808391062e4f921c0c68507010e464108183803a005c0c1863b00f1060e1cd802303060df67ec8fe30792353a0c1c39b0046060c150cd510782356a0c1c023073605ee1e183cf1fdd0366804810080471f740bd80d905f6040428880230a160b540c185dd05424fbc407928727790a8617d851101b2008c16a810103060efc1cd839f173e05ec10483090fee206c11a868506f9060e0bd810103064a1c150437f8d1a181a1bec39b1042206c40b87fd084621bc40a42a1881a203a0c1c7f70606201a0bdd3e501b20bec0bd93ef05fe04040c181010a22008c11a82a082f71ff40bd801d002e01e41cd87ed01b20404288802305aa1f3c1c7837c86cf0dfc946435f879e3c3a150c2d5077d05ee3e787fd01b20a84407880702ba0404347872d05f6459406882fb10121fc4625817d103620ac33e817a8543007400b807907360bfc1af87d10ffe0a843b48415078d0a8635f877b251a20c20c1d009106503661d382ff100e0e9c18482fb01b21f3c3fb867f285220541cd839f173e205c10487fd10361a1443740d9874e0c2406c80ef003a005c3fb8079274e040206cc41701b20e9c3fe81830d0a206a0c1c39f073a1f141cd8b9f107a0acc40b815f10320d9c0c1818507220a8437e877d09050e4619183910ef6120a1c8c5630f8e0e4435f881b1926106c8b887690dee018403286a286cf08241b386a70eea120e9e2881a882f0e9c20b87fd056603bc00e8017073601e43f64417a7a6205206cc0d9074e103617f880681b30e9c18480d905f650a43fb40d981b203443fe40d98f9e1ff406c867f10290e9e17d8101101e1a3c1d383888817177417b43a786a2203a171c66b0931040608084a3074d04866bf8d8d078236b2080c1a71036173c090848302020b8c212841524c61de43d8839b073e2e7c340835f02ba0c1c3d581390ba212121afc06b0fa10b8e40d839b073e173c5cf81210906040420a8133084a102c3e884150d020e7441783f301a602943b2410190360e6c1cf85cf173e048424184250f92143c3ef82e302021f5a171c53b060a4db2080c2e3103604842418425082a20443bd86bf0f92083c0808569219104063e4841505c61a241ce87e301a60fcc0528789020104861cd839f0b9e2e7c40d82e3073a048420693f7082e1a0497c835f24c613a43f384c328421f521afc39b0ef21b3c1e3805f0fd24ca4419412187360e7c2e78b9f10361a041718023002e1054090880f0d161f942138505100220443bc87b10f5e167c23e883b0c8a0d7c0a5483b87360e741cf86630cca2c32408d26315c21f22400c68b05f64502282c50507360e740f081e32746104a3f2c801024310541cd839f0b9e2e7c40d837702421f92400c2e3162e203a3f2c39b073e2e7c34094230ef21ec43d7859f08fa04e43f4821107360e7c5cf868123f6057441947af8be6174441947ab841647ea2e7c5cf102d105e20b883a8f132d0c2bc475f894211d2276d1c909d91cb61b4836d10011c8e34591748caf11cc0e645f5842603044cd45cfa6be0e9a242c5f30b3e11f2241c39d07dd0b8e171882a885f28e471b42e3834e0e9c1cd839f0fba0b8c9f787fd085e0c1c4088806885f1f740d3881b0942136c217867b0f560e6c1ce839f173e201c0ae8c6f0f9e120c24287830e46184c40487c5103112161cd85631042108c40a44838d9a1dd43d7932924c60f442fa442f87360e7c2e785d1085d0b8e0d3867b0f56115c288802307360e7c18682091036136c8cf87e50fe21de43c0877d24961b3c3af87110f621cb440c87892266184c2608343068e20240c68483102e2e7c16988070f5a174417187fd0536195a241c67b02be2bcc9b984831fd249d42d084848fcb46ac260919f1032492c3f8450f8a221414287850b07360e7c2e785d10fca) (ReplayFast.packedGroup 6 0x1d345548e7708ca3972554c45908b6399a3a6c74d1d012a6e04e81fa94fb17749c54a6d8c2a0d248ca49c78632315a02ccf991ece0f3c1e08d3b138e3dca007c00f00b128ee0078ab09397003c5834423801e108a4d5c00f21e5024e00780929353003c9c14941801e2f5a466c00f244522760078b5e906b003c5994819801e2d6a40ac00f215d203e0078c008f4f003c73a47a5801e3bfa397c00f227d1b7e0078b648b2b003c2ca4677801e49b2097c00f025d19c600788188cdb003c8ac465f801e1e9a2bfc00f2339139e007881489cb003c40744e3801e15fa23cc00f21f50e2e007867683f7003c0fd422d801e06f42bf41f9801e01641dc41f586961cba0f7c58505b6309487a8c9a83cf160c33a414381ee301206bc29510690236008921c801f1e9460486df001e11fc336822d0cbe003c30388cc801f050c0f7808d12820b6c116866d03ea08a417b800f01ae05bc27284e703ce2ad4554859105a6006c1e0847883cf050c0f7808d05fe07e427284a10a461b7c0f384e30b7647a494289f713f213044ff408d8dbe07e4116866d03ea250411482f703de003c12b814301ae05bc22b86710cbe13940f38523011a2e9455a84a10072089c94292b4811b2504007808d09ca139c39887350dca446444e823300820e2c23cc3b715750e2e4a08229001e1b7c33884e50cda4dac250853913ce14fc96f8c6a83f307bc007894104ae035c0a1822d0dbe115c27284e703f231144d58ba505b61cc4372889d266a317a0f7c22d17f6003c1e78aab078229f20a1c47902862ad45368941001e08b40a18c0901ae0e2c0d881ef03ce02940e38bfb04ae1b7c22b866d03ea08a417b802f13961b0c372936b147630c44d48bd8871708b406b8c090286197c0f381ef17f62c04147838b0392304c5da81b306f2246a536c143001e08b432f866d0c0e2fec9858c5a8287050c01980d682871b7c116865f09ca19b46048143128229b20a1cc090dbe08b432f84e50cda08a40a18a6d8c0e128423f4143845a19b40fa82f701ae003c28d86df08ae0e8439d86cb139606740d881b3147629b408e814294fb4dac5fe4a6d97aa0a3c57a4a3b8a4608b433681f505ee19c427281ef09c6139c2c882d305a2006c1db85390a2609fc94988a29397050408c811d023e2bac86a8bdc93571b7c23b935d17c126a616d889c88f3035c11686df0cbe19b423c89a9135630b430349ab801e1394250934693534dd4620447983ce017c1168139001e13940f7866d09c610a423c894104b226a425389ab13964da49a988a29397003c27284a1269e0f2462f49aba6ea30da4d4c22d128208a4271826d116911e611686df0cbe13943368607094211e2480cb19099e130449148f580d202ba478d10f0e62045c08e8585184a14848878b470e6e0c1c9864855818a01fa0fcc1f903ea079c0f78ac889e700dc0a5426985ca0c7a116c22d09e608b4114800f04d20f241e08ab4909f130448046678e722e922eac5af09f61e32116c1f903ce2a6c135822d109e1754087800f01ae30240f781e7038e26a40d883cf176a03dc42345d5953609ac1168c0903f219c4156884f0cda07d436f847d26ba0be400786670cbe215420a86410af223c41e785d50c62316a2eac4e509ce29f453689cb0baa28ea478c3cf18a9215660486df08fa139427184e707de23d404c850d08aa006c5df83c6909f302436f847d26ba035c56f8ab5155200cc2c286a115b1213642a884d0982213a116c65f153619c4116857903ce09ac0fc828f021e139c21383f4845b23c454d81e7181226ac32f838d03de072406b86df0ce2199c27284e7183608b419e833f012a164418b82d304fe006c4f38ac1876e0e9a54dc6df0cce07d432f84e50cda138c5608c091776148c113801515360c6c30082f9012a4a449b24bbb958219b40fa8c0924a61b7c27284e3267611f25d2c51b00660e825a3d10f00662e92560cc090dbe13942718ac108fe2a6c29192ac9583302436f8b4708fa13942718ac123d2274c281845495834d3400781f909ce2e4c213888118760f3c5604b93818a073a5a3c66709c6139c2918601044e457c00980cb25c6499236fd3632692003c36f936b18bd2b265ff8ac902de2d1a5c7c15f0f552dc633592a696df16ec470461988a6163c30c8644964f19f463747a38b0a147431985450b5e1e8c87c8117164d2d868e692c4967f047c23084368d43148423286310d421dfa58cc92509922872588cccd21e21a5a0bcc4c902f12c3656283bc961718842258b9880b301645b84b079032071a57dc21301862be647781c681d303a401241d1817a33120bcc17f237e05e40e844ef82fe08142774835906a2fa2579c15d0f552b862c39115149d2afe335865d0c0d2ade1b081cc956314bc6fe4017802e329a541c01715f1293600b924c944b005c5124a39802e2c2a514c01723c9279e00b922c87d3005c1f44625802e18924d1c0171561065e00b81969337005c55b4971802e3512477c01723dd237600b90529093005c9044841802e452241fc017242520f600b88ee8317005c0c5483b802e500a419c017162120c600b8b8e905f005c952482b802e48ea410c017252d206e00b8caa8193005c064456f802e15ba40cc0171451174e00b85d2902f005c4b84573802e15ca40ac01722a5204600b9144901f))) (q (q (ReplayFast.packedGroup 6 0x18ec03f50f588ae43d2352c7090d4a4ba28f2c315250544160f081c489df130c277442588d61092512c50114491aae01886aa938300fc4e04283840a4412071c0e305051f9e0b287e68aff08a42bf469984361a623a4c51f0e91476e6fd896aa39b0ad41c0495b804a0b360c882cc8df30a541ca852d0b0a1be2433d07520f611a472f485b90ce216a1f8c50d07e1216e4bc885b0566256a1d2c591074943ce93b90f2944f289c4fc834b124947264fc88cf061225a2597cb2f264a048a839c80905e927064e086d49b1b11746c69072a38f166c9ac88ae8e1f128438784a2a37f128425e8b9ea363178417b51ad86b2501a7f6c9f113da26626accfe11fda0f0c6ac51ab85124f7a8d4c27d0681467e4fc88cf05fe2762166c2cd067d439e09881fa9167439c4594697a5e6098c34b48d986120bf446c4c019802089a548c01f032a2a428cecfd31e6e097c6a64d05808614a46024b1da4e2274c03e84a10cda28c49b0819a932b26547a049199a0a246221fc43f146127a64fc8b1d13d129a61678a5505a124f68bb84189227244c534893c859b09fc166833ca32b12cc23e4101820227828c5c8070929461614591730831420640b9054950701d42e58807025e1262344c689150615e42b28017081941b604e82869ac742046b1906d0e9923ee3f888faa14b201c243805ca0cb04bc4d44d999b3241941e790a4a2f7176c984465f8d12317c9508a83186e197c00b5165821a041c0fd46d98db20e2a8acc68d15051b363448646874b163c09b40bd80ae091a05ac0b5017a009206ac20b01a90cc6198881882ef18741c5415f82be05dc1d286cc98cb3194891515388d6118c812514b87ce144a8a4c229048a15fe54e857ea27f2e3489f5145958a29245cf513f94924a3c1da51339dba0f3c68b510d85920c6a477c1cb039a00dc4774197832e12da87ed27f11f943ee0f480a3101143d6228839ca1e70dcc404802503f604c417c50538dbe414a873c97905fe25ca0b6c66d02d9439626684cb120d0c2e18581a68bc7178c29c430b861e0c2c462444b8896053a369c15f0da5252e1b881fa897f12fc4a550afa15e0f441e68fe2a15f353c1e58d5a8b8313fc28485c0a133027c0cb83ea92cf1a34302866f213105864b3895d12b225a40b089629813003c60481faa1331a3430292292131429e8168d71079e413284cc6630f4d424e88a83b5171a4a3a619cc33158942461e78d3aa1173d5469583cf1e953a3e7aa8d2b04b23a3a6e8cdd71b9e0f046e850899f1e0f2c7b0506b8a36145c7b350638bc20bd282ec16f08d611a46bf4daf82de36bc2338d84a0b3178417c4d1d901e347282bc215184d41562a9851295171a0433d8a8a9177485c45d4cc58682188c662505381b60322819cb0509cd401631183409e1f198c7874fe99fca35741e18ff09267133c4994f6fa362181c2ee824a9e1f154c2f04eff8c524b52740c073152d22262508889094539f60c881fb025a0d020fbc1e503ee043a60dc319183539de407916894fb1a3c53e4e7580ae090a735c213038d3976331833105f1396689590709c07042c08281fa9b2317841c54c318cc60cc417a4077807201da45ec019186118466c888bd079e18426fec00f076d37ce1dd8d8a9bdf2afc1564ddf8d0e1cba6d1c48728110a8e15182f89b2337bc6fb83c919b93636233874c9ac71d3423590809863004461846d98db2178c2894d51919e0c1c4ec4d4593be0c1c46a4d218036447a444c48908f9221625190c7093921fe425887f110a467c4444d1f879e0f2482a905f08b6416268ec81508f933ce8f5865d22e9338600b8abe998b189c2894cb38c4a4f1a655cdbd19a60f3c6dc4ca78d0e1fa2652c46d0ed5326e0979196992711ac2349074991f28ec1dc4c8d991a398c67d83c31cd5323664683cf078233ca646ccf1079239622f0c5e50bc2144a644c54d0715278e4f19258990f17e42ff838a990b11947044b618b0a2d82641c5fb0c060e2a638c743094131be66c8ddd0786377a635c5cb1042028a62fc6610ce615e262dc3cf1a4131564038b8c988b20f419f4c41a13241746c183c11b210d7e68e8c4106be347a620c3c10786348a504c4bd1411306e46e86068047008c60d901e9877380c6708df29873332c6624c37957e4a9a321c6870c8530c600d8970985b126c91a4c258cc61964303416d82da07ea60dd033079e358a166c2cd0a25304e40785129813123c1db4c01802a16525ffc4730b892ff620e89f897f701449c04be1825200925eec6310c6e3d62438c871108604fc4234bd9a30a4c025ebc4a1149e460a5eac1a727a222ea142c2c7050a00925dfc80709312eee04f81fa976b065c25c4b6fa53612e497e866516492d9619188ae96bf06cc9994b5b833607ea5a3c84923052cce15882b513312bae10d8aea922b0a540d98914887313ec29f8439094a0faa58ccb6923052c1e980937b0d5d16562ca82d2886310c45024b018b0a1ff234fc54d07d512ce259869e8b5b15142d64af596de139a575c543072e14742c190030d2d2b7e45791ed26750f960cb83e501452b661c5864106e20d8a564c19515770644012491d805224723edc7db13b90fc64be83f085070a0c0ca920e956b0ffc8d7405780ae014c0fd4ab18b062cfa50dca1b272e2922555c1bd03f52aa601b84e28e9b) (ReplayFast.packedGroup 6 0x13fc8e14305834e0c140d3895d060e22b2279c8490967196c1c4442f85aa4f0440c439d804a0cde09690e681ab159c29c407d80fa0dbc06a803723b20fd403f927113a64d14083810d139619c42798151037e06341c6865b0d1e0c7c87987670daa22bc535875e80fb035401b839d066e0fd403f810d020e035401b927113a601f4279804d0cee10bc93f8473256e2afc8b288bd037e47a41488501050d10be482833781aa00dc19b839d93a6054219bc30b06420fd403f810d020e035401b833723b210548f689d3268a01f4279804d0cee47a48e889c10a2a1404521846f094228c4335866f164a4594490906d0df10aae6b1874d08d2363206ad2b3055603541fa84a31fee127403f810d073a0dbc7b6868f071a1084259439d855603541fa84a313a649c47fb849d00fe47641ce803923d223c440385010a060c6c24c860716b6114c3439165031e4d641b1941c873b0aac06a84a313a649c403f803911e225c418d8abe81ab4acc21780d505560fd403f810d020e47b4304831b06de1a3c30285d70bb6326c1ce8a10885f47b403f80d527120aac19b91d9179a1774304840d232a0b9487a8b251365035606a831f07ea0cdc20a805f00724d144ca842e81ab4acc03f8a4301aa45d432d80390f7103568f683f5082a0aac8ec8bcd05f6069c9528e7b20ee42e423588c9141e03545054a438642290a155d2b305562ac48f6833700fe3db458e88b296b719bc3308606963b0aac55889d3157e49c401c897095630aac03f8f8f0c0249c4558938916b52ac6155890580fe0c6c478c9d324e20fd401c91e9268a20242819228916749344b542ab9f1e23c41fa807f021a0aac01c92b4885f22cc0d34305861e0c12155cf8f07ea12844e9927111e247b403f810d066e476420a830b007247a495993450a2a14042818a4f05a60aac490842f0df20a241438fc9237a24140d78a448df30a441a191e312f637947f78ead1dee3e8480d86f920310aae93883f50072274c0868375055625c414482770cd6073458e497ba47625ea217c42f1c85290e8ec830b11c923c61fa807f23b20c7c478927123d2140495548f1983211fa459c969115a04cc4ae4337a4e20cdc4e984f307ea01fc086803700fa22cc5218151139623c42378473184a4adc5cc866d037e2a5e21083f326ce0a42521c337006e01f402889d31166272c1858a4291e322cc93f88b306163d02459c33713a613cc1fa807f020e043401b807d009a19dc478836f0cda06fc1c6865b0d1e22cc18f48f1866e274c27983f500fe041c086803700fa013433b832106361774459c9c124ed20e64b0838112d10cde95983368d77187434f83f2884b388c22c8e28866f109435d807f07ea108419b8839093a23c47b689b9090236d44598f471c3e3d2479c877f0e621d4c5588f3f090e290a478c42500fe0fd435d8421107212747fb8337021a180c18d836f071a12ce1fa810d020e47b401c91e9152e0a249a28a310cda47149f484b290730cdc41c88f11eda22cc7a048f1866e0c6c347920d20c90cde1fa837311e212740b59165066e293c3a19115238e2e7a19bc37307ea23c424e816b22ca17743018337232b49dc54b433786e6471c5188b9f19720cdc64748f187ea23c4832d3350e250aae1558d88896712cc8324c3386122322478c37302d6442c61991c722c9109695983f51f1e274c35d849b08ae01fc2109335007247a403e93450a06013491482d316b63db452188f1084a4ae25adc3f5007201f4026934523d210844e9849b021a041c8f685fb0c060c6c1b7838d06b605b41448b5b1b124fa48ca5229821a041c1b985dd21e6459439282d506660a427c7d2b308fd1aee35d84a323da3e3a35dd2b30d753e3e9528f8ea1ab43542c8894b826204b44a582d08d770fd403f810d255a0c7c35d8039256a0c2c91452b586de4a8c8ba8ca106a2196c58e46bb863e1aec0d352ad87ea01fc23f803923d201f428080512557108464b9264a54b069c29d896a90e721cc7cd529787e632241f54b5b86de0e0c1a88b5aa5271aac76c529197320d8a946c6870c0d272e1b784f3042a272c8c752838b2217224b2c9f311920c244b2527fa3d2148c30441778d1605da93ad3c1101d32262a48c88939706fc4e542cb85960be2904c69f16fa1cba35ac4690d6915362a4854d190536d69048033006236d25ecc54517b149b64f38abea4a7084c8de524d93f60abc4d0430b861622b44b0924b861a069a8f2c5b909cd42268448f7c93db25ac43c82b1134124c634785dd23c90c1618288c0921724c44f6890aa47714ec52c4d9186e63642700ce01035e39e2478cf651f3638bc4788f30a3f709ec8fd43f18a0e14041f8522da6ce490497e5229a3b2290a778c637036a3bc2212c2571d163a4470684251d41488e5178290936726cc4c1521d9c4e11a47c2521780a232e2909c6630cb21812517ca2f25f9241648289368ba317440ae9356a11f1c7c3ce4a2fa5024d9a46cc55107e522ce45988d9145e0c0c4644cd1a11e095c668508f9c1a3a442308e9693cb42c483a83c1211d26564f28994a41f15bc15652099b9e00bc7114fc99f923f4c1e08fc69223199429c423f847e20aa482c905055e2442861d1610afd0aae955804f2186037c15547b9a68a1ee28fdc2410a2547be2f088488ac7292429b8562a3db)) (q (ReplayFast.packedGroup 6 0x225c4c94a8d846e2a32415c23710554096415824aa037070c0df866c9b6b11a46da5017841e02ca808d1f310f140361b882ce9bfb09e43b2489d913a07126e7cb531bf90b161628dce9fdf4cfc23e4d97967604026cac3850d25361e07592ee896f12849b084b680af015c1234d438782350a6bbcd871b2a0f046bb4d2f958a44fa075d1cf1a5d039e6cb80e701d60eda7e4c57323f21d92737c0f71b4d33d672d8e6f079e33d266fccdf1f253b466d682511da134be697911509fe4ce2007c1c1001d1416153850505513e8697d847c92b74bf4050895a961b023436a8b0c9f1f43944a344498ae611243b2c765054d2a36152882a95032a045464d1584a6097c68a4f41915e11f22f9c6810be511d623f84750256460279fcf5f1ed2116c7b14d29997a117469440c78172031c0124f0f8cca47aa59dc03b23a62cec09383389d5b28ac26789269ce70f3c6774e5193e6478c5074d2fa39e44542b98d2f054d38a601f92f507f937d601f92269b8b03640808597055536d62328e489b27395c233902e9b1b0f7c8b04d7d8bc235ee99f9181024a0be26b3c24b062e091a6aad2e320b20c72165d3f905950ff61548573054e19ac332876502520ff23f8cce102a2202409482f8859715cc15381f105961d92121c8af0ece11d2029ca49048624b4029841282031fc408092ca8aef435c895847681d315dc1c540e581ca03a26a9c3ad0bc53476575910a99c3004c96945778afe15da668c0a3100d166692890dd0b3249aa65ac80905f1274e24389d28ebf42b45fe875f079e39fc655c1af1c0912de9ce84b698b7430c1234407859e26ac1688337080e4f02613c1b3036a32aa40ac81523352ff66b69029079e411a5d1cd6720de116c8424951a17e41f422f90aa9107220c6bd845b1b09251e87e89808b2f4cc43dd833b0672165c9ac462f8c5e3942262c951098a251a5cec981070225e2575c7bb266222ba54dc2d1278226aa337c6630cd619bc36c494b92960b4a1a4c92714560d244f5433581420cd4143434592be23e41a28960914b364c452905f079242122d2c5a5034d236e3408ba289a3134448147db93f227fc48d89f10fb62662465cf371a9a03dc6ed4301834e27cc18089d4918746cc31487ba916f00cc0168cee9163005416a437da4aa13d204dc09b15350a86a04857882f70df40bd82a083374bf41484067916209b4033868d22b24a842bc88b70c0e15944f3819b11860bf20cdc19b04da019c34691c10c7622c448c93269187293c24e48b180ce456434692a10c0e15e42b289e70ad209b445b8c9f2282078462b835d06de148c11384190022163c455c49d191e12620cdc06703360efc527868d0bba181c2c8860b134616f424e419b84da2bac03391590d1a4a8430385790aca279c455826d18ae0d445e280811186216445888cb05120a3c20c88db0336163c2a28cd11ac52bae17e88c292db2ff443648fb9f8e35341e78fd2915715942b38ce090c301ac107918924b1217e80b901d0c6a405242cc96f12be25a43f987f5050623e2422cf591eae18c47a944f7893634744b6406780ce09b427b8c2703c20c1495082f689ef1e7c52784a1116d0b166eb83cf19ad03b6162877e80cf15ec20a826d116e246427b863b0946115c461806701da0d0c8b69321108a03dc6a782891aa9211642c91e310bd03b6033826d0af6246445b84a10c7613dc46184a308ae107c64f86cd0522215c990884501ee4d9c6a69241173a23ea033c28f04da15ec48c88b70c7613dc46180cd07da128c64f86cd01da0a2c87088ab22da01ac0338d4e81db216442f80ed10c521168b380f71089217689a886c908b353c66c8cb51aa513de62b826d123222dc251845709ee230c8b69321051235547f18d4f1d4e3bbc07b8d0489ef15ec31d8c9f0d22450410a81df18ae0d0c05283ed097613dc4b48aeb10c22114550885c95d7292c0d3490581ee035a2d5c52915d5019e46f84570b62316c9db932d0aae16ac033879308de24146a94d559aaa316a6b1c031265935560188d198a8a4cb262dcef7079e34625c6c1f121f52d6e22f8d6891b7236c13082551d111bc63789170963b069c4fc830d119d003e0a381bd001e0092162d11b05892a062648a80909f133c42748b78af622dc9c98d8a916f4a84995857b116e0c1452782f71b16107c5c64ab18b6e16fc2894a6b9e32316c7824a43818e02e44244a0b877e0bf24e9c8150899272e2b5823e932b09fc28948b19162093c12d8d08916334b412a8e90915722c415988aa92e3107c45c48d78ad6293217ec2fd2571015e00d805691a715fc05e48b9a22a22e2141c5610505129e25386a49173293c1da8b8d0a660bda1e6d0a3079a369c1e58d7c879b0f441e69076916f355c45ad0112019226e469851289ef22dc45c889b154222d20cdc4f711ae098412a8dc480af00640cd80569183178417945b18a36147c80c45ab805a00cc67644f79bca336412c8dc0860716c427b85aa85fb0c0c46282fd11810c0e184830313a12486264888c920b1cf48548d5491e30cdc16a44bf8722132c25f40d981b227ca45ece5f1ce6116473c4855a5364a4240cc45d20491ee647b80248ebf1d7c6fa81b31b711d7e0da81af1cc11d360f4910480fb215403e46f98c3a457a312c625097119de1b9833724ad19c63358f0e8c0b) (ReplayFast.packedGroup 6 0x2bc4a888830d5e0f3c87c907f1d7e0ea4783422d81de462c4a88883079e361422d8ebb045a3c0a5c4c3b7093a362a560ca8706624fb42108c49018a2b04343840695832a1c943833101024fb421080c5199602341b182650446460499f828923561f9c66286651581084610888cf041227e25b7d1a11996084c8298cb0960342447b34af395e60f3c6278d3c95e73ca45808f6895173e6c7728f99189e3d92543ca87162e0cc40628a8702261054189813905f62a2a21ac55d086a3afc83e8f07045a35fa21acb8900620e84398873b0ea61ae421a93011e252a2e31d81a7151618ec4ed8a2315e62342543c0c50662044c8d0842104ca00fc18e8a8709464c1c91383bd1b152a1e198831d04ca031408984212342332c5438223267e02346bd8d7d158a0ef454784a116de19240809030950f1b7c6cd80db150d338e33882f8993718ec4a6452f8a5e36ec700452f9c9e37ac0d89040881314bc2044211841608444624ba385ca252a5c9c0df17252b6623f847d090e2b7a198c0c50661122e2458c9a945b18d45ee8f9c944f3e543198f96936b18ec488c901140116ae823904b1d66412481a85ab2075111e7628e228663044c2108447066211fc23e83f319960a441329367122244f459282230add24469b38a2f26c20c5c8954889835e37e236ccc171d85111e6658e6b088d012614a804921dd1a661ca829500921a622aec55d19c51a7e88c84f48abb370c702822d1b8d111e198847f088e085c1c29285066211f408780db199646845a9936111124a5a203c40707e5111e198847f066246846658265088e0d8c111828908fa1a7c2ae84a1090e1fb234fc47d04ca0a246c4822306c61a7c2aec49b062e44ac8d58a2d1dfe3314802866508aa15741d3469f86c618ec18e8693011e222472e8ad88bf714a411944478662099411184470bf6180c3f48f6b160a40cc30d84f70abb007c8f0444786b20cc48d08ccb04ca0c745b78fa086630cc46658e6a86630cc48d08ccb088e085c1899129071a2d4c14883f325fa15749b3444786622444324863b281a2e8c06c8a27184e132c4aa433192220cc418b92870512484c08991a1199603bc223836323560c8c89589b5253610841f992bf2185111e9098f6a880f1fa434f86408663244408991a11996099431d8221051236241988217162e0c4c0e7838506a22d4c20380dd1042362c64783b9026e373c2239160866309941448d890446244408984152342332c17d863b063a2dbc17c83f3232a114409a88af0f762f34198835907c6365446386d8a32b0d0c8ca45e9892214cc2c985e896df198c17488e12355244625185fb022609944888421093a0fcc8d08ccb04420a4405093672336121c5b7519ba826126422380249223128c2fd831704ca0bec089849d06864a1c20a91a1199618ec1118911090e465615592c692230a2424c912b20660d8c8d58911198940ce58283a72065462e31d92c6a313437c9c7518594760eea1decac5251e0ef28bbc26505160a9a216c2db085945c684c83f2a2df28bc1f9464b9c5e192c6754e9f876e46e41da453b92f614ec74f516d8c66459e2a28a92a283141c9f5513f8202008a88dce131d8e1184760481988ce2062882c961146625a287ecfe1082e390269bc4ff1a6d43ee4fd8a33144543ce33784989a2736c41298d129da33b4469d5085971243cc842851d210543ce28b8519210d439e3d18d48a1cb48d40114f0d9f3236c41288ed29d8b38bc1e78cea9b0b3b148428d85045a3c32549c51d1525432e65c87ec9b9f07dc6658dcea187184464690b9805e0d7c3088bd91881404e3198c409ceb404c72181b11bc91fde94d87f694b30dbc66591291ce914ee29d8a58a157174c8d046b58a3a1ad274fc381131d135e0d884d69d173da476e8f290f463d9a743ce8b1d3e3a843d18e86a14b1324267898a96673d4c7cb8f951e5e1e8c77142af96660aba851c03d044d41b612c8f9a94a319f4278493392662942806c5610cfd3b4668b8d2b1a7a1e8c6934d0f9da2097c1298d0e8883007c220918a8b2b40342ca4f8b88ca11647c54fdd837e052a74bc2591d2d36fe66b82591b7d3e3e22e8fdc94cb136c26f84e114c913467c784d1132141768bb8362a05f00ec0a84f8785b6273a166c01f059a0a1a6d7c20701fd369683689f8972b35bc1288eb495770ce45ca8aba96672ccc99342af90ae21b415788649aa740bc0d34d05934a0acc4ff4ba3a0ea36941e790b093273e1c22f8f96898b220c79f83cf098925465d1895088970b1c4c9422d84a234120f6c1ed045909ce12982728663196419841938326112a635c5711aa50cd62a8833482ef0dbc0bb4c1b8182494a600c01121492a0603a8c6a92af4abc600494f851e46124a4d05d1b5d24fe3478c1a845b077c11643318cca0cc2262cba31f2512fe49f84bf09890c0e3c2830289832a044a789570982252283bc38922de0e1a668c1e903e23342837c2d1036a06cc6db4a878292051c0124a819502133c2618a8685a338cc7e881b11bb504c616982d10262464a52cca8907022962337c65b0cdd41b6107886ca0cb15fc17b4d9f8296007c83948839106367a82fc2d3059a0b4268ecd1d0e85416611e82f6a05f246c186889e9c1b0cdc167464b84b23832029d0df0c96014a814d21d1efd264e8658024912f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b0c4448a9d06ea0dbc9668bc717522dfc5e48bbd20d614a40a6488986ea0dbc9668bac90bf0e9c289461790be3f5c7e886311fa90b064ff83611235060630b82c1030102fe65a82f9017e468243bc2af104b18ec4b547b9944618ec43b4795a5020734080479180622cda395c1b30d8f119c2ccc0330d8d1366147828b1e6e3b6426c8f46867338ac2338f8c831b06342cc833888c741c484384631cc91c1608883208ce314842d745f1a7ae11fa2a0c8891cc90e762a2900322450c0e97f80a107390bce19b82f30f7223c2179c33705de2eec01242df9592464a16ec93312690a6e9e788f88533467412e825b1add08c688783030e6d06ae33882f2834b4bac1794009806e43b2000c001051e0a247e28dd91e6a3bac2a280091a9600a407b93010d721e7496f8fc2801300047e282891dd615141478dd91e6a1e547d18fc30dce4b7c75287930fbe43e439540019f863ea43ca8fa30002376479a837905163bac0048fb5079e0f2c1e08d4b1f763ee4084897501d63a9414a89988013315c1c3942d0712078432d82f52609000600088251a9603bc7e18fb50782011c7dc40019f861e547d1800104ba3cd2000c8251a963f0c7d487951f462fb45f580010012099c2f88f351d4a1bfc38287070a521b9435b87910f3a08c4119829905360b7416f8fc50a2e4b7c057853d0a8206940d54009904a01f46a540019f52002400080ad0d621c042f8c7951f463cd41bc82bc835706ac2f89130904b3f1479a8fa901ee3bc47e047959f861a7c6a583cf1f691a7e135807c83db0234025801103da0704336465789f24c4a303c26b0221139e31d930489ab23e41a58960889f34546c7444d915e2e7c53441498716108c4124005819a05240028fe50b62301c80c8361033a379c01883cb200211340778213015e1ae439d83cf0742357422b807d0316041c44e444d829200147f29019079e35741e08ff1008f014488f4005808e05240668ddd000a44ec1b0862d033a3ce427a879b0d6e02bc0778b6b01ee353c88980f3223e109c02681cd07e60f8490d8827089903ce64f86cc808f03340a485b10c5a06740238de50062098c7fd8b6f1dee44ec0028361039a11cc869882701421544251868701e61132023c361052205242d8800522760d84316819d0c0e156c3ca869b079e011c1318cd900fa09341338dc10a5214f42f586570945011e002913b02920d8441393b1051a434c0e6847319c2113c60184a30b72139c28384d5089a011c22c8ff4889f44ec0028473260e33840a4844e8c0f150c29f8149000a44ec1b0860708ae209c86981cd09aa338422c869f089a2fcc441c03f13211a7e5298c031fe9181e2a1853f008e1356002913b02920d8441390d3039a3fe423980a1089a4c1c227cbf3251628a460e817a808f05242d8800522760d8441390d3039a11cc6708047089a0fca023c62d033a12945f984d5008e2642226c47318064754251849926d1001689d814906c218b48078fdf000a03346f081cd159e220c60a869f0e690016066917b000a0d8441390d3039a12542c784710b8d112e01f92c084c7022c62e82631441090e5278a490b0d066e67091a2829346641b0814923061a1ca13919902920bf48c1824306c2112c30f80cd03360fca225d1990292113c8c142438b6616e41b0881b019a433a0a4d19906c2113432485bf104e16ec1858b69093e08f44088647019a0d844138649156e434c0a4847305ea112c121449f9486434c17b444da332181c185844d093e293c11e874306c2192491285910a46144a303c3610d0e177430385b9089e20446dd823d23a234726ddc5dd1486434c2054d1da1462ada227c68726a9113698b80cd089a442c6dd919906162adc0a8922724ae08f413393071be511368cc830b0442466418592c1044634746e1844d089e007c3964dc3a2764a2c2e34d1d86c2347414581cc9b774664110830a9b0b23240d3830d13e50b5e012823b05ad35fe32d9424829b15140a64d7d8b66268a609cd370a46304a697c31d10760c823b7c76f07411446131851093273cfc7c589929a3f3d1c6e592931e712efe6128640972b22e45cf40478ee2009c0234b898c02499a5b7d2d704c62c7a593c03721d5149628184ff0a492bce895929b24b9079e1cc81e6958308a454e91e48ee73d0c70f8dcb1e723c943b98f4895171cc41d04a198cfa2c9c0ec8a18950f0c248e64a0b8632197a276c58f0dc1082e31d843082e7082c2768172932311bc9604989a20611cc8ae447988f23f744a0498785e6164428942758a8a09d24a3ca0b0615240e31d8ae691ff176c5df40498a5a0122441d0db2015134626889468c5718ac4818991130e10f4852462b8c56133c2618989087a2632315c8ff120e10f442745e38c76215a2aec38b05d226aa262d249084d10d624385e28663220c68f8950845b43fc78641cb972a097c1298d068227292469741118226084c08880c51996072a089c0c5022610845438331010202348c087e7076e04ac06281110c92312494383f308ea15341f5929b227d0446543833115820314088819d06860c5c94385eb05f64fb46cd913b06ae46845b7841501b603749288265007e0a2401292c107e604645c484810bb643dc52a86031156153431584a5045a0b142628cdf15162c045799132845b03bc116855d086a) (ReplayFast.packedGroup 6 0x17522d7c5af09f62a4a28accf50fd633d41e885148b5f14742d791b7182916b619285ac865f11b4251412d8c760b3c1978a9b025a2d4a490c8110c8d07b600c8c0082e70e640b940b1816207b2480c3711cf9110600a8440832b06548d448ef838202c455548ab9fee22aa44bca671aa921161a18dc489ef13dc23f400f8076003a1f2c01907c9122e284848a8f43005c7b545e18442088c13f883f059217843d0483b8b763daa404c18b19951e8611194190a260ec441d467182220c6a337c53b1e8919a67c983cb1ec5135626a896e85a341bc1688de3035e39022efc66f11ba12820cbd29b25fa065a2c4c0df241d15ce06f881a8ac70d84477451599f60f2c67844e98a1213fc51f44d9a23e09b2259c02f187a06bc0068140808f399c0238cff079e3a12156c3ff197d069628f8c64808f06947428e67078239b431d8046834b3a140d28e710796399a0d2c07d04ce38c42598e6d00a2447c0839217055a38540d28b971c39069603e826b04ce12cc7368051223e04340848e4700720a2472b92a313362b9ca0a883f034912ce74283c11ccd12ae133807c893f0d1c24f44a79a0a21f224fc997056621aa245c5df19650ff6239908c8737163c24542ed84ee4b32165c80721e5092e267892082e7087c9884127908a28b4513409384d6463a001c003025626ba001c0cd051e000c145803b01720b2c0b990d709d2143c4c4822301264604093824b04ca09ac2828e8d07360bb41fe849f1d990e6e7d29027208a0e6c821449f893e26b469283cf1e3d127e4d68f0a87fb0ff475e89ad1e090ff61cd83cd084e0fb41fb8f190f4242821cdc51f0726087c1e78d0d0a5229ac6ce858907390bb67d78fbf079e351a125c08d21ae13a44c4907723be1814312824b05da0e6c7a18f2f1d3606347c3439b898224044978d4523e90bb6982900b1f9e403c7798f9f16ae18dc49a42cb8626463c624933f04d30c4c259907282e7033414780030172143c04981390c9205cc7568a2282e7069c4689305144605cc0ae89da8007000c596418d9ea63cbc1928ee2800702e400182650446024c145803b031a4b348bb91cf1c520b2c2b982a9240a03340f590d70b6a44f45be8668831b063405c800305160a3c134831d019a4fc46cb426984ca0a2c14780cd1af6209c6cb418d8172000c135828f1a560a3c7aa80a5079e4552001c28f031a0bb406691031ea2020422b8c49051e0a2c59d933f007604042dd882720e6460c1348ed923ea3ce47a184d90a3e1e4c3cd90f90e7209d400183a084d309a479942ed819a00ec147818d05da28847ac8f2701260e6c0a9812b1e9e284422d8f5287370a3c7ac85851eae14741458edb08ae3d4c7a58bdd095619c2176ca2105160a3c17683c516750bb61cd82eb851e1922134cf471dce0c940d392c9139d063604992cd019a0a2c8e780b904460a3c01d91810102063413482eb104e19242db91030ae611048d7817a85d70634134828b051e158a134c0b901024604093812b18920a2c8e7829304460a3c01d897507fa15cc15491030b6e44f45be8d971f96410477684a71f99063605c828b0126431457340b9a3a2024c145828f2146140c05c90dd04d2063432482eb06360bf430b889723ea27ba175d3fd231d09a685185030172437427f807d23a2024c145828f011a0924324826921160bac28289ec85d701f418d82fd0ac509a6040864908ae01f46cb850513da3b4474583cf0b4d02e6851851500fa4744049828b051e0b6424f82690a0a02e499f808108ae0bac4f68ed11d163a1c01683a10e621b9460b85a685d70a3c24f8269017235ec33191d10c924604095808d00fa024c01d8bb517fa28045da890117f902e6145828f007602e48da88090cb6196417c926b138109a6066828f093e0a2c3f190a309fe290c13482ed05d6140404980b100764604624808d02561f048e78acf071a078c376866514d12b3e14580b1051e127c3f190a309fe290c13482ed05d602343e08659239e46040958c490a02024c01d8a69976a0fac9f94a4399420e2483b933f0cb64ef224fd1d105160a3c01d8a43093e0c2c53480cd267e367a534c07d1afe03342b1cd9711f5127e52191d1051e17749468a690ac6127c6bd4a698076489c5849072948747441478321165a290c324856294870c842ee80cd1af5158e03e828b051e03348c08d970fce158c01145a79e623e6477287a31f350e6e066810081270334147839b18ae288414580b12302023409281270b4e290c8708a570432024a52bc41f0af5290e8c08125051e315c1458c9f25420bd46c386cd230628246cb8fce8b4f46040938125011a0a3c1cd8c5701621a3488082192012024a1cdca2105160a3c058857b2542033420f9181010202345bc81250256049c22b8a4325da159c2b28cb914a617ac18c89e7229e1454011835f114a310431987a322421e643c285a70b060e6c7d683cf1f79294e5048d8a94870a2c10c809321c2402452b4a41863a0c8413287f094531cb416a4a21825226be06691808cd3460418e812519c5191632d86630cd60522058c0a50b52317c058837506de0a2c14780c5259a1984334864506e22f3c5d48bc116fe2eb431a8325148124d619289ae91130c944cb414d998e18cc66040b18ce619842bc828b051e00ec0a680c1220602c20a6c37321ae)) (q (ReplayFast.packedGroup 6 0x956013824d22fa097c128803d051e3ad476992b10516113c74486330f461514751821b1526384a013c24d004e45e412a8303064a375c147828b007a3e647478ee52562151415a85a70c66086c549864a864b0c0c7cc83251d1e009c126917904aa305439d87350d961ae488c83270c96474489082b4864f12cc0d788f4864b0c0c013917904aa3e6401682891a323b92181c027079e45e2130c58f1949095622b802704aa2464130864b08d6118415a882d064a0c0a130c027049a00fc8e882b508be20b44c8830284ab098412a8e9c86073a5c7c44027849a340c69c8257123234b41818d3d23a2192c013845708c234d469983258b1e1daa013cd3b1a7209341818d3d256200f46df802723a2192c69683251d1e0a2468c8d16864b34b460a873b0d72146c0d78c3d001a1662181c59f0606192c6968d3b064a335c145828f1a2e45b474743259a0634e469d8d2d08d60e4c2948c150e621cdc39a878522320c9433a8d170512175474743259a7634b460a87310e6a44641a98d3309f616143c68d271d1e22bc144832322d6345a181c24d1a7234b415a803f064a34ec1938dbf182a1cc439a911906060d4e69c8d030a52079c68b828922423a3a193c28b051e086c76843259a5a117c181cd35132234ca15acd3d20da3a8211dc27d0049064641f823b032108be1178e4884e743e43728272845f0ad46778e530782392c01c8051045e01e215ac3cf1ca50a362328046845f39247298e7301fa394c72a8e21051a011c724851f0c7600e403e824d0446181c1338e332546383c2f78ae70a520b6429e878b0f1e43e4372911904e608bca158e19052639340c892fc851b394c15a828d19dd0ad615a863b183238cc9518d74856b18ec9ca82b50442394c1468cef18321e5c0398e3315ce177442483bf0816007c05b80db26ca0784148830311ed0ad629191e919de394c146c3cf1c91098e31d93e684b323541a5889e81c709dc376866501c508ae13b8fc8832309fc13e91ee81c709dc071833f0322088401281f7846e1d9205fd39522ae0c7c32d80be83cb3e0479e930b1f09066e07e860704d90536045934a81fb03f40a6822b033600e40a68bb700a207945d5837306de240c03c41e58d3e053407e822b03370f3c552414d8ce619841ba836f0af24b340cd828f0ce6198407e814d0af21a7c115837106de03041e7941515590536972819b014a16a4145863b051e03040a6837306de2b9c5f8419b86ea0dc49b792e50c760dcc1b78ae725ca03bc0cd80fd153a094c5c18af701ae301a0cdc69f0ce619842bc837506de07dc966414d953a0ad45c084a9170503f607e828d01fa0dc4610836f020208ac07e82591736330428f837506e24bf463c828b1626022c61081e5033a098c3c8814d08ae14ac0cd828684b309bc07e8a9d06e20dd45e38c21052a096405285a911122f9215aca9d052a0dc41ba882911122f4a12cc0fd0521050e28f8511224503f611580fd00622f1c54e837106de0a246608b9b0a3e0ea437b90f90d6e1e4c96b92bb163d03f61478b1281eb11ac0f740ab8b9601f203bcb4325d9018e56491f9113501560a180fd00aa09641e8806324d6196460d8f6706a6327c52d406387a2018c0668df880c701547858143205a0bec07e825907a20c947d988af0a820ad4193908720e2160c732811f08c6067410e9083011200bc63383990d861b1402086e50ea61acc21b80ab01de033c03b8d8300c603d41cb86fd12b90c961e880551e1603f40a1902d064a0ad64af8f67056a0a44060886a856b0ac415a899713c2208c4f54541a56200549b243d181fa01f412c8e651b06050c81680fd21063d9c12f88f9036641fa1e2d0a305210e5e16c82e50db1096602a8f0b01fa050c816803f229e474463e8259267e3ecc1928397011a2aea12cc0fd229e31f48e880551e16050c81682591f660f141928397a05a41fc324863513dd096607e805502860a4410dc0b901824cfa02ad0790d3e03f41458df9028640b48418c41043639948a784ff252a01540da907e80ab360c6fc8f6701ee097c27f822b11f2215c6588ccb26fe015210dcd83051637e47b380f71bf2050c81681af0272360c07e908304be280207ed083049a09941358f671d86360c021852901fa086c149870284371ba478580fd04d609641328ec3049a050c1458139205a15046fc8d830056420c2948043043631041e89069015e1abc372925f05b21bd4830839701161a5408e811f1cb23eca37ac0a10aa20ffc8ea8af3145d1ba607e826b1b06420c1328ec30a52010c7b3824d180903f684182651d8609ac6c18f6701ee03f46fc906905163c2c14a83650dd21bd451042599cca088c12c822b131241e250dc0c50005262601f860108e626243228a4084b3050c324826b1b063d9c732822b0c0e000c6fc80f70286421c816887d0c6a41fa0a1c28902861a7c6c1414382863b0c132805f143631020a1c28f1bf23d9c84182590a52010c0a18f0a94431c241f69060873341c42318399023e2b6a500c8f91872215a395c51f0e55270682390bf0c6642f24d7c9af036606c46f649af9956411a49ac02f126926b66b58dab0c6636a24cdc3f507e6107c9b34935805600cc66e492fa2a640fa245c48b0a25235e83c863320f5216e44388d710b51fae4338c9308ce42d22eac6330a3a) (ReplayFast.packedGroup 6 0x20a661f84d3188d203e18487570a3a1384588470786121c1c4078b03188d205627084df26b5203e38383090eae0294623803123ae325462383f30f831e9c63083c1196d1c1e22b830908ca116c23487c10e0e30fa3e0c46518851c1e0528707185e1e9c1f94707966a04ac38383c918991d5e6298caf061214843d18c690eae327424387a718fe0f5c22b849c8f4f121c1ff8a648eaf0c2422f84330eae1cdc0f98cba8f4b2e1421947a38782330a3c7cc4d07922aca3c4c4dd09b607cc23289c287af0f5c88b8c62869f0de41a7470797b62aca365c8b91b150e96232846b16910c266678789074a316418485cf8b9e0f521d2ccc916420e9456e83cf18b10e9666483a50f12138401c805100fa09ac1338bd1181a2dec3738ba718b2174c64083ff0142154462a90990cc2447a2e9cccd0b9f43c4a1543a598da33241e08c5886130fb464043059eda0c1215dd1bb22520c6a071c9b3110e0a4c07142a78c76038c4dd416582ca174a071c2bb01be038c03e8d9b054e1e8c31d80c52272332c2108a85186623a45398a6127c249e215dc0df01c601f46cd82a70f4618ec1bb88e90612250a153c0e30c76260a0a2c2bb1191038e3d287a306ee05141a182a70686038c31d9414854f037c10985f50182202436541458f4a051415382670be90aee17f89d4854f051413380810f4a051411b823504720aec06f87a306ee088c110826510360a9c15a80c501be088c40d85910b1a08848d08ccb074a46ac5468290854f182455f849d23d64094145878f14a9051615d87a501be0a9c2e78289028a50322e7cb250b9e492412e85cb01be127452a82231035173e32e866b04d6182a15dc7a306ee36143d282bb045208d418e82670b9e42bc8f145cf8b9e239a15dc7a30f4a0aec592866b04ba0ddc3d3831c85771e9406f82a70f460ddc6c2824d01de0a241458f371faa3f1c6ed8c150e761c1c15d47a78446088430392671969173e51a85cf14e91e8e3d187a58c7626ea3d1c7a317261e8c34f8cf305124a8a3d1c63b148d1e3e210913883eb23f44c0897903ea26123c6c8270a722482338c0f70f650ca60be832881fb03f4338470581fa2622096c0fd02590e6e07e839a8c8b03f4322470381fa4dfa179c0fd05e51bf607e87048def03f480d409b81fa026a37ac0fd1825052607e81488c0f03f4303447981fa11e2088c0fd0221157607e855c8dd303f48c246df81fa383205ec0fd01791b6607e8a9a8d9703f444e405781fa015a007c0fd001d1b1e07e881481d303f407446c581fa274a27bc0fd09ed1abe07e88aa8d2b03f4469468381fa23c219bc0fd066d153607e854c885f03f4217467581fa3222339c0fd24e919b607e8a828cc303f48b2416d81fa05b2325c0fd1811175607e8e768b5f03f470145a981fa323a2d3c0fd190d161607e8c828a2303f457a44e581fa2aa20fcc0fd03f1138e07e8a3a884703f421144bf81fa26aa259c0fd135112a607e894088c703f4466444f81fa203a21bc0fd0f4d10ae07e87a487a303f45a9439981fa1b7a097c0fd025d0e5e07e866c872703f43e0439181fa13921c5c0fd09c50dd607e838a83f703f40fd4205897e30ac1c88a71099e29ba0dcc4cf040a27748a381b8851b119c1464193803e48942e3819307d50dce0f893ac826304c48d34371841210aa1b7c8a52026008a1a9c56f23d50c9e41b87b8864b07fc901425d80260972186c30d0d050c0e1328223044208aa15ac5b90b6615ca071c0df01c5097600f8dfc84ab44541e34253905629320fac4cf03e9094624d85db24c1093e1448298845b00541639072843715fc13641cb823a1b1a0a2c26d0c02066a05fd2fd07da0a42013c24d00fa009c10d80b9006202fc127814504a6072c1168d19051234020e5c027043602fc05c81cb045a305439a911909ea18dc6874145849e02fc05c821b004e094468981cb006202941268c150e761b2c35c8255089e474467d91a5187a00340a24255982a1cd488c912084a3009c1278d11017e02e410d822d182a1cc487c83a90512348a127c0bf043602e4018802704be03dc128825504be094407b824f1c26072c0d78ed31762305212dc6330b5d09567698c150e761ae498082891d11093e018824d23a23b4c2278c150e761cd435c911926023a241449121039502fe10d8027049a02fc12d825f04a224641278e13007e4744227845f1d962644763424f827211ac88d844f04c23b2a05fc21b004e02fc688824f1232095467d846b08c2113c6d382611b410956126803f23a2113c22f8da71322368205fc21b004e093412e8253123202fc673803f23a2113c22f8d0d1322342a05fc46b08c2113c68682611a1502e610d8027049a02fc12a82b504a602e466a846b007a4ac422742b584aa086c05f8027049a339401e92b1089e286c2358cfa84ab086c05f8027049a45f412f8251007a4ac42278a1b08d6384a10dc0270436097c1288ec08437009c6c082531a1102fe013824d04aa0c0c0e582b50172339467d91d1045a113c145821b21ce348a05cc0270606072c126825d04a6246466a8ce70172086c145863b016e030405f8b3b28290c0e013830304a60a3c66a4303851e339215ac255004e093415a8ce5007a08b4958844f051618cc8b38d22856b0954013851b04a62e9466a873522320a2c11691231a01))) (q (q (ReplayFast.packedGroup 6 0x171c0a783590ece46b2212c4a1107612720a7c28f029e18ec22d863f0c7a16441fa842107e610942dc85dd0e5e18049b493cd0cea03a452744258c7e116c2c884a10946179c59885bf06c219d44bb414f8a46053a0c9c63f0b220b549d48192829f0a3c1fa83f30c7e18f42c8845b084a053c3978817084d053e2c8828f07e61c942e3846d029e134c3e1801f06b24d92269c591051e0fcc31e863f08b610941b082e906b20b5445c91be88b70d6496e443b8362389a219c57f048d064e00f83eb241214040c9442590660f846c8440f903208ba142cd2f0a720a1428943dd861619ba004c009247d0f5e0048dcc83bb00240ee43d580121a9a1d2c0090db90d96004878286c318fc31e8374869f450c1f941158696001489d8c190a460d3c1b08115007e000c97a92c305222fcc050855107d61f0c8ea882721a6433c924853900ba20444ad434f822a0d2c00183f28697033455b430997c241ca146c05104d9082e3438bbe83b7128c05541d387fe1fb208ac0c30229050669484251979045608a8cb106c2433a08ac07d00e6084c2b1410b822a038410541059b6a364a055c8670fd60a3473c40998d1a16e46be403b848a019a015c2e522910026004802b189a0c241478c110fa6042c62381b317f22ecc1458b8b18a6151428b86370aaa423c1a7402b80560f3c01d830880570c24015803b8f9e00ec1f68b4d18f600cc6618cb708ce02aa015c30900561df41f68c750b9e32ba015c0990056041455c87d1153e120c01d8ac30dc6138454c8461157a02ac56b4105805612ac18487c716ee0fb42e78b6c80570c24082828b0055041618487d5179600ec1f68b2b177200cc0558467178500ae184802b0f8a2e841f685cf172100ae18484dd052a00ac3db83ed0d4a31fa015c51b04e64912004c0090a460c24147803d0b3e19540e981db0c9a0bec60c92b115a60934145802b158e2b445538aaf020a2a7c5518ad704c21c1429486c30dfe1e2c3c985170a8a2b0c54c8ab3057214f42aa8461023e00cc9a8834b028100ae1b2830900120a2c01e8ad30a460a3c26e84df0056115c1d28c4d188609843b58b890b0230fc08f843b0eb61aa438683d516b22d549678b6287ab0c24004828b007a4ac412680430a522ecc9a18b8a874b00ac1b2800908c20f3c6548261193100ae015836586ca00ec08583cf16990d9600485230efa1c14207410b80762cd2015c02b189a0c24004828b007a2b4c6218b6717662e2c1308365187e1bac3ac91fc805700ac18483cf0f9e330c055845a820b0c24004803d15a60a2c54f8aa7154609cc56b403b861200ec001810b020a03041c5409989b610cc18483d70212134c1d28c3501320f721d2c43306120f5c08484d3078231ec1ea87450e7e20541d243d787ae1e3a26dc7a318a5134e18483ed0865116e1f68c7a88671f4c1e087ce87bb20545b38c4d079225d455943d787860f0456843a592ea2dd2184c3f524e6107c26e84db07e60f7c53f40998e821d1c1ea400987ae0c24383800901322bfc623846900062cd204cc0090e0e0f5c1848465074a000c587400988b60024016876f01320c2426983c30e7a1d4c21983ed0f3231fc1ee828b1741134e22d8009005a0c242908a8a88b702641eb830915fe314c22d8c46801302641eb830909a62bfc6298c470012116e8fb83ed186900262698ab3188e0f5c57f8707061211a422d8c43166a002461f44d38e0e0c243c484d308ca117c1d28b0315963254004d25b0012013402588ee89a71e2438384d30eaa000c5a447559976026401980ab0f79134e3c4830909a600cc3ab8ad7061200cc3ab8707198600d418480330eae0f044948c6889a71e24383809906121e940018b4516a21d54269876d16821cf41e083d516721e9c59e47a580062d323c4c3090e0e0f5c58d8b0f152a119426987550ede1db4019800712ea2ba440a8ae28e0f1e243d287070f5a03141eb8b1b162a0c2426983c115c51eb604c83d7161e042456547a58f1202641eb805f0f4a2bfc59a810b020a00ec6cd838a8f4b0f5c18487a50f5a1f04232845f074a2c3c64a803b13211f06016809906121dbc05587570f7b0fb463b47578a421d5a3d6c02d01320c24581876f01560fb463a47a596a232bc04c83d7163600ec082805f0f4a32746cd90ec8f4b0c2465d8465005a14843d247898f121eb40b787af8c7623423d6c78900be18ec3d68bf902222ecc62684db04be263a3d6c02b061204e41d2852109ba0e84398875307864bdc3cc83cf19851e66184852107421cdc3b8809901561d5464a8c7718c21e9c6514789827202641848707074a00cc3b7810915ae02ac1f68abc8edf0c2429083d716362c3c3abc76f0ea91c1e04c83d715fe042455944e1805a00cc54c40aba6e20f5204cc3090f6e14741eb87bd0f9213843e984d30eaa1eb43b687710e7a1cdc1ea83a1221e1ebc016840f01321f44001812b0155138618484650fa50f5e18483d70f6e1f2431887890fa50f5e18487570a3a1c1c270803123ae0e8439b87710eaa325418487570e0e1384018851d07421cdc3b8875507ae31dc3e08ca289c30c243ab8829101e30d43838757014a0c2462387550eda1dc40038799263e2e2c41583df09c2136c532843d14bd20ae050855109ba136c9b391d5084230bc446881516ce23b44ba806b1565) (ReplayFast.packedGroup 6 0x3a5479e8f2d05b6312c1188f7d1eba0c042368f7b0246199c38543019a6e0c049128645130d08c61df85bb13a9079609c8f85205207ba0ebc26b1e7a099c1358f7f03ca08c42c88f7f0272075c20c845708ba0a3c1448dd3086a3e0c77086ab1eb911767bf813918523d345af8f8283af04540a785bb1e9a075c0d98f7b08ba247a0f2c1e5012a04540a791df1e9a06cc6a942319eba17ac7c28f7f08d608c4259c6311f05123e251807a88a3020459182448877062c084929c882f50b4982407b80f63ff47ef407ba01e22d46ab807b1bc2042414783ed0516000c7ef8fcf11be402c12286370066119c076407ba01e3f7c018900b00f603bc77881a5224901ee45a8d57007225d4472805109b201ea0e1d0fd082e3e3a0dfc1bf038607ea21ac43b1ba510ce08a8a2a87ab034c1ea43cba20e44da1cfc433004d0e3e3018d948673006c8cb424f84262be20b1c163215509265669122848b38d4721824f1b6e092471d83cf19da091403e424f9c6a092471d8e43079e33b408483c117f638da124ce350796390a122ce3500623914721826700720f0471f8e3700a2485c12283ff055a39041db8507086a120424790991c7a198422c9113182a4cb4012873109f6046457742459c6a390c722803104ce0f0471b921700a238fc28b8e390ba64cbc34b83f708ae03bc2138cbf076e432495384350b82214a029c5f906c216cc2dc856e802f093400b8a7d071e1f8c1a88540802f005c126802700a60914124835d0d1e15fc1a88d8c8493005c013824d048a15c4347942d0afe13fc0298bc506720f7c4ab8227229e46ec1cf801522c219242dd861909d229e445e8a10848b0934013801700a61a3c5e2833900fa09241228011003602342ba91cf049e0f7c56984f709660d5e1558a10849f0e241a1824e8673005c347910084ab091401340178d1e093412a9159004e15e48e082450aca29f41c78523002e279c9414255849a0954013807d0576445493d42bb862a4e5414782ba84ab1a3c19c824d00fa09540134339a2ea109a163c4b508a20bec82b8c9f23060b1c19c858706ae09f4935433985f6415c228918312e215ea163c2fb0672114425a905723061d0c9508b69044215ec01282c7083e2b8226ec2fb0442099c5a344b5a5420bec19c84b508a2415c5f78b190c760bec19c897509b112d691a828c88a31a3419c82fb2542456461b85790aca279c2288b69096a33841108308896b0bec950833908a22da48ac8c370d1a15e42b289e7265615a42bd800f193e07345c3835715fa22bc3574451a2b20bec61b863b0d1a15e42b289e725424cac19c811504461064110858f08a209b499e911305961272228c2fb186e04548ac868d0af215944f391c10832163c950932b25de4ed424c849c86730bec82b811506721a349509159186e47042bc82fd0aca4ef44f382a086730bec82b830a8657102c17e41d788a2293c8954153807e106408a815282d31dd43bd87190d7e0cac0eb810282cb46840b48164801f02ec06580cd001e12d43468579081a30dc26e863b067201fc8ac8c9f0aca1e84804852f05160a3c2aa8a7d125a44ac013833b10b1155618d802309aa04049dd80268a5f23fc9bb43398d1a15e48ac8c9f0aca1e8480483390a5e18ec3f68c41114a155414780228aab21743198d048a5f09ac61b44b58c76456464f868d0af215943d092a10176032c06683ed001e279c2978601273e362c690931d096a14ce10289e48a5f456434685790aca279c64f87a1254202ec065800f2656127447f844f8b1e106219cc28f138d0a862c8841881b30ce47b040b984ca2922007c41f0aaa006c00c80b9205e003c04640b98a66113c300841f0aaa006c008863b17f64454150848709360aac05c828f01b102e617d863b082a029418b83150172216c5ce40d98c920aac1f68415014a02e464f84b50a5e033432480d9040a16aa297c2fb0632281c46489731302134414d91ca8543107c34682a0889f14bc04c868d089e1064346844f0b7a268a2aac68d0a9f2dcc2bc4533883e445431d8bfb00cd14be20f896689c7198c2ed86e8889f113c2c785690dc10ece29983b308820092270c04b08250a3631d828d09b1137e51291ee89bb18ec00144db829e299a125c84d0496223c2618892880b00dc92d86f702950dce24c840506e5134e15989cc8667148445f42858a460a12173c661020e043441e8682850b053c2c882e703be0784142861f05aa269c00f85890a9e0ccc2d78290850b0a14199c71d27d90a160a7833309a6191c2c8814f13fa1a1c8668589063a0b1c32e865b0cf20b9c0ef81e10cc216bc20a81e303fa045426e823b050a136c13f85130766128226ec14f13fa1a1c110832089b70c8499f831d058e433417d85910b3e08ec14283a304fe178428983b30a5e326c27887790eea1ec43a58913016617cc49d890d0ca647fa269c33305ce077c0f085af0b22269c2c4936e86670b9c0ef81e10b5e053c14842e78b22053c26990d50d060b9c30f81fb0666136c0628cca89b7311403e44d3818a03742c8814f13fa0a4438e84d30c3e09fc28984db0d0e18042718d8a89b70c741908221107d134e0a782910b224dbc2c480df1745116e00f82c7050d064e189807c829f18f40a7883b0b720a3c2c8863f08b61cbc419835903260fca0a7c5910a46)) (q (ReplayFast.packedGroup 6 0x1d428391708aab187c1ac864283230bd45758191115d0abe459863b055d13ce36c80e10dbd0a6e040829a89a3246c44f82ff122d11ee31b893888e3196c78b413f919e04fc49241c383860912224c8c12305105e21083ea882735e40b78e5a88230314213440586160ba21e3c84106c10f0e0408a7904890ea607580348673121c19c429b8b4a0a6c0234345868a44121c8c68f0b5d0bc61c883c3079e3eda16dc41107da104a15bc2b7043e0a6a15bc21f12d618ec03f84d1079633e210fd23112d50806008848a8013057400441dd83ba1c6a0edc21303d6036c06e80c8809f48cc49b403587ea1bbc1e39113006a076c3ec82010af601e4027828f09e6105a100c3c70dde00d403c804f1a420a2c35e87650af64b320edc69f078d042e28682c9050d027622b81da80933484202400180be00e4255807d04d6312c00081d70a1e444c27981a7082e288c46884710c2e277a000c07d04d6312c65084ab06a2012455f8f6d0d1e24c469085950002087c8088a2313d6249c43c8a2b103e0802024c09d06ee12ac03e826b051e0a2415b83511896328401380390216012477c9305149e128478d410b84d612ac01c8f491d420ea410b8d89021602c408384e505b60bc452788af0942112216dc6df05b50ea67508f492226348423d82cf05b7000416d89df0b82245c53689ce809315141d4807922263484028847b260a3abc6f48ff30112012223dca2905e10ea61bb80ef057a1bfc1398ecf1d5e12845279304856f009c7cd8ed51c123c8414a83a90112151437980490e02426c15b805101de447a224d0f508f626744de8f9088171514017932c824701e40918426813b01f413584ab004e3e7476b803908922afc04e8f6d0a1e3284347893100f23484147828906a2460425f80511c163c8c0238001213a0224017811d0aa90276224807d04d612ac8608039013a17cc1808a4f0816444c05b8b8d2772275c84383c1213917ce03e826b089230dc573901c82db20f4480816c813b01f41358449184a30dc80e828920a2190c573828b0512088c135803909560c041df81912226027494e8100889301f4135901d095600e485d844917ad137e862827909bd1126111901d1f3a3b5c03b84a1149e105c1448f23052a2f5407584488bc318ec45945d385fa01ea1dbc63b13f506fe0df808c86730ed41db8509067112362e9807a884b10942f086ee884b198c24684248bc304542e988e1104e11cc2f085bf08ae05ec20a863b0212177c29f83430be625348f189368be7091473a85f31fc206c46ee45f3878200cc9968ff08bc3196c27045d38cb613842e8c63b1ae90c96923926e860f0c1c19245cf99f603dc6de45c19aa2069a277ca0d123e283c50a86130cfa13ba2d7c8dd0c150a6e14d88ac8a1722ec4ce41c9968643220c7c82f06c1030e10a818f0a16030c0e445ab8a8a4b7c13987928b231b8c308432b86560c2a061c0c30005160e007857a868f27ec1a389ea846f009411b8a4c8aff3d947118f691d2207bc7944471860e1742085c415021507de00881f6834b00c40d243e580260f92186c5bb194d08b600f822c84130824186439b88da0e6a07ac47101e90bce179894a873b08741ce457d86861e522bac41d1431158e31584d08aab14b434c4541842e2962297c2fb128d0e6e0f8839a89d30004928804689c719f494444e1825a45d226cd10d20091326001822e896b06c412444b3884e2204058448ba1961fba151c1f1054511a691a8d8a88bb4bbc6c544358446122a217c42126cd0e466a18d48871b020408a852a870b020410984628603177442442e9894201ea171c12d1ed90aee343923509c62b0486341f9826a11f20ebc12d2545073e403802501ca0ebc1718412825b085c062857d02a6073c665912901ba036c0eb812d071a4e5432c831f03f2009c12382e5228107e60628153039e15f4665912901b6075c41241e599ee397c1e78e7a817f02fc1f9412d82a6332c89481cf01b6075c8d082170c760d441c281e5025a0ba42178315002a089c27f81f914a507961c2835102a6073c06e9129162e18ec0f282bb04af009c4b542319d3e362a0f2c153063e044c0f28c5b192e362a0f2cac517dd075e58b863b0632181c04a92e322d21634339838527d5054e740807c825b04b406f86de8257460c03d4129995a0e9a08bc63108d22852005c1170dca0b6c12b8af1001617ea091c05109c102c60588f7c81eb04ac2c78152816b148c85140b190061a7c79e80b11c4e3d747c080b51e5a048c7c280f509563a52091cf3d0162389c05a85230072089c3cb8122816b02c40eb8e26816302d47c081e51f0a02c42378f7b1eba1a7c79e85ef09563a542168128816302d40f28f851f0201f41358f3d0bde3d742558e95006e02c49608f2d085a3dea0f2c63b08e6148c0408645022a48048c884a30a5621a42fe8390816b00dc05a8078825302c479640b580a21af2058c1d71c4e04a4058845717b502c67ae81d71c4e04a401c8f3d230242244c88f7b1efe160c25990d10f521ce40f98dd3000602c405a41d783ae01f2091ce9505f608a413681391a6209ac79e8f8104ce3a5479681e50a463dfc16d812304620efc4ef89d9099e245c06683f484633a5479e8f2d05b6047497185c3118216042c789df05863dec3858b2f1eba1b242648ad48247) (ReplayFast.packedGroup 6 0x2afc86386c6820f00fc5f040a38af60fd4145803501d6028a06bc9eb124e28ac0dc8a22814702c48348107049a419c051810906ee035c13582651af23ae408b8f0105164b846f84117857209cc37f40d7814602c47ed811701ae35e407b8df10006104c46840d79fb61f7c06b850f07120e1c2389304822f028c43c41098162028c9664107806a292412b40d781621f7c14782891d7241a48338df10dce3c02051d3ed0c7602c40a9807d04ce3f6c75c80a305160a3c7808d8920464a8c14a8379136d028e058906700fa099c75c822302a63f6c8348df127721b9c78083f1051246c49518902813711ac12d4075848a39d40d88f43202a3aac2d58ef48093000c0248290803b040411592cc800301f400e8607000101ce6dc8e111cca035c70d40018c762344000801d157e182403e80730d0e4a3444285d904461442039c07d00024a1c039863b01de1f5c3dc407380fa000494380a3020e026c08480730cc2202463940738002028c083809b00fa4a1c084805f02ae31cc21d834300e627e48cf920a80e701f40ab807300ea042420a805f13c604e4127410d93be0bfc4ff4107820e026c00e8abf184a182403e80750212043420a883d068224040b681290b2a44ac24d83d30d0e0e148de929b055613ba051c001014601f40868107106a172c00e8c25157e026c41e83410252198416482ef07ce05ac4eb822310bd028e00080a300fa4a1c00e8c25157e1cbc33c8ddf00e601d420a805f01de0d8c0c5866102ae1ee410884f10ef21b3c0b8813915f5028e04d84488003007403e8075020e043420a805f0c76108405181890e460e1c2708ca106a219e41c587af034e04f445c812f05d212841118c9127b239a44f28117000104f60d380ef09ce09143dc80ef26fa49bc4e78805122e277c0ac815b030e06e409e8b06831318ec6ba83b7032e16bc1db80a30842017c31d924b05d204bc0d58a3706e21b3c393818904122a220c4c09b021206220d5c3b72496065e04d8109082a478c0c4c343052104be45c807d00e62f343a1816b0e1e0b9a094c09b00fa0424083810d107a240454040a380fa0074303409f824e0624495409b80fa01cc0868107021201d421083f301364d9c31084b1032e088c2b9401d8956007204dc42107e602849b38025025e2ed200ec01d035601f40398075021245a42c7858d176a2a5c083807d00ea0a2403981ab003a45a42c7858d176a148c2c5826b012a4b8c46086050212043431d809b013e2ffc12780a30596020c09489110a4601f4135801d0356025497188c10b8a115c084828120fe425c1e090bc850318ec0778281260a378a140cbdf1e0e3f8475f86e720f904a600e81ab0b8a115c084828102523e52140c109035601f4039801d22d2163c03a858d176a093c4da41299c5a37547b1840b1dc5028e15683f2813f124c24a82ad19a1026e250847907b5007608483f300fa01d4083810d003a118c084809b00e6093c0d588690bee4a1c156809f06c620f4330839b253610849b3893c813f01f40848107021a0a44050866d0939007603e8107003a04240d5809b07e6108403a80730bfa17dc33a89e707a616949438473049e080c236859f082a18ec25583a70cca2ed49b382910686027c4a687d709e21dd43bb874b0f0e26d44858a2b0c72248a04fc07d250e026c08481ab07e6108403a80730bfa17dc33a89e70b4a0e9c2368665176a0f4c239824f0b3e105431d89110c7628ac3ed8a1f0f7e1c8431c409b80fa041c086809f0212026c18b88350776172a04dc1ab013621a42108cbf00fa4a1c13580a28137027c04d85bd0b6a25f4179409b8d3e32b404d8421266a0cda04dc63b025201f4943809f021a1f9c2e5809b02d62b9a094c69f013e01f403a810909560a04094934107660eee05083f28503027c34f807d00e601d44f38281004a1f9c1dd88e4813f01f413581ab013e21a42108cbf00fa01d4083810d08c64a1c0398109014620d42e583e5049e14ca051c90311c9027e03e92870c76028c3f385cb05e6027c330816b04d62b9c03d43bf8b621e42179c10907e5028e03e80730212041c08682f303160efc05180c8877f01f40c5866100e601d4083810d13ae0efc4f384db09522bea26dc317047a04a21dfc3e700fa062c0398109021a0322179c5b50b7a01f494381ab00e601d40848107021a0efc18b88350bba32b48bf85cb08920d8c41e819511ee198417989d70a72452a224c10905210efe03e826b00fa4a1c0d58109020e04348bf816d18e50cde25583a6835706ac255807d04d60cdc0a783bf022a16ec58b8107021a139431d8a790c762b9c12243378212041c086807d00ea06ac25585b90b66162405f80730522112411d827d107a09fc19b93ea889306ac083810d0c76045427285bb162e1124a0a822e889318ec53c40bf8c3e18f405f41ab8d3e0434083810900fa01d403984490b6e16fc26d881b08422c5c25585c1051216a48c18677118206ac1f385ca8b53108403e8073089216dc2df810710360434084807509b6170431f863d0b520a2422b811509ca09142f9808f06c2109447245f39b963d0c0d88d1e8b8304248b7829089b7136c341833704760a42224cb17094601f4912822324ce09ac11184ab089201ea2d7c63b11e51696210807d00e6041c08683b90c96108403e810900a2)))) (q (q (q (ReplayFast.packedGroup 6 0x40888c49003e02f4037829106c60d0c28491a10c76108405680ef08fa115424d84870d26086c618810fa30605ea077c01f08a612742518b95184a2a42056c001022202f423a80ab0c1236140ab93c308a101ce06280bf082e004c113824d1892007c04180bd00de0a441b18323068602dc2848353000203bc2e485c308ae043c236845503561b8c13682fb1d1a30ec056807317be3a0a056c001187601bc05e84150c7603bc49a80ad0d721cec09e81b1129a478c499413da1661dfc5ec8f06821f115c05e806f018a0a441b18001234218ec23b93910c02043c6189064821f02f4037829106c60c8c00080ef021e09b49778c8d21721642087c0bd00de0a441b1832305fa17848c340b7817e03140008ccb00de02f428980b70b1e1894217905d052102de05f80c50a260004665806f017a02dc89e842f05220d8c66292391fdd02de05f80c5016d03a61c78585080203a205bc0810002332c03780bd016e0a441b1810f198902de289813d01020004665806f017a0a240a592fd02020a4c1178149016e0a9c09f84cb099a2524454414b8102188c19e810fa4724a6c087413d8002332c03780bd05f6044409e828902920404311910d0679052604080bd045e04fc9e18b22827b0a4426c8362817f00040628ccb00de02f420a863b0a0e140428680bf05f60fcc33a85510d2617fc3018353022244b4113914f002243a40558d67025f009c0fa40bf818a0fcc062850d017e189c0008ccb151e48ac9ee806f0c7602f433a86930a9210841f1806f000204bc29584230d9615da097c10f08fe060423e410f8c761eec1ab40bf8a1a140405f85730a0e03140008ccb234201bc05e810f05220d8c1098d9b038e0e640ed86d508320e4c0cd410f818a236205fc501229e1404062806f017a00040a98227017e0d8c1f98551052102fe00a80110a1a14042838001018a332c8d0827f151e0d4c91e82d2816f000431d822f1ada18bc7e8816f11d101be037814b016e1804000810f1b1618ec05f8409280102fe037814b016e043c2d380c5017d043e0a580b70b6616e403780bd056a0d4c2b7812f063502de05e806f06420c740a58285000202dc0b193be816f02f4037814b063a0a1400085e70942362c210909280df001405b80bd021e0c2c09e806f084a1232037c06f01be02dc05e810f061600140a58001027a16dc2df818f105e483c1e2812f21be05ea09ec63b078501be05b814b027a0d840a480b7017a043c18580050296053c2df806e829f02f420a819707021142037c0b7017a043c185814b0002105431d914f048a0314168807b0a7611b480c8de51fc6401c6ad896b00de458a09ec0b7027a052605e85e0827b043c05b80bd0616067c000863b08220fcc20487ec821f02dc05e8005029610542dc85bb0b6604f4335856f029217840874149829616cc2dc813d0ade02dc05e80010c760bf40a4814f1082058c1e2854b0655052617e866b277a14c4297410f821e0e040cb413d829602dc05e813d0bba17dc2e9413d800a052c2dd85b30b721a1c05b80bd0c760d841ba83c50c36187c09e812f05fa0f0a09ed30326dd02de0a5813d016e1a1c2dd860b093a00040b2814b016e0ad42dd85b90d0e04f431d860b04da08840dc8499084210440a48191a7b60d3a0a4c36102920a440c888c322dd06e688a8403075e0eb415d41ab82ca125a05bc13d0002052c1368523044206a40b280b70dc6445420183ad169606e424a84a307e606ac55841b98a46163c28983f303570a2c2a940b782ca02dc197849882cb00040b240b78002125c05b939e83531284234413d8cb6052c0008421035217dc2ed813c83531084000814b0b1609b488a85230b8e10946c5414b829602f42e8814b02cf0bec105414b884206a431680bd0002105431d80ef0296031489d8649068606e40b386fd0356478c4bd41b9817a06a489d8001082a19241a181b90dfa1a1c3f493c30c761b6a0a5c649068600040888005035202f420a863b0822052c0dcd1e308a1052e000811104160ba400280ef029611d4122847d090e31bc6af8fe90d6a35620d4c62d000218ec08a81a9032e03140b3864905d206e40a5824508fa11fc2438c6f222235620a5c001018a468447083f302ce00fc0a585f114121b8c13641b9800218ec07792a5035742146ad8de5203200a436082891ded06a631d88f3017a045400086fd0aaa27a40888167027e0204117863b12d6011c06280010c5a03bc0378cd319fa33c4018851d0d820a246744167861a1a1c21080c5080e2c1400f8c4909ed058e0b38162833f0004201817a832f0204122813f827e283a0abcb1d091d04b673f8e61079e33e2087d28d0b76045422840b7816e468205ec1d7018a04b41a880bd22ea196c10b8001021e4684171817b1b16128450485871042088418240bd842e00048d08ccb07a202f431d8156831722e497740bd804e093410b8001025a075c270865b051e468466591290a820bd405e84ff0a120d444588226831344540bd41879d1a30b43f6418189364cea0b8c4a516ba213c261890682db150c98a92f282af4454136896a82a7084c6cd80c103d6071a09ecd8b22fe10da097d1fb164904a621383ff07e5046e04485450aae09241ce8793033e06a487c937b04ea2fa408d8181053a0772085c10b132a0b52084c60908de) (ReplayFast.packedGroup 6 0x413203ac63b254201d4995857b186e4564953856513ce1274889841f197e197c2c183f30f862714222841880eb18ec03f92a1193e15ec01c84ab00f20a3406a807504460a3c14583ed18ae027c84082e900f64e8451840758c7601fc9509113007212ac146807900ea01dc9768713094228c41f993610f8501d631d807f2542444c26e863b00fe15ec20f92a1222600e4255828d00f20104174807b1462128c9b0846f08ae11b41f983eb13360914842853f05220d0c522802f00ea03847ec8fe51d4e3f8c0628bf51dde0e5408d40e1a65a0efc0448f1081bf4e4c2bd409f8c7601fc9509113007201e4026805109ba197c04f40dda542182a06dd2250de903269e2874f07f1031629385291d6d030609080bfa12a0f3c9d540bda22647ba05bc0010ddd02b60ac815b0d4502ae1108223046a137a04fcb7126560dfc8ac92a70aca279c037c06f083101ce497822e80df163ca0d4001815602b4055809f017e01cc33586630cb601bc05e80010bba03f417e80b7004e45248f883630202467205bc0bf104902ae05f80730cd6198c32d806f017a162c2ea80ab0bba108c2e940ad813e02fc039866b017a105431d8321015a47c42f083dc813f02fc039866b0cc6196c05e80010c76084c6cd85f501b60374060809f020e306c05b84f2813f02fc03980bd0002027c24286fc818300046cd80dd01b60304665821300e601bc2c580c90831027e10980bf000217d4039865b0cc603046658695017a14bc31d8d9b01c2037406d819d013e031401f81d110a60a2468f80c901c5031611385011732499205fc0730cc6196c00080c50222066c10d80df042603046cd85f5199603742158f6f017d037e0008073018a066c03780bd082a18ec06f80e92552098c1db40e9817a000405f918281bf02f4039863b0bba2b9c03985dd000203140cd82230bae15cc08892ef02f5031611180730cd6198c32d806f0002162c2ea80ab0ae61774211845d04d902de2ae85dd0bce101204fc0c500e6164c335806f017a000404f80df0bea47c43768b2506c6040413d85350a26148c11180ad0bba03f417e88fa815b02f4037810106c6000431d86fd0616052204fc0730002027c24884891b15027e05680b7017a027c00086fd080902de04f8001017a02b437e807304da02dc05fc5e7035102de05e80010bd2043a056c09f0002332c8d080730b26198c32d806f017a17742ed85d901fa44ac056826d04463dbc00d839908aa46ac1f49223097502b604f80bd000201cc2ee80fd0cb6042489582fd017a17843b940ab8bf245a204fc00100de01cc2c9841908da198c32d8d8b0842124421b408d86c604041174073818a0fcc05f80c50002332c8d0806f017a01cc1098d9b0bea1c0c0e3929f0732036c0ed83eb007e2f84012844b1616106442a808d0dfa128c184812a811b01bc20c80bd0002484c612849d01fa04448a24073817e00040628ccb234201bc05e807309fe140c04f8223011a0a441b180ad01562afc61291eb068203a420b8af3016e0bda074c019247a2a42055c001018a02fc03984ff013e088c0468291015a02f40378363044a03f421080ab00320ee407482e5048e3c3c0ca40e984ba052a055c0bd000203f4037829106c613fc66591a10c760fac77f87f7267e04d42928025280a0ed42438e8d04a202ac07140ad800202f437e830b00de0a441b184ff080a4ecc210924107d600641dc817a811b01cc04f82230a0613fc00080c5234202f421780ad0dfa0c2c20293b3087a11f494d849906e6023497e86e323120ffc58640ad851210bc03780bd000202b4332862925fa040409740ad851210bc04f8001018a332c8d0806f017a12e40568baf020222bc074812f964a03be371802281d302f400082a5157e0be407e40ad885e00040628ccb09720a240508073044a088c05f91a100de02f431d828727d644ac41f80b7280a102405640b79492052a056c2f7004e1614077409f8a4601ce05f8001018a01bc05e863b016e01cc050842f013e02b4074812f15e60bf409e8363020205268ce896a827b0004665806f017a0522097c001018a468417b82410a6e052a074c06f0a12170c21780a1000202f430085ff063603a4013828901df1354a0640e98a6209048978286815b142403785c3017e00040628ccb234202f42b980ef01d1027e039842f014202dc28480bf0002031466591a100de02f404f8573015a03a61438af30291027e039842f014202dc05f800100de02f431d809f01fa1bf409782e5048214dc1438629250203a46c5412f800202f405b8073014210bc04f86fd01fa142405f80c5234201bc20a863b0b1235ec17c8287066a4a6c0978585118e052a04fc509017e00040628ccb00de02f404f8af3027a162414381498c5246ac940413d817a0bf403780010a6246ec8f88363020223ea04fc0bf000203148d0806f017a418c17b933f04820a1c19682af013d01ce05b8509000203148d0806f017a0a441a9836300e618a494d8eff15e6108409e80ad029222e40a5c0bd000217843f64149844e00449ee800100de02f420a86fd025e16142f0848a825f04d460582fb225a02ac097413d884202dc28480c5052202f4037836300e63bfc94d8af3000246842e485c308da094411880ef862e4162056c11120b101ce05b80c5017e105c009822700e6)) (q (ReplayFast.packedGroup 6 0x12ac0028f7501f60c0455f8c25074e2ca405b8037007201e40288f5b08ca14645bc8f3b0bde12ac7498075009601fc25982db1ba23dcc6318c4f0e621cdc76f800b0f0a3cac27e82230512160482f40fb807202dc03c8051006e00147ba8039016e01e40288b79006e4c2c79d4005800a03ec05b8b7900ea00dc25980f9017a00e403f8d21270a1a3c9fd8123110a46041ef84f6800b00dc05b8b79007201e488984ab01f60c0461283c1009601440268f391ed22ca40028f4b0c8618d408688d4800b0a3c0df8005137244ac23e804881f70f0401b80b716f23ce49858f6881f300dc05b803900f2014438940ef8ada15c493640bd816e00e403c8051006900de01c80b700f2014401a80b716f201d425584c5016e2de403a803900fe00dc11180bd195a4b341c8842707c2048a05ec0b700fe023c255803900f22de403a803704460144213812311ca0f8405e9304806f02dc03f8223016e2de403a8427007201e4028804d00fe12ac01b80ef02460f842ef85390a2616342c78423142503be419808f0b1e16d4a0d4037806e02dc03f80ef270a023a077c0b716f201d4213803900f2014403f84ab02460f842ef893f0a721284251843f0a2500de05b8b7900ea4b32010c65f039100164dc857f1ba221cc1e08e931c4a3dd40f78f2a8003358407d8cdb1ae2001460a87310e7a008c07791150012341c29480fb19b635c40028c150e661a6c000851b004e14f2002c0051ad6008411783fd11062d6c6b94021800a11ac0108d728003503407d8cdb000a35c460a87310ea60bec00487e1082a03e46b6800102720ff46fa88831ae6192469f8d690c6217b49628a77171e23aa000cd6d01f203ec66d80051ae2305439b87710e621d4c2f582fb0fc2000420a822f039a42b401b884b1ae6148c2e282610b8e18b46b4858109ae405c59f40f981f6336c0028d711ada03e44418261045e07348568d730c921aac3188d1b1d3212944cd891081f335b407d8cdb1ae2305439a91191ad203e44008d7281f335b407d8cdb000a35c460a82fb0012167c239822f215a458c695873522321cec35c87310ea64b7c3d984f509f603e433d87b5167d001607d80090a3635340028457281a041c2f78d7308e611b411790ad1ad2047c2cc4107800a115c07d8cdb0062002428d8d2b053235c460a932d0cae1cca002d40d000a35346b681091ae6041c2338459045e03d46b441079a9a00140848d73220603ec0028106821335b4004851b01f6336c2f7846503e61cdc3c292bd1a7e37d4083d0ad123d0016084822f1bea34fc087803f000a35344c881511ad204940838d730a462ffc1c6906324fa0122087c10f1ae611946b6410f821208bc07a8d6908b235b2084c10f08c204246b4410f800a0674004851b021e35cc1508d3f023a1662087c7e101f604e43a68d4d0012000420a859f0bde069c507927d009227cc4b285dd21c616741bf89b082134b9c0114107801217bc28d845f16c210b424090e51a0d03be07d8cdb0fc20fdc1ff80ee81fb119c99640fb8fc235c400080030516346c1178d6d1ac2119c45b8d1881df33346b240e98002109a071cc51043e020415b408780d2021a070cc9f073d035664f9126818b507c864409f85e23ec47d583c91a81024e8428c8d018231041af8611126a12d202bc57b083e1a44250816b0bce128c31d807f1046024c1c192ed0ace0d4404f811305f2325c02b409fa67e1134457854f08fa006c9b240938942120445c8743172a325c8df80c102f6166c1aa856311460c3c2604087a4c61dec35f832480df1a345059285063207842bd92a125da456403a8abf0c16107c2b289e704da4454037408588fe11f424187ec809305144f940378b3e18c43248944804311846b482611ad5002682380371fa6024c05280d5009208bc0048a7b01de0fca004d04d0126027c82786310c9202dc75a80091eaa009c03e886301ee35ba004d02b0126027c82781f30e6a446439d86b90d5a1cc43728049006e3f4c8268031183e09341358f551ade247407b80430042021c04280af00e213e40d680090465027e024822f006e3f4c1fe8c192819012604f904f006e3f4c82680932056119c60a873b0d7230640248d6e813f413404980a5027226bc0e6859f0c621924495409381aa37b41f6902b051602dc26490471dfa3d5401b8fd3209a00cc233877f0e6a446439890f90a3e40dc06a809f0e12413c14a8ae51d6901263388f54806f410c815904d0a3e00dc11780491bda411c4d784670b3200343c8404981aa411c826902b006e08bc01984670efe1cd488c87310e7a0fb481b80a50a3e0314827828b1dfa42a4974903d094a11b43dd8fa725e2072a01bc2fb006e01248268d6f016e000c6f6802901aa3d5413680f7208e024c0779036812702dc0018ded0a864bcc0b686b9207a1e7407a8021209d012601b82fb00920a647aa4049806e008c05b80031bda00dc6b780d51eaa03dc2f18003025100de01b80b7248500de06a8037038206f41cb930e806f0bec03e8075006e02dc25580931eaa410c867804907e6088c2a88b27017a11cc9668def23050356826902b0a3e02dc06a8efd0522448c001879b045e1ce401983a108ce411a06ac28b1bda40e405b8f5501f615ec43c40c5800237b4001822f0a42443c39a9119013f0fb482390372636) (ReplayFast.packedGroup 6 0x402464b404b825223144ff807f09c61dec35f806b040e36bc05281a7026627442bd891b0096107c8f387da809701fc3bd86bf1016203446284cf0ac2278413b90e1239e08d44f8807d083644246d78017014a0c2c19090d8803f295c4f8400b80a6288c0248343003e1074005816723c5002e005868913f5002e03d8017022a01241a1801f0d0e0d7400589250f7227e44b4806d0096190430e8a1d098e283c24d88cf23921b4c50b404b801625a4024835d13f21ee408a8203002e0d0c00f804b041a1afc394837b0415012e0248343140643ec3439100801701241ae811506b2005c1a1801f0c5a012c7b582030c1e187400584c302fe0d14519880d00fe202c09489e100da13ac40981690eea1ddc3bd80a701521c643b186d70d7e0ca425681b70206442408e854707b2033c917404b86860b041b3804a8017002c1b389f680f7007c10580490686014c0c1812b27fd014e00f80d48093192400fc5b9023e089c0c1809900921a1c090807b003e4ec4323917f15a60364029828b0551007e09086870c8e048434385b90b662484300807b023e089c0c18099000601242dd81150cca1874092801f013e1b140bd919f09a21334060409f8cca1a1c30f86010b7204842d98921022a16ec02480030132047c113818300f61874092801f097e070c26881c30c3e04b4145826d1696027a092c25308a60492096c75f184e103a092c111028104862dd8115010216e408f8289051e18f411381830132000c02485b302420d841e3856f01b218040c841218cd6176c2fb88dd0bf2154c13683f5156a362a08fc0030022047c2ec85db0bee37ca08fc11f078e00f404c80e907e9047e01f8049002a16ec2d986870c8e18742298013007a047c30085b9124202641fa83f30d760ffc0a883890282005c11c8110823f000c343864707ea0fcc35d83ff1b15036608880d88217005c910896a80f704542dd80808093047c34381210b76042c3978049023e04842d3807a824316ec2d985b9102e284208fc5bb193e2842085cc511421041e01f9318820b006c0fb408f811e00aa07dc06b0ae903e653c822e813f027c1af87ed0346008a077c1050c5d007e2f28015003e089c11e884881c328ac40e881f124e0a0c4f540bd81f227240fd40b7800609b204bcfe7086d02362ed939e80f3440c20a85c900f2163c046929b040a04b203cc121027e2c8c28587e505661dec2ce83810d7e1da40b7825880a302dc015c01700f201440928c9f063e0abc9188c51240e4bb40ef85670aca025c05e933f01c20a6c077850301f6116c015827d05a903ee19f8f40805701e40288017024a0c7c15792ed0ace159405e80e1193e03bc112809718a248c414d869105ca00ac2f180d1034e157c90381e303c207f403e92690af6105422d940b004a01741d184372482001c4b488db12c503be11383c5059a004c08540e1824a0abc05e8c51002e025205ec125012e0abc03c920703be31449188c9f067a216204bc125055e01e403e8c5100560ac40138a49017a310401186370181014603c82af18ae0492015c05112b2009c524812512b201e464f857b055e1a449038c5725da01f407081df005615940b1801100324fac04b92b107da4214036809f06be0dbc6bb85ad188101e608380fb00f203bc157835d12dd041e03c887706b623e207dc079055e0d444af40ef80f2005c0d387f30fea22b4806896880f30d0c00b82af06b60d741a881a702ca0ac407780bd009603ec08380791bf61ee40ff867b099e19fc3bc877514da45343ae8719023e16842d1813b23ba308c2e682c304e22bb20b2c2af06a20d741ad8909132e1fe43fd89a50506267a08fc61506da1c641b2829723b9014e3ee80530b7215bc148871d0b4e09e413d8d8b0c3a478203dc42300f5005e0b2811f02ca005c4b541658d1a15e40b2840d0ad205c4804818101c629f424d8160830305c4804887682cb456434685790aca279c0b885e302ca038c4b04171a012005c157416da2b2402412a4165a012322a0b1c00104be00220abc347086650520a9d38711a105469d8878c816f473c07483a8803b02dc00e414f816e12ca0a5c0b70795052605b824a828b02dc176413d816e127a027c0b7009d04d605b84a6825f02dc6d2412b816e4042094c0b712d9049605b89ec824702dc43f4121816e21c208fc0b714b5046e05b9134822302dc966410f816e222a086c0b71121042605b8894820f02dc3e640fb816e1f2a07cc0b7043103be05b886a817b02dc43e407f816e21b203cc0b71085014605b8864809b02dc43c404b816e211a020c0b7113100e605b8850806f02dc449400b816e21d2003c171131a213c4c540058d1a268a001c0030a4602f401b80b716f201d401c807900a20134690911309561c4c002846d0966001c25080ef0b6a0e9c5f38122800f073c1f090f2800b02dc01b803900f20144389804d283602dc0018d210b1e3aa40018523017a00dc05b8b7900ea00e4259883307be048a001c00b007202dc03c8051006e00147b884ab1d3a14b47cd80f916f201d402084b309420fdc24083ab000e1cc47b28f93221e07cc71780031bad002e01c80b700f2014401b80051f362de403a804b0bd62afc5948f650a42119425982db1ba23e6463187370e6a1e1488c87ff09f9001601b80b716f200e403c80512226))) (q (q (ReplayFast.packedGroup 6 0x15c18f400d8b0615ec20f800d00ce445400280130056208c2b5817b01961e7c8df823e802715ec03393930fd900360068e8d000a4a84033802b1b16208c86f923500b603ac96c92370e8611040b580c7017900362bd841f00ce44549fa4005800a0334002828f001a315c05b857b000a004c00780c50516286c00185c5083e44544228022801b0014066857b000a0fb417d8013001e031464f841500060a3c145803d1436099400685c500ee01740778e508027001450d8003000a0334009800d800a03140068b01088e337c1478b5f2115004e2bd841f000a0314009826d222a0a3c62080c1191a03345af8022802715ec002800f07da2d0c03b80c5014a4a8417d80cb019a02ec009911518aa088c18e889715b232d2009cd8b018212dc25088a305ba13040a4880714960acc5048499046e10a44df803702f2243a005c6d1227d001600280132012002c181882324224a8413282210ad6094c870828902aa07ac0f18021020207c411182fb00060c7444b82a31af622bc039802909464cdc0914029800a004c8048303254209940aa90e110460c7415188af044215ac129828903d6078c0108d7b2422088c0f8889708f900860e2831d028e1fc2009c0051046402490c9183000609b4025857a8017000c0028c9f0af6107c3f68e8d01d6039c243911502aa07ac03683f2800b002c0028003193e15ec20a800d20d60fcc1e9801319be0b143f68e8d16021b8c010802f22b2153430087a10062303c4c9899d0c6200a43a88a62805f128c2508457005248b48994029811215148918d630f261e6c6968f5f1d2243e437286b70052010c60b81730a52463401782d91e52079c19192dd09d100866d18487254e1282009c1d30af5002e001826d0af64e4c00187ed000b002c0378005001630dc001822300424564953856513ce15a4656826d222a15ec0bd82c700f100161f9800b254e15a400180051b160114206400580160c5c953856522b217ac0018601044600142c080130f862bcc418843508861272009c57b002600640508cb901260d7c62080c1114a264419887fc801715ec20f800b0af61054001807700820fcc17d8b432192327c0068135064e478c1a1813d05224d9c5178071012a12e49b08058801701dc00540718332266a036c4b926cd00de471803680b3235c1e789ac8097107c0c4404187e6000c136807700b2037c5a190c90af600340608c4100960104452809518e2460a020c5ef0c622974269804080b3000c13680df1b150116291806c8063327c3468096801b295c018807b001a016413691150c22031450d828f019a32340048b5f018100c600680b7001a445403a8d8b006202fc6d64031801a05ec00682c70fda008403d807f006203dc022828906bd0116014807b049a087404481a52602416c35886b90d660e54022860d0f3a1a740389123023205bc8428107191900c66c0803105120d7c2a28c4f1a3203f46d9845919f603d46d0407f801a002462b81b506f211ea03dc00d000615ec136841f222a310202cc075001b327c006857b001e0fb420f80cd01960314001826514360a2c14790e1001201ec02e92ed00ee01647bc8d391c5e337c2a1802d01f90176080833b067e02540f481eb1592211456c805c80f7420c7b2907d1d82398c78486371229003600683f280db4a9c2768004801b295c006936704d601fc03d8c9f00da02046728e05187600b414480090d9a18dc0418c8506f90206036803105120024366808101ee3bc48588083217e270404d837d1cfe220c4a8408387fa180404a80770af902066d6863706fa119c2328cfb1b4e0ff46d9406d9b0237dc83e80f71de20a24004400d80fe01ec126800304ca00347608d8100da37da006c003001a381478e8dad01ee0692006c003001a37246728c3b0c221514016932d08ae116419c8dfe801b000c0068f191cde0692006c03100060204691835f01ee022c1be8d63182a2f7c3188731001a020c79087530872098478a408b88ae116419c8f14810300c42a28143034a346407e819d08ae02042e7407f80f6375c7b28f93006209ac045807f1dc9022e7c98f65193e3a3414480090d9a18dc1be845708ca28f47cd407f9bae00c40a18d19033a493c4bf407b9c0e01ec135908300623e6485e8c9f049a36c485b80f70512002436681b5015e1ac435c87010e760af4199811b21820ff4614407b9c0e3e641268f1f000609940448db11da6247407b82950ec21ac2036c9051e11014e3898cbf1d1900be0d8802f25ad012e371817a803f27ec005c01f118a01fc03589fb13f201b403f8b4f0016012c48d80531189002e864800b0ad6023a025c07f025227e4036812f09e21dec35f80d301fe029c054819d169e231403f80d313f201b4094812f1016203402585eb0d1a456400b824d23824a9c4cc856510de27d451c8b232532278c0ae80ad0e2e0c42029c07f025227e4036812f09e21dec35f80d301fe0fdc3ba874b101620340ce811513fe27ec163805310f63ffc7f6802f02b605640a6405380fe27e403692890eea1dec35f82c710f636bc3a5805280db01fc340867d034e002c4ff4053805e04e42bd89f9083e27c40ce807f040e202c406834b058e27fc7ff939b02be19f427181d502b605644e889f50eea1d8c9a5808b01920fec1d18651179a2e7c21484af13ee) (ReplayFast.packedGroup 6 0x54a017c005028900b60028348805300145734027800a476a012c005124d008e00289da803b00144d0401b800a281200cc0050099005600288d0801f0014511400d800a28aa005c00510390026002881e800f001450f4003802a0a3c01e800325621922001c00f051e00f400a8003001619242db80bb004a006c4138223000e01241458a1b001a2da409882cf001100360028827276219242db8265001a00640118ab0801b003429c401b8446312c3458265124200340a8400f851e0a2c0058457002a18b40018007143600b400793b10c9200f408c801b05be0074625915b0d160c4c0ef81e1097e04dc2368f610e563e3200ec005002a0a3c01e828b00360b7c00584570c5a000c0038a1b005a003c08a9414801f3b6c7a58545006100268c1800e800700241f78015051e002c9d8828b01761924004801d0552286c0148003079a4ec428382a9009204540138c6b0941009e002882727620fac0bb8026805319242db8523022a2044289915f07c20014013c04f000a000c21887e10a2a06cc6cc401d8b6e148c1f780350a6e144c1f091148013001400a828f00164ec401e8649256216dc291828b143602941f680190012099411c91df0221002632485230b6e4ec400c92b100920aa40048005021210542cf8115003a043c0868203016e0bec059401d800a31ac074401990224152004c649256209342918049022a0ddc625868b05f609ac49080190012000401483cf005e3ac200cc00501d231ac25081e514d600640d980051446229c4a98a4b007100668599075213e3b243a44015800a002c145803d051e286c0138223003202ec066803700760054088850f070e0e240ef8659067e02dc002811104ce00fc977930502f500560028223002a041400e8101004a08e4031403f8e5a09a42e181f905ad00ee01b8033004e0a2c1478009016e099c00090a70a2e0f3c0518efb07da448c8108793012243e439e8be311420f2414983f70316407a01bc019004e0a2c147826504d600dc000800900520f3c77d85ab1d6100de002828f007a009c1118019019a0bec132801d0a1e02940028a23034e2344525804c80670014095402f879e045c77d4029879e015200cc00705160a3c50d8019045e3b6c7a58f530a8a00cc07e4019819a02ec013800b08ae0a2c01e828f143600641f680b1000a001c3348637005a06cc4aa4019800e115c1f78029005e11dc01b8095003218dc5af802c806f1804001818704d900be236858f1fd6143c0809331005e2b7c22a801b157500be0029151011a00941d7814e8053001c22b847d08fe049c016802f15be126c014402f800e2d7c5994029800a11fc23e800301d212f4250802501ca02140f64027804e0a2c0028050804f02d401480070016115c1458a1b004e011c319802d9c2e151471180ed005a000c6754027851e0a2c00580b5004e00a4003802f09f6151476e8ee91dc600cc350402f943611f4093800708ae00bc7b480318a3e00cc88e877e805f001c28e8a931ec606cc2ad879d0e3e2d941a64029851e000c8454027816a0a3c00584570516000c0a58ed0801f003c7a1402387c2053a007cf37048a3c9479c811d0e55003600283b1029d002e0668005051e286c07c800f007a0a3c00592b10b8a253c28781008017003c01e92b1000a0a3c0078049001a002c04781110d16036a005c005051e003c145800b002a5052010c00513d5003650d800f0a460034010828f0092171c2c781408043003c0068a1b089e050200ccf631dc606347bb8e2d00661bc43bf400b8092148c005400f800a284450d89b905d60a3c14580cd001a003c0028a1b014a0aac2cb80d6802b14141329076802300144b5400f851e003c008850f001a286c04e400f800a0a2c0078013800a0442008c28b000a00ac007d1cf086100360028a10801745cc2e340079f32000c58040058016003c002800710460c2c0094007800a01f4003802b14921fb2005c00500fa001c007832124d24bb44119115011e1fb2003c007001a019a003c00f000a0c7c0038003051243840158e8d0016003c002923100ad002e1908a4f0809001e00280030022001c8e0802b0fd9001e00c803f00060014008800701e61a443f6800b0055001e00381cc8023006400a8011004215ec20f80051d3e445445c83b902d60ef417d850905aa009c01186d10055009e00c80110af6107c2a74023882a0014348802710710066010857b083e001400c8023273222e2011c0050042000c00787ed1b1600ac8df89ca8033001400191c100561fb401180052382089c281850109fe00842bd841f1d3e044c1dc801900360b5492083eb000e0fca011c005238200ac11384ff0af6107c00784a300a500860078005063e315c3cf80138af6107c001818900cd003e00788230d1a44040098315000a05b42bc915901c6159451c816080270034007868d000a208c62b857922b2037461b83510aca279c24e82430075003e34685790ad6001400b8003001e148c55f8013004e02e43f64013801e148c55f82fb000a15ec20a80171071003e0018005002e0804113400d800a01f2003c00500fa15ec002800f104600ac746857b018a001400681df07da107c0108823042a00ac64f84bb0fda337c88a8027000d0036006857b002600862bd800f801e0014190800c8027003c00292072462)) (q (ReplayFast.packedGroup 4 0xd441ad802127aa0092001c005003e004c01e8037000600a40184003801e001400f8013001a005c0158015003200f401b802500be03dc55081bb000e05bc94082bf0e2a008c1898003119500f60078005003e004c00680170056005493187790e221e0433e8019041e002c004819d19420bec189864f004600c41b5815d05c203c4032806101861eac1d2811d000e061456d402b8016002400c80110056487c01093d5004a0d6c00a807d00d2000200bc005003e0d0c00b81a7007a005200bc50f002d00f600c806b001e498c3bd86bf0ef21b3c1a18013001a001400f8019006200a40168ca105f63ffc0ba81d9027236bc05281cc805300e490f802b06260e2432d8b69045a088411d4013800a007c0078019041e312c01d811505f6069c00a80250d02498c3bc877b0f021b3c35f8013005248540ba81d9035e36ba014c01901e201a4008831300460c1c0d083d6802704540128005003e00ec0d38019001e004c07b8aa10df2001a009c005003e00ec0d3835d189600040c98030800b0054007837700322a1c0088013070200148f140138d0a0ddc00c82fb005202ac00e8013005f03444304005868600140178038804f00441078027010d00ee1ae80488073000c1484037806e003a002c00502ad00de00280e0806b00140854031800a) (ReplayFast.packedGroup 3 0x19800f000a007c000835d000e0032000c003000a007c00780190002069c34080090072005413792630eea002c1148011004a328408a82fb01f60032008c019041e004400e921f0ab24924010802300360da40be815d07a9004601780188017498c3ba86fb00324de40118559003a034414f4009801e00040d380030032009c00a4001800a007c00c850f0076004400a806900fa000400480d1003a487c5fb802c8013003c002801f0076003400a850f0032083c01a86bf0ef62942001c005003e003c009800d002e00ac003850f0006069a003c00b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29186 : (runProg 6 (evenMask 217) (s29186,get4 s29186 0) p29186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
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
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h56 h76 h82 h86 h88 h90 h98 h100 h102 h110 h112 h116 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4324,(R Z7671 u118 118),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R Z5561 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2006,(R Z6476 u44 44),Z2006,Z2006⟩,⟨Z3113,(R (R Z7027 u44 44) u110 110),Z3113,Z3113⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4880 u56 56),(R (R Z7765 u98 98) u110 110),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1059 86),(R Z5864 u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2189,Z6627,Z2189,Z2189⟩,⟨(R u63 Z3270 63),(R Z7169 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z377,Z5068,Z377,Z377⟩,⟨Z1401,(R Z6064 u98 98),Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z6764,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3546,(R Z7446 u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z630 15),(R Z5294 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1631,Z6298,Z1631,Z1631⟩,⟨Z2912,(R (R Z6845 u98 98) u116 116),Z2912,Z2912⟩,⟨Z3764,(R (R Z7549 u88 88) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4412 u26 26) u56 56) u90 90),(R Z7689 u98 98),(R u65 Z30 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R Z5579 u26 26) u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z2060 102),(R Z6522 u116 116),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3162 127),(R Z7084 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4910 u76 76),(R (R Z7809 u44 44) u116 116),(R u65 Z239 65)⟩,⟨Z1153,Z5968,Z1153,Z1153⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z6674 u44 44) u110 110),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3324,(R Z7319 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5109 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6099,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2549 49),(R Z6788 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3613,(R Z7487 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z677,(R (R (R Z5428 u26 26) u56 56) u90 90),Z677,Z677⟩,⟨(R Z1737 u38 38),(R Z6343 u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2966,(R Z6871 u116 116),Z2966,Z2966⟩,⟨Z3830,(R Z7575 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,(R Z4728 u56 56),(R (R Z7723 u44 44) u110 110),Z88⟩,⟨Z961,(R Z5706 u56 56),Z961,Z961⟩,⟨Z2113,(R Z6548 u98 98),Z2113,Z2113⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7114 u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4966 u26 26) u76 76) u90 90),(R (R Z7852 u116 116) u118 118),(R u86 Z287 86)⟩,⟨Z1254,Z6004,Z1254,Z1254⟩,⟨Z2351,(R (R Z6702 u116 116) u118 118),Z2351,Z2351⟩,⟨Z3397,(R (R Z7359 u98 98) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z481,(R Z5174 u112 112),Z481,Z481⟩,⟨Z1499,Z6147,Z1499,Z1499⟩,⟨(R u49 Z2705 49),(R Z6808 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3645,(R (R Z7507 u44 44) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z708,(R Z5500 u56 56),Z708,Z708⟩,⟨(R u36 Z1821 36),(R (R Z6386 u88 88) u110 110),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z3012,Z6920,Z3012,Z3012⟩,⟨Z3880,(R Z7629 u110 110),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z146,Z4782,(R (R Z7746 u98 98) u118 118),Z146⟩,⟨Z990,(R Z5820 u56 56),Z990,Z990⟩,⟨Z2145,(R Z6587 u110 110),Z2145,Z2145⟩,⟨(R u127 Z3252 127),(R (R Z7133 u98 98) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z5010 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,Z6030,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6726 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3465,(R Z7404 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5224 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1546 86),Z6250,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 Z2824 63),(R Z6829 u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3722,(R (R (R Z7526 u44 44) u88 88) u98 98),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5521 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1900 102),(R Z6432 u44 44),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3057 127),(R Z6977 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4080 u76 76),(R (R Z7648 u98 98) u110 110),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4376 u26 26) u90 90),Z7677,(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R (R Z5565 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2015,(R Z6488 u118 118),Z2015,Z2015⟩,⟨(R Z3121 u116 116),(R Z7035 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u1 Z200 1),Z4888,(R Z7771 u44 44),(R u1 Z200 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5869 u56 56) u112 112),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2218,(R Z6643 u116 116),Z2218,Z2218⟩,⟨(R u127 Z3292 127),(R Z7304 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z392,(R (R Z5088 u26 26) u90 90),Z392,Z392⟩,⟨Z1411,Z6079,Z1411,Z1411⟩,⟨(R u113 Z2531 113),(R Z6769 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3553,(R (R Z7450 u98 98) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z645 79),Z5302,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1654 u88 88),(R Z6310 u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2932 49),Z6849,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3774,(R (R Z7554 u88 88) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4419 u26 26) u90 90),(R (R Z7693 u98 98) u110 110),(R u1 Z36 1)⟩,⟨Z917,(R (R (R Z5584 u26 26) u56 56) u90 90),Z917,Z917⟩,⟨Z2083,Z6530,Z2083,Z2083⟩,⟨(R u127 Z3166 127),(R Z7089 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z258,(R Z4920 u76 76),(R Z7836 u44 44),Z258⟩,⟨(R Z1177 u88 88),Z5980,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2312,(R (R Z6679 u44 44) u116 116),Z2312,Z2312⟩,⟨Z3328,(R Z7338 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5113 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,(R Z6114 u88 88),Z1470,Z1470⟩,⟨(R u49 Z2598 49),(R Z6794 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3617,(R (R Z7491 u88 88) u98 98),Z3617,Z3617⟩⟩,⟨⟨Z682,Z5449,Z682,Z682⟩,⟨Z1783,(R Z6350 u88 88),Z1783,Z1783⟩,⟨(R Z2987 u26 26),(R (R Z6876 u44 44) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3848,Z7587,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4757,(R (R Z7728 u110 110) u118 118),(R u1 Z104 1)⟩,⟨(R Z967 u81 81),(R Z5739 u112 112),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2125,(R (R Z6556 u98 98) u110 110),Z2125,Z2125⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7118 u98 98),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1274,(R Z6012 u44 44),Z1274,Z1274⟩,⟨Z2358,(R Z6707 u116 116),Z2358,Z2358⟩,⟨Z3418,(R (R Z7388 u44 44) u110 110),Z3418,Z3418⟩⟩,⟨⟨Z503,Z5185,Z503,Z503⟩,⟨Z1510,(R Z6155 u110 110),Z1510,Z1510⟩,⟨(R u113 Z2738 113),(R Z6815 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,(R Z7511 u88 88),Z3668,Z3668⟩⟩,⟨⟨(R Z720 u110 110),(R Z5506 u56 56),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u36 Z1828 36),(R (R Z6394 u88 88) u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z3016 u90 90),(R Z6943 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨(R Z3976 u76 76),Z7634,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4813 u26 26) u90 90),(R (R Z7752 u98 98) u118 118),Z158⟩,⟨Z1004,(R (R Z5832 u56 56) u112 112),Z1004,Z1004⟩,⟨Z2155,(R Z6595 u118 118),Z2155,Z2155⟩,⟨(R u127 Z3256 127),(R Z7140 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5039 u56 56) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,Z6039,Z1371,Z1371⟩,⟨(R Z2475 u44 44),Z6733,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3501,(R Z7410 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6256 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2840 127),Z6833,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3739,(R (R Z7530 u88 88) u98 98),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,(R Z6444 u118 118),Z1911,Z1911⟩,⟨Z3068,Z6981,Z3068,Z3068⟩,⟨(R (R Z4112 u56 56) u76 76),Z7653,(R (R Z4112 u56 56) u76 76),(R (R Z4112 u56 56) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4389 u26 26) u90 90),(R Z7681 u44 44),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R (R (R Z5569 u26 26) u56 56) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2028,(R Z6495 u98 98),Z2028,Z2028⟩,⟨(R u63 Z3126 63),(R Z7058 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4898 u56 56) u112 112),(R (R Z7788 u44 44) u116 116),(R u1 Z213 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5942 u116 116),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2229,(R Z6654 u44 44),Z2229,Z2229⟩,⟨(R u127 Z3299 127),(R (R Z7310 u88 88) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z401,(R Z5099 u56 56),Z401,Z401⟩,⟨(R Z1416 u26 26),(R Z6088 u110 110),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2537 113),(R Z6776 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3575,(R Z7459 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z656 79),(R Z5309 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,Z6319,Z1659,Z1659⟩,⟨(R u113 Z2947 113),(R Z6854 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3800,(R (R Z7560 u44 44) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4456 u112 112),(R Z7700 u44 44),(R u1 Z42 1)⟩,⟨Z940,(R Z5605 u56 56),Z940,Z940⟩,⟨Z2096,(R Z6536 u98 98),Z2096,Z2096⟩,⟨Z3194,(R Z7094 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4926 u76 76),(R (R (R Z7843 u44 44) u110 110) u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨Z1188,(R Z5990 u98 98),Z1188,Z1188⟩,⟨Z2338,(R (R Z6684 u44 44) u118 118),Z2338,Z2338⟩,⟨Z3373,(R Z7343 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z449 65),Z5140,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1480,Z6128,Z1480,Z1480⟩,⟨(R u113 Z2633 113),(R Z6799 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R (R Z7498 u88 88) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z689,Z5456,Z689,Z689⟩,⟨Z1810,(R (R Z6362 u88 88) u98 98),Z1810,Z1810⟩,⟨(R Z2991 u26 26),(R (R Z6881 u116 116) u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3860,(R (R Z7594 u98 98) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4765 u56 56),(R Z7732 u118 118),(R u65 Z118 65)⟩,⟨Z976,Z5746,Z976,Z976⟩,⟨Z2133,(R (R Z6562 u98 98) u118 118),Z2133,Z2133⟩,⟨(R u63 Z3238 63),(R Z7124 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z4976 u26 26) u56 56) u76 76) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6019 u116 116),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2367,(R Z6712 u118 118),Z2367,Z2367⟩,⟨Z3436,(R (R Z7392 u110 110) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5189 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u86 Z1528 86),(R Z6163 u118 118),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2745 113),Z6820,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3686,(R (R Z7517 u44 44) u88 88),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5510 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1837 36),(R Z6399 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z3025 63),(R Z6950 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4000,(R Z7639 u110 110),Z4000,Z4000⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4819 u26 26) u90 90),(R (R Z7757 u98 98) u118 118),Z162⟩,⟨Z1038,Z5846,Z1038,Z1038⟩,⟨Z2172,Z6603,Z2172,Z2172⟩,⟨(R u127 Z3260 127),Z7157,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z359,(R Z5050 u76 76),Z359,Z359⟩,⟨Z1388,(R Z6046 u88 88),Z1388,Z1388⟩,⟨(R Z2479 u44 44),(R Z6738 u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3517,Z7426,Z3517,Z3517⟩⟩,⟨⟨(R Z587 u44 44),Z5236,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6276 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2849 127),(R Z6837 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3746,(R (R Z7536 u88 88) u116 116),Z3746,Z3746⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5534 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6450,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨Z3089,(R Z6994 u98 98),Z3089,Z3089⟩,⟨(R (R Z4136 u26 26) u90 90),(R Z7658 u118 118),(R (R Z4136 u26 26) u90 90),(R (R Z4136 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4404 u26 26) u90 90),(R (R Z7685 u116 116) u118 118),(R u65 Z24 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5575 u26 26) u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z2037 36),(R Z6514 u44 44),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3151 127),Z7071,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4903,(R (R Z7794 u116 116) u118 118),(R u65 Z227 65)⟩,⟨Z1135,Z5959,Z1135,Z1135⟩,⟨Z2241,(R Z6663 u116 116),Z2241,Z2241⟩,⟨Z3319,(R (R Z7315 u44 44) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z406,(R (R Z5103 u26 26) u90 90),Z406,Z406⟩,⟨Z1438,(R Z6094 u118 118),Z1438,Z1438⟩,⟨(R u49 Z2543 49),Z6781,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3589,(R (R Z7480 u44 44) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5420 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6336 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2956 113),(R Z6865 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3814,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4548,(R Z7715 u116 116),(R u82 (R u65 Z64 65) 82)⟩,⟨Z950,(R Z5650 u56 56),Z950,Z950⟩,⟨Z2108,(R Z6543 u98 98),Z2108,Z2108⟩,⟨Z3200,Z7110,Z3200,Z3200⟩⟩,⟨⟨(R u86 Z281 86),(R Z4935 u76 76),(R (R Z7847 u44 44) u116 116),(R u86 Z281 86)⟩,⟨(R (R Z1204 u22 22) u56 56),Z5995,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨(R Z2344 u110 110),(R (R Z6692 u110 110) u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3380,(R Z7355 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z459,Z5147,Z459,Z459⟩,⟨Z1494,Z6135,Z1494,Z1494⟩,⟨(R Z2645 u116 116),(R (R Z6803 u88 88) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3639,(R (R Z7502 u88 88) u98 98),Z3639,Z3639⟩⟩,⟨⟨Z695,(R Z5484 u112 112),Z695,Z695⟩,⟨(R Z1814 u100 100),(R Z6371 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3002,(R Z6891 u98 98),Z3002,Z3002⟩,⟨Z3868,Z7604,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4773,(R (R Z7737 u98 98) u110 110),(R u65 Z129 65)⟩,⟨Z980,(R Z5750 u56 56),Z980,Z980⟩,⟨Z2141,(R Z6567 u98 98),Z2141,Z2141⟩,⟨(R u127 Z3248 127),(R Z7128 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4984 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R Z6024 u118 118),Z1341,Z1341⟩,⟨Z2401,Z6719,Z2401,Z2401⟩,⟨Z3456,(R Z7399 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5208 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u86 Z1535 86),Z6243,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6825 u110 110),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3704,(R Z7521 u88 88),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),(R Z6412 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3049 127),Z6970,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R (R (R Z4065 u26 26) u76 76) u90 90),(R Z7643 u98 98),(R (R (R Z4065 u26 26) u76 76) u90 90),(R (R (R Z4065 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4823 u26 26) u56 56) u90 90),(R (R (R Z7761 u44 44) u98 98) u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),(R Z5851 u56 56),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2185 u110 110),(R Z6618 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3264,(R (R Z7163 u44 44) u110 110),Z3264,Z3264⟩⟩,⟨⟨Z367,(R (R Z5059 u26 26) u90 90),Z367,Z367⟩,⟨Z1393,Z6056,Z1393,Z1393⟩,⟨(R u49 Z2514 49),(R Z6744 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3525,Z7433,Z3525,Z3525⟩⟩,⟨⟨(R Z591 u44 44),Z5261,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1617,(R Z6288 u118 118),Z1617,Z1617⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6841 u98 98),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3760,(R (R Z7543 u88 88) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1999,(R Z6455 u98 98),Z1999,Z1999⟩,⟨Z3101,(R (R Z6999 u98 98) u118 118),Z3101,Z3101⟩,⟨(R (R Z4313 u26 26) u90 90),(R Z7663 u110 110),(R (R Z4313 u26 26) u90 90),(R (R Z4313 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4369 u26 26) u90 90),(R Z7673 u44 44),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2009,(R Z6480 u110 110),Z2009,Z2009⟩,⟨Z3116,(R (R Z7028 u44 44) u116 116),Z3116,Z3116⟩⟩,⟨⟨Z194,Z4881,(R (R (R Z7766 u98 98) u116 116) u118 118),Z194⟩,⟨Z1063,(R Z5865 u112 112),Z1063,Z1063⟩,⟨(R Z2212 u44 44),Z6631,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3271 63),(R (R Z7170 u116 116) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z378,(R Z5069 u112 112),Z378,Z378⟩,⟨Z1402,Z6067,Z1402,Z1402⟩,⟨(R u113 Z2527 113),(R Z6765 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3547,(R Z7447 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z631 15),(R Z5295 u56 56),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1644,Z6302,Z1644,Z1644⟩,⟨(R u49 Z2920 49),(R (R Z6846 u98 98) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3765,(R (R Z7550 u88 88) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4413 u26 26) u90 90),(R Z7690 u98 98),(R u65 Z32 65)⟩,⟨(R u86 (R u82 Z903 82) 86),(R (R (R (R Z5581 u26 26) u56 56) u90 90) u112 112),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2066,(R Z6524 u116 116),Z2066,Z2066⟩,⟨(R u127 Z3163 127),(R (R Z7085 u88 88) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z244,(R Z4916 u76 76),(R (R Z7824 u44 44) u116 116),Z244⟩,⟨Z1167,Z5971,Z1167,Z1167⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z6675 u44 44) u110 110),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3325,(R Z7329 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5110 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,Z6100,Z1447,Z1447⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6790 u116 116),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3614,(R Z7488 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z678,(R (R Z5429 u26 26) u90 90),Z678,Z678⟩,⟨Z1765,(R Z6344 u118 118),Z1765,Z1765⟩,⟨Z2976,Z6873,Z2976,Z2976⟩,⟨Z3842,Z7577,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4737 u26 26) u76 76) u90 90),(R (R Z7724 u44 44) u116 116),(R u1 Z91 1)⟩,⟨(R Z964 u81 81),(R Z5728 u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2115,(R (R Z6551 u44 44) u98 98),Z2115,Z2115⟩,⟨(R Z3225 u118 118),(R Z7115 u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1259 u26 26),Z6007,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2352,(R (R Z6703 u116 116) u118 118),Z2352,Z2352⟩,⟨Z3412,(R (R Z7360 u98 98) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z483 u26 26),(R Z5175 u56 56),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1500,(R Z6150 u44 44),Z1500,Z1500⟩,⟨(R u49 Z2706 49),Z6809,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,(R (R Z7508 u88 88) u110 110),Z3661,Z3661⟩⟩,⟨⟨Z709,(R (R Z5503 u56 56) u112 112),Z709,Z709⟩,⟨(R u36 Z1822 36),(R (R Z6387 u88 88) u110 110),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z3013 u90 90),(R Z6928 u110 110),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3881,(R Z7631 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z147,Z4783,(R (R Z7749 u44 44) u98 98),Z147⟩,⟨(R Z996 u18 18),Z5822,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2146,(R Z6588 u110 110),Z2146,Z2146⟩,⟨(R u127 Z3253 127),(R (R Z7134 u98 98) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5011 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,Z6031,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6727 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3467,(R (R Z7407 u88 88) u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5227 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1549 u90 90),Z6251,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 Z2826 63),Z6830,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3733,(R (R (R Z7527 u88 88) u98 98) u110 110),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5524 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1905 102),(R Z6436 u110 110),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3061 127),(R Z6978 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4092 u76 76),(R (R Z7649 u98 98) u116 116),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4377 u26 26) u90 90),(R (R Z7678 u44 44) u110 110),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R (R Z5566 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2024,Z6490,Z2024,Z2024⟩,⟨(R Z3122 u116 116),(R Z7036 u118 118),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4891 u56 56),(R Z7777 u44 44),(R u1 Z201 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5870 u56 56) u112 112),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2219,(R Z6644 u116 116),Z2219,Z2219⟩,⟨(R u127 Z3294 127),(R Z7307 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z394,Z5091,Z394,Z394⟩,⟨Z1412,(R Z6082 u44 44),Z1412,Z1412⟩,⟨(R u113 Z2532 113),Z6773,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3560,(R (R Z7451 u98 98) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z646 79),(R Z5303 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1655,(R Z6311 u98 98),Z1655,Z1655⟩,⟨(R u113 Z2940 113),(R Z6851 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3793,(R Z7556 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4420 u26 26) u90 90),(R (R Z7694 u98 98) u116 116),(R u1 Z37 1)⟩,⟨Z935,(R (R (R Z5585 u26 26) u56 56) u90 90),Z935,Z935⟩,⟨Z2084,Z6532,Z2084,Z2084⟩,⟨Z3175,(R (R Z7090 u44 44) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z268 u22 22),(R Z4922 u76 76),(R (R Z7837 u110 110) u116 116),(R Z268 u22 22)⟩,⟨(R Z1179 u88 88),Z5984,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2318,(R (R Z6680 u44 44) u116 116),Z2318,Z2318⟩,⟨Z3352,(R Z7339 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5114 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,(R Z6115 u88 88),Z1471,Z1471⟩,⟨(R u49 Z2607 49),(R Z6795 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3618,(R Z7492 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z685,(R Z5450 u112 112),Z685,Z685⟩,⟨Z1791,(R Z6354 u88 88),Z1791,Z1791⟩,⟨(R Z2988 u26 26),(R Z6877 u44 44),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3849,(R Z7588 u98 98),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4761,(R Z7729 u110 110),(R u65 Z115 65)⟩,⟨(R Z969 u81 81),(R Z5740 u56 56),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2128,(R (R Z6558 u98 98) u116 116),Z2128,Z2128⟩,⟨(R (R Z3229 u110 110) u118 118),Z7119,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1277,(R Z6015 u110 110),Z1277,Z1277⟩,⟨Z2360,(R Z6708 u116 116),Z2360,Z2360⟩,⟨Z3420,(R (R Z7389 u44 44) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5186,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1516,(R Z6156 u110 110),Z1516,Z1516⟩,⟨(R u113 Z2739 113),Z6817,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,(R (R Z7512 u88 88) u98 98),Z3680,Z3680⟩⟩,⟨⟨(R Z721 u110 110),(R Z5507 u56 56),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u36 Z1830 36),(R (R Z6395 u88 88) u118 118),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z3017 u90 90),(R Z6947 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨(R (R Z3993 u26 26) u90 90),Z7635,(R (R Z3993 u26 26) u90 90),(R (R Z3993 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4814 u26 26) u90 90),(R (R Z7754 u44 44) u98 98),(R u36 Z159 36)⟩,⟨(R u82 Z1010 82),(R Z5835 u56 56),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2156,(R Z6596 u118 118),Z2156,Z2156⟩,⟨(R u127 Z3257 127),(R Z7142 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z5041 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,Z6040,Z1375,Z1375⟩,⟨(R Z2476 u44 44),(R Z6734 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3505,Z7422,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5232 u26 26) u56 56) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6260,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2841 127),(R Z6834 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3741,(R Z7532 u88 88),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5529 u26 26) u56 56) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z6445,Z1923,Z1923⟩,⟨Z3071,(R Z6987 u44 44),Z3071,Z3071⟩,⟨(R Z4116 u76 76),(R Z7655 u44 44),(R Z4116 u76 76),(R Z4116 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4391 u26 26) u90 90),(R (R Z7682 u110 110) u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R Z5570 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R Z6496 u98 98),Z2029,Z2029⟩,⟨(R u63 Z3127 63),(R Z7065 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4900 u112 112),(R (R Z7789 u44 44) u118 118),(R u65 Z221 65)⟩,⟨Z1129,Z5954,Z1129,Z1129⟩,⟨Z2236,(R Z6656 u44 44),Z2236,Z2236⟩,⟨(R Z3316 u112 112),(R Z7311 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z402 u88 88),Z5100,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1425,(R Z6090 u116 116),Z1425,Z1425⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6777 u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3578,(R Z7475 u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z657 79),(R Z5311 u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6323,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2952 113),Z6855,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3810,(R (R (R Z7561 u88 88) u110 110) u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4460 u56 56),(R Z7702 u116 116),(R u1 Z44 1)⟩,⟨Z941,Z5606,Z941,Z941⟩,⟨Z2104,(R Z6538 u98 98),Z2104,Z2104⟩,⟨Z3195,Z7107,Z3195,Z3195⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4930 u76 76),(R (R (R Z7844 u44 44) u110 110) u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨Z1190,(R Z5991 u98 98),Z1190,Z1190⟩,⟨Z2340,(R Z6686 u44 44),Z2340,Z2340⟩,⟨Z3375,(R Z7349 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z450 65),Z5143,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R Z6130 u98 98),Z1490,Z1490⟩,⟨(R u113 Z2634 113),(R Z6800 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,(R (R Z7499 u88 88) u118 118),Z3633,Z3633⟩⟩,⟨⟨Z690,Z5457,Z690,Z690⟩,⟨Z1811,(R (R Z6363 u88 88) u98 98),Z1811,Z1811⟩,⟨Z2992,(R Z6882 u116 116),Z2992,Z2992⟩,⟨Z3861,(R (R Z7595 u98 98) u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4766,(R Z7734 u98 98),(R u65 Z126 65)⟩,⟨Z977,(R (R Z5747 u56 56) u112 112),Z977,Z977⟩,⟨Z2134,(R (R Z6563 u98 98) u118 118),Z2134,Z2134⟩,⟨(R u63 Z3241 63),(R Z7125 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6020 u116 116),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2369 u38 38),Z6713,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3437,(R (R Z7395 u116 116) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R Z510 u90 90),(R Z5190 u56 56),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1529,(R Z6164 u118 118),Z1529,Z1529⟩,⟨(R Z2750 u118 118),Z6821,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3697,(R (R Z7518 u88 88) u110 110),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5513 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,Z6402,Z1871,Z1871⟩,⟨(R u63 Z3036 63),(R Z6952 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨(R Z4040 u56 56),(R Z7640 u116 116),(R Z4040 u56 56),(R Z4040 u56 56)⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4820 u26 26) u90 90),(R Z7758 u98 98),Z173⟩,⟨(R Z1046 u22 22),(R (R Z5847 u56 56) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2178,(R Z6610 u44 44),Z2178,Z2178⟩,⟨(R u127 Z3261 127),(R Z7158 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z363,(R (R (R Z5051 u56 56) u76 76) u112 112),Z363,Z363⟩,⟨Z1389,(R Z6048 u88 88),Z1389,Z1389⟩,⟨(R u49 Z2509 49),Z6739,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3519,(R Z7429 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R Z588 u44 44),Z5240,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6280 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2850 127),Z6838,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3756,(R (R Z7537 u88 88) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5535 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118),Z6452,(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118)⟩,⟨(R Z3094 u44 44),(R (R Z6996 u44 44) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R (R Z4197 u26 26) u90 90),Z7659,(R (R Z4197 u26 26) u90 90),(R (R Z4197 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4408 u26 26) u90 90) u112 112),(R Z7686 u116 116),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5576 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,(R Z6516 u44 44),Z2039,Z2039⟩,⟨(R u127 Z3152 127),(R Z7072 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4904 u76 76),(R Z7795 u116 116),(R u65 Z232 65)⟩,⟨Z1136,Z5960,Z1136,Z1136⟩,⟨Z2271,(R Z6664 u116 116),Z2271,Z2271⟩,⟨Z3320,(R (R Z7316 u88 88) u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5104 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6095 u118 118),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2544 49),Z6782,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3595,(R Z7482 u44 44),Z3595,Z3595⟩⟩,⟨⟨Z669,(R (R Z5423 u26 26) u90 90),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6338 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2958 113),(R Z6866 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3816,(R (R Z7565 u88 88) u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4640 u56 56),(R Z7719 u110 110),(R u65 Z66 65)⟩,⟨Z951,(R Z5651 u56 56),Z951,Z951⟩,⟨Z2109,(R Z6544 u98 98),Z2109,Z2109⟩,⟨Z3201,Z7111,Z3201,Z3201⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R (R Z4952 u26 26) u76 76) u90 90),(R (R Z7848 u44 44) u118 118),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5996,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R Z2345 u110 110),(R (R Z6695 u110 110) u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3392,(R Z7356 u98 98),Z3392,Z3392⟩⟩,⟨⟨Z460,Z5166,Z460,Z460⟩,⟨Z1495,Z6136,Z1495,Z1495⟩,⟨(R u36 Z2667 36),(R (R Z6804 u88 88) u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3641,(R Z7503 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z697,(R Z5491 u56 56),Z697,Z697⟩,⟨(R Z1815 u100 100),(R Z6375 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z3003,(R Z6896 u44 44),Z3003,Z3003⟩,⟨Z3874,Z7617,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4777,(R (R Z7738 u98 98) u116 116),(R u65 Z130 65)⟩,⟨Z987,(R Z5751 u56 56),Z987,Z987⟩,⟨Z2142,(R Z6568 u98 98),Z2142,Z2142⟩,⟨(R u127 Z3249 127),(R Z7130 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4989 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,Z6026,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6720,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3458,(R Z7400 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z517 15),Z5215,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u86 Z1540 86),Z6244,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6826 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3706,(R (R Z7522 u88 88) u98 98),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5518 u26 26) u56 56) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1896 u38 38),Z6416,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3050 127),Z6971,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R (R (R Z4067 u26 26) u76 76) u90 90),(R Z7645 u98 98),(R (R (R Z4067 u26 26) u76 76) u90 90),(R (R (R Z4067 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4824 u26 26) u90 90),(R (R Z7762 u44 44) u98 98),(R Z190 u100 100)⟩,⟨(R u86 Z1053 86),(R Z5853 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2186 u98 98),(R Z6619 u116 116),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u63 Z3265 63),(R (R Z7164 u44 44) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z369,Z5062,Z369,Z369⟩,⟨Z1394,Z6060,Z1394,Z1394⟩,⟨(R u49 Z2518 49),(R Z6745 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3536,(R Z7434 u98 98),Z3536,Z3536⟩⟩,⟨⟨Z618,(R Z5265 u56 56),Z618,Z618⟩,⟨Z1627,Z6291,Z1627,Z1627⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6842 u98 98),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3761,(R Z7546 u88 88),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5539 u26 26) u56 56) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,(R Z6456 u98 98),Z2001,Z2001⟩,⟨Z3107,(R Z7004 u44 44),Z3107,Z3107⟩,⟨(R (R Z4315 u26 26) u90 90),(R Z7664 u116 116),(R (R Z4315 u26 26) u90 90),(R (R Z4315 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4371 u26 26) u90 90),(R Z7674 u110 110),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5563 u26 26) u56 56) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2010,(R Z6484 u116 116),Z2010,Z2010⟩,⟨(R Z3118 u116 116),(R (R Z7031 u110 110) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4885 u112 112),(R (R Z7767 u98 98) u116 116),(R u1 Z195 1)⟩,⟨Z1069,(R Z5867 u56 56),Z1069,Z1069⟩,⟨(R Z2214 u44 44),(R Z6635 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3274 63),(R Z7171 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z383,(R Z5070 u56 56),Z383,Z383⟩,⟨Z1403,Z6068,Z1403,Z1403⟩,⟨(R u113 Z2528 113),Z6767,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3550,(R (R Z7448 u44 44) u98 98),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z633 15),Z5297,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1645,Z6306,Z1645,Z1645⟩,⟨(R u49 Z2921 49),(R Z6847 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3769,(R Z7551 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4415 u26 26) u90 90),(R Z7691 u98 98),(R (R u65 Z34 65) u81 81)⟩,⟨(R u86 (R u82 Z909 82) 86),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u102 Z2072 102),(R Z6526 u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3164 127),(R Z7086 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z247,(R (R Z4917 u76 76) u112 112),(R (R Z7827 u110 110) u116 116),Z247⟩,⟨Z1168,(R Z5974 u88 88),Z1168,Z1168⟩,⟨Z2295,(R (R Z6676 u44 44) u110 110),Z2295,Z2295⟩,⟨Z3326,Z7331,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,Z6108,Z1452,Z1452⟩,⟨Z2594,(R Z6791 u118 118),Z2594,Z2594⟩,⟨Z3615,(R Z7489 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z679,(R (R Z5430 u26 26) u90 90),Z679,Z679⟩,⟨(R u36 Z1770 36),Z6346,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2977,(R (R Z6874 u44 44) u110 110),Z2977,Z2977⟩,⟨Z3845,(R Z7583 u44 44),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4751,(R (R Z7725 u44 44) u118 118),(R u1 Z92 1)⟩,⟨(R Z965 u81 81),(R Z5729 u56 56),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2121,(R (R Z6552 u44 44) u98 98),Z2121,Z2121⟩,⟨(R Z3226 u110 110),(R Z7116 u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1260 u26 26),(R Z6010 u44 44),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2354,(R (R Z6704 u116 116) u118 118),Z2354,Z2354⟩,⟨Z3415,(R Z7361 u98 98),Z3415,Z3415⟩⟩,⟨⟨(R Z484 u26 26),Z5177,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1503,(R Z6151 u44 44),Z1503,Z1503⟩,⟨(R u49 Z2707 49),Z6812,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3663,(R (R Z7509 u88 88) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z718,(R Z5504 u112 112),Z718,Z718⟩,⟨(R u36 Z1824 36),(R (R Z6388 u88 88) u110 110),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z3014 u90 90),(R Z6929 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z3885,(R Z7632 u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4799 u26 26) u90 90),(R (R Z7750 u98 98) u110 110),Z152⟩,⟨(R u82 Z998 82),(R Z5824 u112 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2153,(R Z6590 u116 116),Z2153,Z2153⟩,⟨(R u127 Z3254 127),(R (R Z7135 u98 98) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5033 u56 56) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,Z6032,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6728 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3498,(R (R Z7408 u88 88) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5228 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1553,Z6252,Z1553,Z1553⟩,⟨(R u127 Z2834 127),Z6831,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3735,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5526 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1906 102),(R Z6438 u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3062 127),(R Z6979 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4100 u76 76),(R (R Z7650 u98 98) u118 118),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4379 u26 26) u90 90),(R (R Z7679 u44 44) u116 116),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R (R Z5567 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2025,Z6491,Z2025,Z2025⟩,⟨(R Z3123 u116 116),(R Z7054 u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4894 u112 112),(R Z7779 u116 116),(R u1 Z206 1)⟩,⟨(R u86 Z1110 86),(R Z5871 u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2223,(R Z6647 u118 118),Z2223,Z2223⟩,⟨(R u127 Z3295 127),(R Z7308 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z397,Z5096,Z397,Z397⟩,⟨Z1413,(R Z6083 u44 44),Z1413,Z1413⟩,⟨(R u113 Z2534 113),(R Z6774 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3561,(R Z7452 u98 98),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z647 79),Z5306,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1656 u88 88),(R Z6312 u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2943 113),(R Z6852 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3794,(R (R (R Z7557 u44 44) u88 88) u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4428,(R (R Z7695 u98 98) u118 118),(R u1 Z39 1)⟩,⟨Z937,(R (R Z5586 u26 26) u90 90),Z937,Z937⟩,⟨Z2089,(R Z6534 u98 98),Z2089,Z2089⟩,⟨Z3177,(R (R Z7091 u88 88) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z7839 u110 110),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),Z5986,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2319,(R (R Z6682 u44 44) u118 118),Z2319,Z2319⟩,⟨Z3359,(R Z7340 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z446 65),(R Z5124 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,(R Z6116 u88 88),Z1478,Z1478⟩,⟨(R u49 Z2610 49),(R (R Z6796 u88 88) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R Z7494 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z686,(R Z5451 u56 56),Z686,Z686⟩,⟨Z1808,(R Z6358 u88 88),Z1808,Z1808⟩,⟨(R Z2989 u26 26),(R (R Z6878 u110 110) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3854,(R Z7591 u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4763,(R (R Z7730 u116 116) u118 118),(R u65 Z116 65)⟩,⟨Z970,(R Z5743 u112 112),Z970,Z970⟩,⟨Z2130,(R (R Z6559 u98 98) u116 116),Z2130,Z2130⟩,⟨(R u63 Z3235 63),Z7120,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1280,(R Z6016 u110 110),Z1280,Z1280⟩,⟨Z2361,(R Z6710 u118 118),Z2361,Z2361⟩,⟨Z3432,(R (R Z7390 u44 44) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5187 u56 56) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6159 u116 116),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2743 113),Z6818,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3683,(R Z7515 u88 88),Z3683,Z3683⟩⟩,⟨⟨(R Z722 u110 110),Z5508,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u36 Z1831 36),(R (R Z6396 u88 88) u118 118),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z3023 63),(R Z6948 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R (R Z3995 u26 26) u90 90),Z7637,(R (R Z3995 u26 26) u90 90),(R (R Z3995 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4815 u26 26) u90 90),(R (R Z7755 u98 98) u110 110),(R u36 Z160 36)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5836 u56 56),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2165,Z6599,Z2165,Z2165⟩,⟨(R u127 Z3258 127),Z7144,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z349,(R (R Z5047 u76 76) u112 112),Z349,Z349⟩,⟨Z1376,Z6042,Z1376,Z1376⟩,⟨(R Z2477 u44 44),Z6736,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3506,Z7423,Z3506,Z3506⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5233 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6263,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2846 127),(R Z6835 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3742,(R (R Z7534 u44 44) u88 88),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5530 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1954 102),Z6447,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3082,(R Z6989 u116 116),Z3082,Z3082⟩,⟨(R (R Z4133 u26 26) u90 90),(R Z7656 u110 110),(R (R Z4133 u26 26) u90 90),(R (R Z4133 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4392 u26 26) u90 90),(R (R Z7683 u110 110) u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R (R Z5571 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2030,Z6500,Z2030,Z2030⟩,⟨(R u63 Z3128 63),Z7067,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4901 u56 56),(R (R Z7791 u110 110) u116 116),(R u65 Z225 65)⟩,⟨Z1130,Z5955,Z1130,Z1130⟩,⟨Z2238,(R Z6659 u110 110),Z2238,Z2238⟩,⟨Z3317,(R Z7313 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z403 u88 88),Z5101,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1427,(R Z6091 u116 116),Z1427,Z1427⟩,⟨Z2541,Z6778,Z2541,Z2541⟩,⟨Z3579,(R Z7476 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5418 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6326,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2953 113),(R Z6860 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3811,(R (R (R Z7562 u88 88) u110 110) u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4464,(R Z7708 u110 110),(R u65 Z62 65)⟩,⟨Z948,(R Z5634 u112 112),Z948,Z948⟩,⟨Z2105,(R Z6539 u98 98),Z2105,Z2105⟩,⟨Z3196,(R Z7108 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z275,(R Z4932 u76 76),(R (R Z7845 u44 44) u110 110),Z275⟩,⟨Z1199,(R Z5992 u98 98),Z1199,Z1199⟩,⟨(R Z2342 u110 110),(R Z6688 u44 44),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3376,(R Z7350 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z452 65),(R Z5144 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,(R Z6131 u98 98),Z1491,Z1491⟩,⟨(R u113 Z2635 113),(R (R Z6801 u44 44) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3635,(R Z7500 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z691,(R Z5460 u112 112),Z691,Z691⟩,⟨(R Z1812 u100 100),(R (R Z6364 u88 88) u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2994,(R Z6887 u88 88),Z2994,Z2994⟩,⟨Z3863,(R Z7596 u98 98),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4767,(R Z7735 u98 98),(R u65 Z127 65)⟩,⟨Z978,(R Z5748 u112 112),Z978,Z978⟩,⟨Z2135,(R (R Z6564 u98 98) u118 118),Z2135,Z2135⟩,⟨(R u63 Z3242 63),(R Z7126 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6022 u118 118),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2373 u38 38),Z6715,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3449,(R Z7396 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5191 u56 56),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1530,Z6235,Z1530,Z1530⟩,⟨(R (R Z2775 u22 22) u56 56),Z6823,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3701,(R (R Z7519 u88 88) u116 116),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5514 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1892 u38 38),Z6408,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3037 63),(R (R Z6955 u88 88) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4052 u76 76),(R Z7641 u118 118),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4821 u26 26) u90 90),(R (R (R Z7759 u44 44) u98 98) u110 110),Z179⟩,⟨(R Z1048 u22 22),(R Z5848 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6611 u44 44),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u127 Z3262 127),(R Z7159 u110 110),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z364,(R (R Z5053 u76 76) u112 112),Z364,Z364⟩,⟨Z1390,Z6052,Z1390,Z1390⟩,⟨(R u49 Z2510 49),Z6741,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3521,(R Z7430 u110 110),Z3521,Z3521⟩⟩,⟨⟨(R Z589 u44 44),Z5245,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6283 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2852 127),(R Z6839 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3758,(R Z7538 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5536 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118),(R Z6453 u98 98),(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118)⟩,⟨(R Z3096 u44 44),(R (R Z6997 u98 98) u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R (R Z4199 u26 26) u90 90),Z7661,(R (R Z4199 u26 26) u90 90),(R (R Z4199 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4409 u26 26) u56 56) u90 90),(R Z7687 u118 118),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z2048 36),(R Z6520 u110 110),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3153 127),Z7081,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4906 u76 76),(R Z7796 u118 118),(R u65 Z237 65)⟩,⟨Z1141,Z5966,Z1141,Z1141⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6667 u118 118),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3321,(R (R Z7317 u88 88) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5107 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6096 u118 118),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2546 49),(R Z6783 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3596,(R (R Z7483 u110 110) u116 116),Z3596,Z3596⟩⟩,⟨⟨Z671,(R (R Z5424 u26 26) u90 90),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6340 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2961,(R Z6869 u44 44),Z2961,Z2961⟩,⟨Z3817,(R (R Z7566 u88 88) u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4676,(R Z7720 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨Z952,Z5701,Z952,Z952⟩,⟨Z2110,(R Z6546 u98 98),Z2110,Z2110⟩,⟨Z3210,Z7112,Z3210,Z3210⟩⟩,⟨⟨Z284,(R Z4958 u76 76),(R (R (R Z7849 u110 110) u116 116) u118 118),Z284⟩,⟨(R (R Z1208 u22 22) u56 56),Z5999,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2347,(R (R Z6696 u110 110) u118 118),Z2347,Z2347⟩,⟨Z3394,(R (R Z7357 u44 44) u98 98),Z3394,Z3394⟩⟩,⟨⟨Z470,Z5170,Z470,Z470⟩,⟨Z1496,Z6139,Z1496,Z1496⟩,⟨(R Z2669 u56 56),(R Z6805 u88 88),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3642,(R Z7505 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z702,(R Z5496 u56 56),Z702,Z702⟩,⟨Z1817,(R Z6378 u88 88),Z1817,Z1817⟩,⟨Z3005,(R Z6898 u116 116),Z3005,Z3005⟩,⟨Z3875,(R Z7620 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z139,Z4779,(R (R Z7739 u98 98) u118 118),Z139⟩,⟨Z988,Z5752,Z988,Z988⟩,⟨Z2143,Z6580,Z2143,Z2143⟩,⟨(R u127 Z3250 127),(R Z7131 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5008 u76 76) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1349,Z6027,Z1349,Z1349⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6721 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3460,(R (R Z7401 u88 88) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5222 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1541 86),Z6246,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6827 u118 118),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3716,(R (R Z7524 u88 88) u98 98),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5519 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,Z6428,Z1897,Z1897⟩,⟨(R u127 Z3051 127),(R Z6972 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z7646 u98 98),(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R (R Z4068 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4825 u26 26) u90 90),(R (R (R Z7763 u98 98) u110 110) u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R Z5861 u56 56),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6620 u116 116),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u63 Z3267 63),(R Z7166 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z372,Z5066,Z372,Z372⟩,⟨Z1399,(R Z6062 u98 98),Z1399,Z1399⟩,⟨(R u49 Z2524 49),(R Z6746 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,(R Z7441 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z621 15),Z5266,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,Z6292,Z1629,Z1629⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6843 u44 44) u98 98),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3762,(R (R Z7547 u44 44) u88 88),Z3762,Z3762⟩⟩,⟨⟨Z758,(R (R Z5540 u26 26) u90 90),Z758,Z758⟩,⟨Z2002,Z6460,Z2002,Z2002⟩,⟨Z3109,(R Z7006 u116 116),Z3109,Z3109⟩,⟨(R (R Z4316 u26 26) u90 90),(R Z7668 u44 44),(R (R Z4316 u26 26) u90 90),(R (R Z4316 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4372 u26 26) u90 90),(R Z7675 u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R (R Z5564 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2013,(R Z6486 u118 118),Z2013,Z2013⟩,⟨(R Z3119 u116 116),(R (R Z7034 u116 116) u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4886 u56 56),(R (R Z7768 u98 98) u118 118),(R u1 Z199 1)⟩,⟨(R Z1075 u81 81),Z5868,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2217,(R Z6639 u110 110),Z2217,Z2217⟩,⟨(R u127 Z3291 127),(R Z7293 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z386,Z5072,Z386,Z386⟩,⟨Z1404,Z6075,Z1404,Z1404⟩,⟨(R u113 Z2530 113),Z6768,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3551,(R (R Z7449 u98 98) u110 110),Z3551,Z3551⟩⟩,⟨⟨Z643,(R Z5299 u112 112),Z643,Z643⟩,⟨(R Z1653 u88 88),Z6308,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2930 49),Z6848,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3773,(R (R Z7553 u88 88) u110 110),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4416 u26 26) u90 90),(R (R Z7692 u44 44) u98 98),Z35⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R (R Z5583 u26 26) u90 90) u112 112),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6528 u118 118),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3165 127),(R Z7088 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z249,(R (R Z4918 u56 56) u76 76),(R (R Z7834 u44 44) u116 116),Z249⟩,⟨(R Z1176 u88 88),(R Z5975 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2300,(R (R Z6678 u44 44) u116 116),Z2300,Z2300⟩,⟨Z3327,(R Z7333 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5112 u26 26) u56 56) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1455,Z6110,Z1455,Z1455⟩,⟨(R u49 Z2597 49),(R Z6793 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,(R Z7490 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z680,(R Z5440 u56 56),Z680,Z680⟩,⟨(R u36 Z1771 36),Z6347,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2986,(R (R Z6875 u44 44) u116 116),Z2986,Z2986⟩,⟨Z3847,(R Z7585 u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4754 u26 26) u90 90),(R (R Z7727 u110 110) u116 116),(R u1 Z100 1)⟩,⟨(R Z966 u81 81),(R Z5735 u56 56),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2122,(R (R Z6555 u98 98) u110 110),Z2122,Z2122⟩,⟨(R (R Z3227 u110 110) u118 118),Z7117,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1273,(R Z6011 u44 44),Z1273,Z1273⟩,⟨Z2355,(R Z6706 u116 116),Z2355,Z2355⟩,⟨Z3417,(R Z7385 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z492,(R Z5183 u112 112),Z492,Z492⟩,⟨Z1504,(R Z6152 u44 44),Z1504,Z1504⟩,⟨(R u49 Z2719 49),(R Z6813 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R (R Z7510 u88 88) u118 118),Z3665,Z3665⟩⟩,⟨⟨(R Z719 u110 110),(R Z5505 u112 112),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u36 Z1825 36),(R (R Z6390 u88 88) u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z3015 u90 90),(R Z6942 u110 110),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨(R (R Z3918 u26 26) u90 90),(R Z7633 u98 98),(R (R Z3918 u26 26) u90 90),(R (R Z3918 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4806,(R (R Z7751 u98 98) u116 116),(R u36 Z156 36)⟩,⟨(R u82 Z999 82),(R Z5828 u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2154,(R Z6592 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3255 127),(R Z7136 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5038 u76 76) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,Z6038,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6732,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3500,(R (R Z7409 u88 88) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5229 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6255 u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2837 127),Z6832,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3737,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5527 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1907 102),(R Z6440 u116 116),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z3063 127),(R Z6980 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4104 u76 76),(R Z7651 u98 98),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4380 u26 26) u90 90),(R (R Z7680 u44 44) u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2027,(R Z6494 u98 98),Z2027,Z2027⟩,⟨Z3124,Z7057,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z212 1),Z4897,(R (R Z7787 u44 44) u110 110),(R u1 Z212 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5935 u44 44),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2224,Z6651,Z2224,Z2224⟩,⟨(R u127 Z3297 127),(R Z7309 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z5098 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1414,(R Z6087 u110 110),Z1414,Z1414⟩,⟨(R u113 Z2535 113),(R Z6775 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3572,(R Z7458 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5307 u56 56) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),Z6316,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2946 113),(R Z6853 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3795,(R (R (R Z7558 u44 44) u88 88) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4440,(R Z7696 u98 98),(R u1 Z40 1)⟩,⟨Z939,Z5601,Z939,Z939⟩,⟨Z2090,(R Z6535 u98 98),Z2090,Z2090⟩,⟨Z3188,(R (R Z7092 u88 88) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4924 u76 76),(R Z7841 u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨Z1187,Z5987,Z1187,Z1187⟩,⟨Z2321,(R (R Z6683 u44 44) u118 118),Z2321,Z2321⟩,⟨Z3372,Z7342,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z447 65),Z5137,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,Z6126,Z1479,Z1479⟩,⟨(R u113 Z2632 113),(R Z6797 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,(R (R Z7497 u88 88) u110 110),Z3620,Z3620⟩⟩,⟨⟨Z688,Z5453,Z688,Z688⟩,⟨Z1809,(R Z6360 u88 88),Z1809,Z1809⟩,⟨(R Z2990 u26 26),(R Z6880 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3858,(R (R Z7592 u44 44) u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4764 u112 112),(R Z7731 u116 116),(R u65 Z117 65)⟩,⟨Z975,(R Z5744 u56 56),Z975,Z975⟩,⟨Z2131,(R (R Z6560 u98 98) u116 116),Z2131,Z2131⟩,⟨(R u63 Z3237 63),(R Z7123 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6018 u116 116),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2364,(R Z6711 u118 118),Z2364,Z2364⟩,⟨Z3434,(R Z7391 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5188 u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6160 u116 116),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2744 113),(R Z6819 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3684,(R Z7516 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z5509 u26 26) u90 90),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u36 Z1834 36),(R Z6398 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z3024 63),(R (R Z6949 u88 88) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R (R Z3996 u26 26) u90 90),(R Z7638 u44 44),(R (R Z3996 u26 26) u90 90),(R (R Z3996 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4818 u26 26) u90 90),(R (R Z7756 u98 98) u116 116),(R u36 Z161 36)⟩,⟨Z1023,(R Z5843 u112 112),Z1023,Z1023⟩,⟨Z2166,Z6600,Z2166,Z2166⟩,⟨(R u127 Z3259 127),(R Z7155 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z353,(R (R Z5048 u56 56) u76 76),Z353,Z353⟩,⟨Z1381,Z6044,Z1381,Z1381⟩,⟨Z2478,Z6737,Z2478,Z2478⟩,⟨Z3510,(R Z7424 u98 98),Z3510,Z3510⟩⟩,⟨⟨Z579,(R (R Z5234 u26 26) u90 90),Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6267,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2847 127),(R Z6836 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3745,(R (R Z7535 u88 88) u110 110),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5531 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118),Z6448,(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118)⟩,⟨Z3086,(R Z6992 u98 98),Z3086,Z3086⟩,⟨(R (R Z4135 u26 26) u90 90),(R Z7657 u116 116),(R (R Z4135 u26 26) u90 90),(R (R Z4135 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4400 u26 26) u90 90),(R Z7684 u110 110),(R u65 Z23 65)⟩,⟨(R u79 Z792 79),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z2035 36),Z6510,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3137 63),(R Z7068 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4902 u56 56),(R (R Z7792 u110 110) u118 118),(R u65 Z226 65)⟩,⟨Z1133,Z5956,Z1133,Z1133⟩,⟨Z2240,(R Z6660 u110 110),Z2240,Z2240⟩,⟨Z3318,(R Z7314 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z5102 u26 26) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1429,(R Z6092 u116 116),Z1429,Z1429⟩,⟨(R u49 Z2542 49),(R Z6779 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3586,(R (R Z7479 u44 44) u110 110),Z3586,Z3586⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5419 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6330 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2955 113),(R Z6864 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3813,(R (R Z7563 u88 88) u110 110),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4540 u112 112),(R Z7709 u116 116),(R u65 Z63 65)⟩,⟨Z949,(R (R Z5647 u56 56) u112 112),Z949,Z949⟩,⟨Z2107,(R Z6540 u98 98),Z2107,Z2107⟩,⟨Z3197,Z7109,Z3197,Z3197⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4933 u76 76) u112 112),(R (R (R Z7846 u44 44) u116 116) u118 118),(R u86 Z276 86)⟩,⟨(R Z1203 u22 22),Z5994,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2343 u110 110),(R (R Z6691 u110 110) u116 116),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3378,(R Z7353 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z455,(R Z5145 u56 56),Z455,Z455⟩,⟨Z1492,(R Z6132 u98 98),Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R (R Z6802 u88 88) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3637,(R Z7501 u88 88),Z3637,Z3637⟩⟩,⟨⟨Z694,(R Z5461 u56 56),Z694,Z694⟩,⟨(R Z1813 u100 100),(R Z6366 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2997,Z6889,Z2997,Z2997⟩,⟨Z3866,(R Z7602 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4770 u26 26) u90 90),(R (R Z7736 u44 44) u98 98),(R u65 Z128 65)⟩,⟨Z979,(R Z5749 u112 112),Z979,Z979⟩,⟨Z2136,(R Z6566 u98 98),Z2136,Z2136⟩,⟨(R u63 Z3247 63),Z7127,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4980 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1287 u81 81),(R Z6023 u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2374 u38 38),(R Z6717 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3452,(R Z7397 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z512,Z5192,Z512,Z512⟩,⟨(R u86 Z1534 86),(R Z6238 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6824 u44 44),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3703,(R (R Z7520 u88 88) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5515 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1893 u38 38),(R Z6410 u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3045 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z4056 u76 76),Z7642,(R Z4056 u76 76),(R Z4056 u76 76)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4822 u26 26) u90 90) u112 112),(R (R (R Z7760 u44 44) u98 98) u116 116),(R Z188 u76 76)⟩,⟨(R u86 Z1051 86),(R Z5849 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2184 u98 98) u110 110),(R Z6615 u110 110),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R u127 Z3263 127),Z7162,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z365,(R (R Z5055 u56 56) u76 76),Z365,Z365⟩,⟨Z1392,Z6054,Z1392,Z1392⟩,⟨(R u49 Z2511 49),(R Z6743 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3524,(R Z7431 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z590 u44 44),Z5247,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1606,(R Z6287 u118 118),Z1606,Z1606⟩,⟨Z2855,(R Z6840 u98 98),Z2855,Z2855⟩,⟨Z3759,(R (R Z7542 u88 88) u110 110),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5537 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,(R Z6454 u98 98),Z1977,Z1977⟩,⟨Z3100,(R (R Z6998 u98 98) u116 116),Z3100,Z3100⟩,⟨(R (R Z4200 u26 26) u90 90),(R Z7662 u44 44),(R (R Z4200 u26 26) u90 90),(R (R Z4200 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4411 u26 26) u56 56) u90 90),(R Z7688 u98 98),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5578 u26 26) u56 56) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z2059 102),(R Z6521 u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3154 127),(R Z7083 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4907 u26 26) u76 76) u90 90),(R (R Z7808 u44 44) u110 110),(R u65 Z238 65)⟩,⟨Z1150,Z5967,Z1150,Z1150⟩,⟨(R (R Z2291 u76 76) u112 112),Z6672,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3322,(R (R Z7318 u88 88) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5108 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6098,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2547 49),Z6784,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3604,(R (R Z7486 u116 116) u118 118),Z3604,Z3604⟩⟩,⟨⟨Z676,(R (R (R Z5427 u26 26) u90 90) u112 112),Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6342 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2965,(R Z6870 u110 110),Z2965,Z2965⟩,⟨Z3823,(R Z7573 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4712 u56 56) u112 112),Z7722,(R u82 (R u65 Z69 65) 82)⟩,⟨Z960,(R Z5704 u112 112),Z960,Z960⟩,⟨Z2112,(R Z6547 u98 98),Z2112,Z2112⟩,⟨Z3216,(R Z7113 u44 44),Z3216,Z3216⟩⟩,⟨⟨(R u86 Z285 86),(R Z4965 u76 76),(R (R Z7850 u110 110) u116 116),(R u86 Z285 86)⟩,⟨Z1235,Z6003,Z1235,Z1235⟩,⟨Z2349,(R Z6700 u110 110),Z2349,Z2349⟩,⟨Z3395,(R (R Z7358 u98 98) u110 110),Z3395,Z3395⟩⟩,⟨⟨Z472,Z5173,Z472,Z472⟩,⟨Z1497,Z6143,Z1497,Z1497⟩,⟨Z2700,Z6807,Z2700,Z2700⟩,⟨Z3644,(R Z7506 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z703,(R Z5499 u112 112),Z703,Z703⟩,⟨(R u36 Z1819 36),(R (R Z6382 u44 44) u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z3008,(R Z6918 u88 88),Z3008,Z3008⟩,⟨Z3878,(R (R Z7624 u44 44) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z141,(R Z4780 u112 112),(R Z7740 u98 98),Z141⟩,⟨Z989,(R Z5819 u112 112),Z989,Z989⟩,⟨Z2144,(R Z6584 u44 44),Z2144,Z2144⟩,⟨(R u127 Z3251 127),(R (R Z7132 u44 44) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5009 u56 56) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1350,Z6028,Z1350,Z1350⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6722,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3463,(R Z7402 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5223 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1542,Z6248,Z1542,Z1542⟩,⟨Z2806,Z6828,Z2806,Z2806⟩,⟨Z3719,(R (R Z7525 u88 88) u98 98),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5520 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1899 102),(R Z6430 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3056 127),Z6973,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4072 u76 76),(R (R Z7647 u44 44) u98 98),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4852,(R (R (R Z7764 u98 98) u110 110) u118 118),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),(R (R Z5863 u56 56) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z6623 u118 118),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u63 Z3268 63),(R (R Z7167 u110 110) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z375,Z5067,Z375,Z375⟩,⟨Z1400,(R Z6063 u98 98),Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z6747,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3545,(R Z7444 u98 98),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z622 15),Z5267,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1630,(R Z6294 u88 88),Z1630,Z1630⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z6844 u98 98) u110 110),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3763,(R (R Z7548 u88 88) u110 110),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5541 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2004,(R Z6474 u44 44),Z2004,Z2004⟩,⟨Z3110,(R Z7024 u116 116),Z3110,Z3110⟩,⟨Z4320,(R Z7670 u116 116),Z4320,Z4320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29186 ok29186)
