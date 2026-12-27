import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28502 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94568939520044) (lf 90117) (lf 90117)) (node (lf 32438747504683) (lf 927836086473326636) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 1062972121162809418) (lf 1663051) (lf 1663051)) (node (lf 139104664461493) (lf 909834881834975268) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2885902347) (lf 774698307187736592) (lf 2885902347) (lf 2885902347)) (node (lf 102816619602099) (lf 1080962874132398132) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 7231952413996934955016) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754468946156) (lf 1098976173398392882) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14161207443) (lf 98962489376792) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 1135017065582428232) (lf 3825655861) (lf 3825655861)) (node (lf 1925351) (lf 7231889365801174908940) (lf 1925351) (lf 1925351)) (node (lf 3424553) (lf 1098986069003403332) (lf 3424553) (lf 3424553))) (node (node (lf 270359) (lf 819740899725983772) (lf 270359) (lf 270359)) (node (lf 532543) (lf 105013292859412) (lf 532543) (lf 532543)) (node (lf 132507057823917) (lf 81370840268820) (lf 132507057823917) (lf 132507057823917)) (lf 3178861))) (node (node (node (lf 1335443) (lf 1116994973108994106) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 1080958476085788716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 565261) (lf 7748263089678137262088) (lf 565261) (lf 565261)) (node (lf 16577880279) (lf 1062964968028782628) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720907) (lf 1134986279256588304) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834789) (lf 981884780768084022) (lf 33538661834789) (lf 33538661834789)) (node (lf 136354006221000) (lf 8707745983091911983112) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023663) (lf 7748515317645549535288) (lf 2023663) (lf 2023663))) (node (node (lf 810733704834072708) (lf 5637668888) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120705081) (lf 1117012562409160794) (lf 8120705081) (lf 8120705081)) (node (lf 6778560549) (lf 118756651532300) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 1062968273408983122) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 1116978477548437532) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 115461539381284) (lf 1614019) (lf 1614019)) (node (lf 16175194287) (lf 972892978165727252) (lf 16175194287) (lf 16175194287)) (lf 3506553))) (node (node (node (lf 10000375941) (lf 10939531348) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 900815589428756526) (lf 11611234445) (lf 11611234445)) (node (lf 16174882961) (lf 8707529810309797806088) (lf 16174882961) (lf 16174882961)) (node (lf 136905641107641) (lf 91266444918822) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745239183) (lf 819740897712504856) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 9298239979323086733370) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 745557) (lf 1098997065461956616) (lf 745557) (lf 745557)) (node (lf 17249050873) (lf 1098979471933636664) (lf 17249050873) (lf 17249050873))) (node (node (lf 31337759285257) (lf 138546787287064) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 118760074706952) (lf 138001260109995) (lf 138001260109995)) (node (lf 8121032807) (lf 972892977628856332) (lf 8121032807) (lf 8121032807)) (lf 3293509)) (node (node (lf 417827) (lf 1080949679992864796) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 860285396771553322) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17248952557) (lf 1062940778772611108) (lf 17248952557) (lf 17248952557)) (lf 89620666875928))) (node (node (node (lf 7305658333200028598407) (lf 810727101253746704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 927840484519837748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 7231871349203642138632) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315707) (lf 93465468174378) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940489) (lf 927836086473162776) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 117654187327552) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 76969840771084) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 134148204068924) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 8855211860285916020764) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 105012756185100) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846250187) (lf 81370840072212) (lf 16846250187) (lf 16846250187)) (lf 3342675)) (node (node (lf 8486322024707295297670) (lf 9297969755648862617644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 122610043519032) (lf 1646665) (lf 1646665)) (node (lf 16846315699) (lf 1098976173398310948) (lf 16846315699) (lf 16846315699)) (lf 927831143905607708)))) (node (node (node (node (lf 1106053) (lf 95668451147822) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 94564442964012) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410416439435) (lf 129757339123820) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117027414004498612) (lf 1062957271447273508) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11476770955) (lf 810727103401459728) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 7379535399074901999670) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 8707691939896383438856) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056879) (lf 9002956961756329164850) (lf 1056879) (lf 1056879))) (node (node (lf 7748434236364146507923) (lf 100059853537304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 1135020364117213262) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925315) (lf 8707628891700623392780) (lf 1925315) (lf 1925315)) (node (lf 3326251) (lf 1062968272603676742) (lf 3326251) (lf 3326251))) (node (node (lf 86441664369572614215221262) (lf 7600896313666168111132) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 882810540257738772) (lf 1564859) (lf 1564859)) (node (lf 9298240007368016167084) (lf 7453367392674450538516) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3457393))) (node (node (node (lf 1409359877) (lf 119857706909760) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1080958476085887020) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879339945998) (lf 9002641686692668473352) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577650871) (lf 134154915053604) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293049477) (lf 981863889644453904) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 102260219052090) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855819) (lf 8707754990291166740488) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445859000902036996286) (lf 9002893914660080746552) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 810733704834072708) (lf 138546787123224) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416630964) (lf 9298276037806919712880) (lf 12416630964) (lf 12416630964)) (node (lf 134156258156740) (lf 7305793435686459179020) (lf 134156258156740) (lf 134156258156740)) (node (lf 3277117) (lf 129756868477032) (lf 3277117) (lf 3277117))) (node (node (lf 6509830173) (lf 900805693824106524) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 134153237332004) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 1062968269248233492) (lf 16040911023) (lf 16040911023)) (lf 3416479))) (node (node (node (lf 1105927) (lf 981902377450422358) (lf 1105927) (lf 1105927)) (node (lf 129753983303820) (lf 981880382721572910) (lf 129753983303820) (lf 129753983303820)) (node (lf 16107815056) (lf 801715503818375176) (lf 16107815056) (lf 16107815056)) (node (lf 9445854497302812229816) (lf 909818391173873702) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11745222791) (lf 85767544340504) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 1080973869248479296) (lf 134702591025301) (lf 134702591025301)) (node (lf 745501) (lf 666609713080860684) (lf 745501) (lf 745501)) (node (lf 3162371) (lf 945863679390810172) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450345598984) (lf 136347495694360) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126004372998078634) (lf 860268902083624972) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8121032777) (lf 1062926485121990668) (lf 8121032777) (lf 8121032777)) (lf 3260743)) (node (node (lf 88255274414894044026257412) (lf 9298275991627431346204) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 113812943986823) (lf 860288695843356722) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852679251) (lf 882798990016725028) (lf 7852679251) (lf 7852679251)) (lf 102265520603160))) (node (node (node (lf 40133852274697) (lf 1116971880478343184) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174653585) (lf 1135006070465888308) (lf 16174653585) (lf 16174653585)) (node (lf 7852433491) (lf 8707610875103090622472) (lf 7852433491) (lf 7852433491)) (node (lf 9298289549712696230074) (lf 8707746001783609655338) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805715081) (lf 94564442800152) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 131948912312384) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 945832893064970252) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 9002902928456405270596) (lf 3424537) (lf 3424537))) (node (node (lf 33537050976269) (lf 7600842270470639566876) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311925) (lf 1004411577950584844) (lf 68723839311925) (lf 68723839311925)) (node (lf 1941613) (lf 747678908983590932) (lf 1941613) (lf 1941613)) (lf 3375457)) (node (node (lf 3825524745) (lf 819749696624312364) (lf 3825524745) (lf 3825524745)) (node (lf 57729259970569) (lf 12818645052) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727597867093) (lf 909828284765110308) (lf 68727597867093) (lf 68727597867093)) (lf 1080953531236483100)))) (node (node (node (node (lf 1597573) (lf 100066497396790) (lf 1597573) (lf 1597573)) (node (lf 102815948431499) (lf 7600959372857044434988) (lf 102815948431499) (lf 102815948431499)) (node (lf 1053962173196812426) (lf 630578717038575624) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147495) (lf 1062958370958917668) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476885643) (lf 837748699823554576) (lf 11476885643) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 900819985864589366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 118756383096840) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105595) (lf 1098976173398753330) (lf 2105595) (lf 2105595))) (node (node (lf 46732801155093) (lf 1135007169977434136) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136281) (lf 1135024762163740756) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315726437) (lf 7231952416195958210572) (lf 7315726437) (lf 7315726437)) (node (lf 3506479) (lf 972892981789605962) (lf 3506479) (lf 3506479))) (node (node (lf 1564833) (lf 9150422815860589019164) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705601592) (lf 105014500835364) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1135039063399366828) (lf 8707745989688981749780) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3178869))) (node (node (node (lf 2483134469) (lf 136352529055808) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 6862999539014284247086) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197967) (lf 6567707497755597504520) (lf 13893197967) (lf 13893197967)) (node (lf 13872496543863466164280) (lf 765703200144965670) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 774704907479523466) (lf 981863890047156240) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64325524332597) (lf 1116994970222854202) (lf 64325524332597) (lf 64325524332597)) (node (lf 1126021967331868874) (lf 909801898499457032) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658067553) (lf 972888582535069752) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838675991) (lf 1117002666804314136) (lf 5838675991) (lf 5838675991)) (node (lf 16644513972) (lf 860278797419986952) (lf 16644513972) (lf 16644513972)) (node (lf 6912794663) (lf 8707745985290935238668) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 4362346513) (lf 85768350105628) (lf 4362346513) (lf 4362346513)) (node (lf 125357748953282) (lf 105014501015590) (lf 125357748953282) (lf 125357748953282)) (node (lf 13577380161132323242088) (lf 765703198936973348) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506559))) (node (node (node (lf 10134560903) (lf 1080983768276009050) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 819754093865517108) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 891787497707962376) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2056315) (lf 1062968270456193062) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 1116978477548142616) (lf 1187857) (lf 1187857)) (node (lf 134152768102548) (lf 113256140750912) (lf 134152768102548) (lf 134152768102548)) (node (lf 6510256157) (lf 972858892767887372) (lf 6510256157) (lf 6510256157)) (node (lf 3293443) (lf 108858631045180) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 1135043453861691416) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 860278797688422412) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315742763) (lf 801722100888141844) (lf 7315742763) (lf 7315742763)) (lf 3359055)) (node (node (lf 100617059360903) (lf 783720899605282860) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023109831) (lf 118760075051058) (lf 127008023109831) (lf 127008023109831)) (node (lf 7718199347) (lf 1062942977795899428) (lf 7718199347) (lf 7718199347)) (lf 136350381572120))) (node (node (node (lf 79174032212100) (lf 702640712344371216) (lf 79174032212100) (lf 79174032212100)) (node (lf 131953073684624) (lf 9298059832039456702516) (lf 131953073684624) (lf 131953073684624)) (node (lf 64327135158293) (lf 7305676339897124077576) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566525) (lf 1062968270724628522) (lf 8389566525) (lf 8389566525))) (node (node (lf 3422724115) (lf 810743593928343576) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 1135039055815114816) (lf 135801968320663) (lf 135801968320663)) (node (lf 942183) (lf 1098955282677268492) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 9002920942854914785348) (lf 3473695) (lf 3473695))) (node (node (lf 86322065875085) (lf 810733699129049116) (lf 86322065875085) (lf 86322065875085)) (node (lf 33538661785629) (lf 118760074739724) (lf 33538661785629) (lf 33538661785629)) (node (lf 68727060930605) (lf 801722104512135188) (lf 68727060930605) (lf 68727060930605)) (lf 3514795)) (node (node (lf 7046897701) (lf 7600896322462261133356) (lf 7046897701) (lf 7046897701)) (node (lf 14564270279) (lf 1062957277017636932) (lf 14564270279) (lf 14564270279)) (node (lf 112434528969722038816768052) (lf 1098979471933243428) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 810742501865848876)))) (node (node (node (node (lf 1597575) (lf 102265520816186) (lf 1597575) (lf 1597575)) (node (lf 129204361715851) (lf 9298059827641410191404) (lf 129204361715851) (lf 129204361715851)) (node (lf 893003) (lf 630578718649188360) (lf 893003) (lf 893003)) (node (lf 16712130803) (lf 111057654333476) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 79170474868752) (lf 1155085) (lf 1155085)) (node (lf 33538930286643) (lf 1135007169977516086) (lf 33538930286643) (lf 33538930286643)) (node (lf 136903762043081) (lf 7453367386077380771848) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056439) (lf 1062950674377441336) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371454885892) (lf 1116994970222805016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639449) (lf 136347495694420) (lf 3825639449) (lf 3825639449)) (node (lf 7315693637) (lf 8707691942095406694412) (lf 7315693637) (lf 7315693637)) (node (lf 3326259) (lf 1062960569982451786) (lf 3326259) (lf 3326259))) (node (node (lf 1826971) (lf 85767544635420) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 12818284580) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 972888580119150612) (lf 7449731119) (lf 7449731119)) (lf 3342709))) (node (node (node (lf 4630814725) (lf 1117002671837872200) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723149) (lf 9297969756748374245422) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 7305577260705321746440) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905775554745) (lf 972878685722312742) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301739535) (lf 1134986279256850448) (lf 5301739535) (lf 5301739535)) (node (lf 33538661720085) (lf 9298059835337991585850) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510305365) (lf 8707809033486695284744) (lf 6510305365) (lf 6510305365)) (node (lf 8658034753) (lf 118759604682808) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 119852807913496) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 105012487749640) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 972888579582279692) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 10805805200) (lf 963856088607408156) (lf 10805805200) (lf 10805805200)) (node (lf 125357547602052) (lf 118760074952742) (lf 125357547602052) (lf 125357547602052)) (node (lf 1657395039200706664) (lf 882796790993436708) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 89619861864464))) (node (node (node (lf 13355835527) (lf 138549404860512) (lf 13355835527) (lf 13355835527)) (node (lf 11745419407) (lf 837768493180338228) (lf 11745419407) (lf 11745419407)) (node (lf 133605361377491) (lf 1062924286098178056) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 828755793951522858) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971768328) (lf 819749693805658136) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93694038668630720082395158) (lf 6443139136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1024085) (lf 747674506507878412) (lf 1024085) (lf 1024085)) (node (lf 3440913) (lf 14496366652) (lf 3440913) (lf 3440913))) (node (node (lf 12550627475) (lf 7379472334386467536924) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 860285394758287372) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906726091) (lf 891794094777729044) (lf 15906726091) (lf 15906726091)) (lf 3162451)) (node (node (lf 819750800901554310) (lf 7379508371979579588652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7896134315035445444742) (lf 105015708975160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443662515) (lf 909824986230177828) (lf 16443662515) (lf 16443662515)) (lf 810737553593761820))) (node (node (node (lf 109960827576454) (lf 9297861653864642740240) (lf 109960827576454) (lf 109960827576454)) (node (lf 32439284441139) (lf 1080962874132299828) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 801715504489578504) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719085) (lf 828760194950823986) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10403094675) (lf 819754091852234776) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 109957605916744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 747674510937079820) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 118760409989188) (lf 3227941) (lf 3227941))) (node (node (lf 87971467575444) (lf 810733701276532764) (lf 87971467575444) (lf 87971467575444)) (node (lf 95509714830349899919687724) (lf 1062954524816015372) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 139104396091627) (lf 972878684514353172) (lf 139104396091627) (lf 139104396091627)) (lf 3260771)) (node (node (lf 1333122668064718884) (lf 8855274919476792344620) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 13490495625) (lf 1062958376529264710) (lf 13490495625) (lf 13490495625)) (node (lf 139104664576181) (lf 6979813412) (lf 139104664576181) (lf 139104664576181)) (lf 94568939257900))))) (node (node (node (node (node (lf 155653) (lf 1080958479508570156) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 94563637657644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107553867) (lf 115461539561554) (lf 6107553867) (lf 6107553867)) (node (lf 1135043461982863588) (lf 945863679390810148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033517067) (lf 9150359758868735950864) (lf 5033517067) (lf 5033517067)) (node (lf 100617462112403) (lf 1116991671688233012) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415315) (lf 7305739390291907379208) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105000128748) (lf 9002893911361545863218) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12013756563) (lf 1080962874132037656) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 9298239987019668127816) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990887) (lf 7305676342096147333132) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 9003074065242245660740) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 9297978754052024352796) (lf 270351) (lf 270351)) (node (lf 516155) (lf 860278798225293332) (lf 516155) (lf 516155)) (node (lf 139104396091565) (lf 1062930883168141332) (lf 139104396091565) (lf 139104396091565)) (lf 3244397))) (node (node (node (lf 7158066364012550996100) (lf 1135009371618508858) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 1135001672419541036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315431437) (lf 972854494452875272) (lf 7315431437) (lf 7315431437)) (node (lf 16577880247) (lf 1098993765584617508) (lf 16577880247) (lf 16577880247))) (node (node (lf 95118293049483) (lf 900799095949033488) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538661834773) (lf 1135007169977778230) (lf 33538661834773) (lf 33538661834773)) (node (lf 16644776136) (lf 9002893888271801679880) (lf 16644776136) (lf 16644776136)) (node (lf 2023615) (lf 972885284000137272) (lf 2023615) (lf 2023615))) (node (node (lf 85771907383428) (lf 6442975256) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023577) (lf 1135026961187078234) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443613413) (lf 76972793757708) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 1098997070428012626) (lf 3391803) (lf 3391803))) (node (node (lf 2214830105) (lf 1134992876326354972) (lf 2214830105) (lf 2214830105)) (node (lf 1630403) (lf 14497079332) (lf 1630403) (lf 1630403)) (node (lf 16040943823) (lf 945837292588253204) (lf 16040943823) (lf 16040943823)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 13087014996) (lf 13221601413) (lf 13221601413)) (node (lf 15906218155) (lf 927837187193028654) (lf 15906218155) (lf 15906218155)) (node (lf 16107815112) (lf 9002677715489687502856) (lf 16107815112) (lf 16107815112)) (node (lf 141303956054201) (lf 972885282792177702) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13892722831) (lf 837755296490422296) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740181) (lf 9298276008120105762874) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389353557) (lf 1062924286098735112) (lf 8389353557) (lf 8389353557)) (node (lf 17249050865) (lf 9003074058645175894072) (lf 17249050865) (lf 17249050865))) (node (node (lf 84626873552489231146975240) (lf 119853210615832) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109979) (lf 105012488110088) (lf 138001260109979) (lf 138001260109979)) (node (lf 66528037642313) (lf 945832894541742092) (lf 66528037642313) (lf 66528037642313)) (lf 3342661)) (node (node (lf 1368227) (lf 1116978477548699676) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 882810541734133802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974509) (lf 1098969576328445988) (lf 1974509) (lf 1974509)) (lf 94568939094040))) (node (node (node (lf 1122313) (lf 79169132363792) (lf 1122313) (lf 1122313)) (node (lf 11745468561) (lf 98961684168756) (lf 11745468561) (lf 11745468561)) (node (lf 1089990970752647314) (lf 7453232278088559411208) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 1062942977796046890) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805715085) (lf 94563637493784) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 1080981565829988416) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 882782497342259212) (lf 778331) (lf 778331)) (node (lf 3293461) (lf 1099008059235991612) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 9150359765465805717532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 122604942229516) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250155) (lf 1062930883167944724) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 3825524773) (lf 6863008545114027376684) (lf 3825524773) (lf 3825524773)) (node (lf 57729259987013) (lf 105015709335608) (lf 57729259987013) (lf 57729259987013)) (node (lf 16309182643) (lf 101159096746020) (lf 16309182643) (lf 16309182643)) (lf 89620667334684)))) (node (node (node (node (lf 1138821) (lf 837768497676632116) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 1080958476085624876) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173398212802) (lf 129755190755432) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135041812513980596) (lf 1098986069003108388) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624254603) (lf 810727104206766096) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 837769591886659638) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 882780298319200264) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 118759202029618) (lf 1007727) (lf 1007727))) (node (node (lf 1220629) (lf 900819985864507416) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 981897974907617358) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925283) (lf 801717703512834060) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 1098997069622706246) (lf 3391789) (lf 3391789))) (node (node (lf 1319067) (lf 837755298235498524) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 909832138022010900) (lf 1564855) (lf 1564855)) (node (lf 1080994218402152620) (lf 7748515297854340235284) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 10939531328) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 1116987273641721900) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879339913230) (lf 666607514057605128) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2039929) (lf 129749620686884) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 79171280338960) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412501) (lf 981886979388473402) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 9002902895471056437256) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 972886383511781432) (lf 2105473) (lf 2105473))) (node (node (lf 98966516703364) (lf 109956800512024) (lf 98966516703364) (lf 98966516703364)) (node (lf 136351858475188) (lf 107764958093380) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892455) (lf 7453367388276404027404) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 134154915053672) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 9298059818845317169180) (lf 2214797329) (lf 2214797329)) (node (lf 5704851525) (lf 860280998456541222) (lf 5704851525) (lf 5704851525)) (node (lf 16040714415) (lf 1098997066267262996) (lf 16040714415) (lf 16040714415)) (lf 3539325))) (node (node (node (lf 4764803079) (lf 117658683703382) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 1116988373153349678) (lf 1433647) (lf 1433647)) (node (lf 131955221397648) (lf 828737101985251336) (lf 131955221397648) (lf 131955221397648)) (node (lf 1121531563521802424) (lf 972892979373686822) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13892706439) (lf 981870486713761816) (lf 13892706439) (lf 13892706439)) (node (lf 101167217918100) (lf 1117002666804314176) (lf 101167217918100) (lf 101167217918100)) (node (lf 8389353501) (lf 6789068428839538032652) (lf 8389353501) (lf 8389353501)) (node (lf 3187075) (lf 118760409694268) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345582600) (lf 138546787385368) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126004372998078618) (lf 1004384090159480844) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807751488355205487820872) (lf 1098955282677825548) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293511)) (node (node (lf 1368103) (lf 6862972516317008347180) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 882810542271004722) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679219) (lf 891806189405683748) (lf 7852679219) (lf 7852679219)) (lf 10939269144))) (node (node (node (lf 4899086345) (lf 6641530507245635469328) (lf 4899086345) (lf 4899086345)) (node (lf 11678351504) (lf 900818887158333492) (lf 11678351504) (lf 11678351504)) (node (lf 5704933397) (lf 9002758780282980319240) (lf 5704933397) (lf 5704933397)) (node (lf 2072701) (lf 891806191687614506) (lf 2072701) (lf 2072701))) (node (node (lf 1187977) (lf 1080958476085461016) (lf 1187977) (lf 1187977)) (node (lf 135802102669463) (lf 136347495694400) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827031) (lf 118756651335692) (lf 1827031) (lf 1827031)) (node (lf 3473689) (lf 972888583340376132) (lf 3473689) (lf 3473689))) (node (node (lf 1946329101) (lf 783712103512260636) (lf 1946329101) (lf 1946329101)) (node (lf 35738221912093) (lf 909832137485139980) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389501035) (lf 801722101559345172) (lf 8389501035) (lf 8389501035)) (lf 3440993)) (node (node (lf 7046897703) (lf 9150404810258172526636) (lf 7046897703) (lf 7046897703)) (node (lf 1477220814650114056) (lf 909834889686761540) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68727597867061) (lf 118759604289572) (lf 68727597867061) (lf 68727597867061)) (lf 1116982328255512604)))) (node (node (node (node (lf 1138823) (lf 100066497658934) (lf 1138823) (lf 1138823)) (node (lf 129205167038635) (lf 8043681230626878980140) (lf 129205167038635) (lf 129205167038635)) (node (lf 614469) (lf 6124949611188743929864) (lf 614469) (lf 614469)) (node (lf 8121147479) (lf 1098987168514752548) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 7379535378184181071888) (lf 13624369291) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 100061195796534) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571222) (lf 74773770502152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105591) (lf 882806686598266936) (lf 2105591) (lf 2105591))) (node (node (lf 46732801187861) (lf 102258876825624) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 119853210615892) (lf 4362543157) (lf 4362543157)) (node (lf 7047258181) (lf 7453313345080875483148) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 945866979402203210) (lf 3162419) (lf 3162419))) (node (node (lf 1269911) (lf 9297996768450533867548) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 105014769303588) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 9002893894868871446548) (lf 1957999) (lf 1957999)) (lf 3228021))) (node (node (node (lf 4630618117) (lf 138549404860480) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 810743594733699118) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714439) (lf 6789068426640514777096) (lf 16040714439) (lf 16040714439)) (node (lf 13872528070710259417144) (lf 765703203097755686) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 774704907278172292) (lf 9298140877041540218896) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638464533) (lf 1135009369000771642) (lf 31339638464533) (lf 31339638464533)) (node (lf 999919527894007962) (lf 8707773004689676255240) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658067521) (lf 8707773031077955321912) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838921751) (lf 1135017065582231576) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 860280996443275272) (lf 1531963) (lf 1531963)) (node (lf 16040911047) (lf 9002893890470824935436) (lf 16040911047) (lf 16040911047)) (lf 3473729)) (node (node (lf 6509830161) (lf 1080949679992766492) (lf 6509830161) (lf 6509830161)) (node (lf 109964384813188) (lf 882810541465698342) (lf 109964384813188) (lf 109964384813188)) (node (lf 1657386792662171752) (lf 801731996492808228) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 734172510832263184))) (node (node (node (lf 11208302727) (lf 1135026963804553306) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 837768491032854580) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 909801896485879816) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615675) (lf 1098997067475222566) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224988445433233416) (lf 1134992876326060056) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 1117005965339246656) (lf 1499191) (lf 1499191)) (node (lf 1024097) (lf 666609717644263436) (lf 1024097) (lf 1024097)) (node (lf 3318163) (lf 118760812396604) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 6641602571436743295004) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 1004393985764278284) (lf 35738222026797) (lf 35738222026797)) (node (lf 7181262891) (lf 828743699055018004) (lf 7181262891) (lf 7181262891)) (lf 3440975)) (node (node (lf 127005875364007) (lf 6715425585324827770924) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393151111) (lf 105015306682418) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577896691) (lf 828760191729549348) (lf 16577896691) (lf 16577896691)) (lf 136352529055768))) (node (node (node (lf 900799099506311300) (lf 8043483056850111528976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107552912) (lf 963869282075836468) (lf 16107552912) (lf 16107552912)) (node (lf 7852433477) (lf 972870987127537672) (lf 7852433477) (lf 7852433477)) (node (lf 8389500989) (lf 1062942977796407338) (lf 8389500989) (lf 8389500989))) (node (node (lf 5570207763) (lf 927837185984806936) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1135043453861691456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 6789149493632830849036) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 972892981386952772) (lf 3490079) (lf 3490079))) (node (node (lf 88521223348365) (lf 7379508363183486566428) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810925) (lf 122610043158540) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584194605) (lf 9002812830075578630164) (lf 7584194605) (lf 7584194605)) (lf 3539297)) (node (node (lf 7046733833) (lf 837764094328520748) (lf 7046733833) (lf 7046733833)) (node (lf 13490512009) (lf 1062972120760156228) (lf 13490512009) (lf 13490512009)) (node (lf 112434676543674628493180980) (lf 107756703416356) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 819749701120606252)))) (node (node (node (node (lf 1204363) (lf 963872585778118714) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 927836087681400876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 614413) (lf 7231754255613330292744) (lf 614413) (lf 614413)) (node (lf 16712130791) (lf 1062960569982205988) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946296333) (lf 79171280175120) (lf 1946296333) (lf 1946296333)) (node (lf 31339638579237) (lf 100062001266742) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564376776) (lf 7748515291257270468616) (lf 14564376776) (lf 14564376776)) (node (lf 2056431) (lf 1098979471933276216) (lf 2056431) (lf 2056431))) (node (node (lf 83418980840616371656237060) (lf 1135009369000722456) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639541) (lf 138546787385428) (lf 8120639541) (lf 8120639541)) (node (lf 7315693605) (lf 9002839847275296391180) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 1098989367538286666) (lf 3424565) (lf 3424565))) (node (node (lf 1237135) (lf 981870486714056732) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 107764957872164) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 909808495569223700) (lf 16175194347) (lf 16175194347)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 113260637192270) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856059428) (lf 927837185984954414) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16174932169) (lf 7748299118475156291592) (lf 16174932169) (lf 16174932169)) (node (lf 136905775325369) (lf 828753597881057318) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5301985295) (lf 774704900767711256) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299813) (lf 102261024522298) (lf 64325524299813) (lf 64325524299813)) (node (lf 794715) (lf 9002956938666584981512) (lf 794715) (lf 794715)) (node (lf 8657969249) (lf 1062968271664152632) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 6443139096) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 882810539452432392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15503777959) (lf 909804097522712588) (lf 15503777959) (lf 15503777959)) (lf 3178821)) (node (node (lf 303139) (lf 981870487116922908) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 105014501376038) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194349) (lf 909818389160312868) (lf 16175194349) (lf 16175194349)) (lf 981874338628845584))) (node (node (node (lf 11208417415) (lf 138551552344160) (lf 11208417415) (lf 11208417415)) (node (lf 16040452263) (lf 8855274923874838855732) (lf 16040452263) (lf 16040452263)) (node (lf 120410953375891) (lf 1098953083654012936) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599003) (lf 972878685990748202) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956877) (lf 837764092583575576) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 131948912214080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696349) (lf 765688905285795852) (lf 696349) (lf 696349)) (node (lf 3457297) (lf 129756868476988) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 7600833263271384809500) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 1004400582834143244) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906726059) (lf 909808493555646484) (lf 15906726059) (lf 15906726059)) (lf 3195219)) (node (node (lf 1035927981531652258) (lf 810742496564248620) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486430125394151096454) (lf 882810542673657912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577880275) (lf 118759201587236) (lf 16577880275) (lf 16577880275)) (lf 819744752848519196))) (node (node (node (lf 109960827576452) (lf 6641602564839673528336) (lf 109960827576452) (lf 109960827576452)) (node (lf 92484965266054652776169490) (lf 1116991671688134708) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1761367) (lf 972875385174114312) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975724) (lf 9002839868166017318962) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12013707411) (lf 98960341893144) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1135017065582329928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 8707610877302113878028) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 1062968272469459012) (lf 3260709) (lf 3260709))) (node (node (lf 87971467575436) (lf 8855247889082935050268) (lf 87971467575436) (lf 87971467575436)) (node (lf 95509714816837451367415836) (lf 1062972117002059788) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 132507057873069) (lf 828743702276407316) (lf 132507057873069) (lf 132507057873069)) (lf 3309923)) (node (node (lf 1333122668064718856) (lf 9150422824656682041388) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 119310502109321) (lf 122610043666506) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104933028069) (lf 129749620326436) (lf 139104933028069) (lf 139104933028069)) (lf 927836092177694764))))) (node (node (node (node (node (lf 155659) (lf 1135001675037114412) (lf 155659) (lf 155659)) (node (lf 90068884532267570048622626) (lf 963864884029161516) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6107521035) (lf 1098993770618060882) (lf 6107521035) (lf 6107521035)) (node (lf 9298276040563618513076) (lf 118760409694244) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9597722763) (lf 810727102059282448) (lf 9597722763) (lf 9597722763)) (node (lf 133602945179827) (lf 1135006070466150452) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748119) (lf 972878683709046792) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754468897004) (lf 972886383109128242) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 14161240211) (lf 1135006070465789976) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 113256140800078) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892547) (lf 7453250294686092181516) (lf 1892547) (lf 1892547)) (node (lf 3244331) (lf 909835983359918150) (lf 3244331) (lf 3244331))) (node (node (lf 221199) (lf 837755296893321244) (lf 221199) (lf 221199)) (node (lf 516151) (lf 860280997248581652) (lf 516151) (lf 516151)) (node (lf 139104127590573) (lf 1098959680723976212) (lf 139104127590573) (lf 139104127590573)) (lf 3285391))) (node (node (node (lf 1089541) (lf 113260637044800) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 963864884700430380) (lf 1417261) (lf 1417261)) (node (lf 892941) (lf 630578721601978376) (lf 892941) (lf 892941)) (node (lf 16577781975) (lf 14496366628) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720901) (lf 900799096754339856) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299827) (lf 900822184887844922) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 972886380290555912) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 882806689014251576) (lf 1958111) (lf 1958111))) (node (node (lf 98966516703378) (lf 131948912050200) (lf 98966516703378) (lf 98966516703378)) (node (lf 8120639513) (lf 1117024657037197408) (lf 8120639513) (lf 8120639513)) (node (lf 15906676933) (lf 1062926485121630220) (lf 15906676933) (lf 15906676933)) (node (lf 3178813) (lf 1062964968028962898) (lf 3178813) (lf 3178813))) (node (node (lf 2214830097) (lf 7600959364060951412764) (lf 2214830097) (lf 2214830097)) (node (lf 1663171) (lf 12818645028) (lf 1663171) (lf 1663171)) (node (lf 16040943791) (lf 9002956945263654748180) (lf 16040943791) (lf 16040943791)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 138549404860500) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 9150512897748741242926) (lf 130303739125901) (lf 130303739125901)) (node (lf 13826064528) (lf 747672307484622856) (lf 13826064528) (lf 13826064528)) (node (lf 1153058410315284696) (lf 882796793409601574) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11745222795) (lf 85766202163224) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 109956800512064) (lf 134702591025331) (lf 134702591025331)) (node (lf 6107602973) (lf 1098953083654569992) (lf 6107602973) (lf 6107602973)) (node (lf 17249018097) (lf 891820483057057852) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330428900450345598996) (lf 1135026961187029016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260044443) (lf 1062954524547579912) (lf 138001260044443) (lf 138001260044443)) (node (lf 8121098345) (lf 118756651892748) (lf 8121098345) (lf 8121098345)) (lf 3162439)) (node (node (lf 1400995) (lf 1134992876326617116) (lf 1400995) (lf 1400995)) (node (lf 118211393167559) (lf 891817740988891178) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105585) (lf 828755793682972708) (lf 2105585) (lf 2105585)) (lf 98966985670680))) (node (node (node (lf 1677795335) (lf 79170474541072) (lf 1677795335) (lf 1677795335)) (node (lf 16174669997) (lf 98962489475124) (lf 16174669997) (lf 16174669997)) (node (lf 8929206034056095482002) (lf 972868788104249352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 7305793452179133595690) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805715085) (lf 963864884028997656) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669491) (lf 119853210615872) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 891789696731217932) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 972886384317087812) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 9297933718055750565916) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 882810539720867852) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772246187) (lf 1098959680723779604) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 2617548809) (lf 819749694476828716) (lf 2617548809) (lf 2617548809)) (node (lf 40136939708425) (lf 1098983324787834936) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224480056519836713138) (lf 882806686598234148) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 981874339434151964)))) (node (node (node (node (lf 1204357) (lf 98966985769012) (lf 1204357) (lf 1204357)) (node (lf 96218878664843) (lf 1116987273641459756) (lf 96218878664843) (lf 96218878664843)) (node (lf 981897982089117834) (lf 134153237332072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135043461982748852) (lf 118760543928356) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11476787339) (lf 8855247882485865283600) (lf 11476787339) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 9150422830154240180278) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 891787497708158984) (lf 135804116066455) (lf 135804116066455)) (node (lf 974959) (lf 1062968271261499442) (lf 974959) (lf 974959))) (node (node (lf 29139004497941) (lf 100061195714584) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655833) (lf 981902372551442516) (lf 3825655833) (lf 3825655833)) (node (lf 8929278100447367282850) (lf 8707664920497642422284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 1062958370959196230) (lf 3359023) (lf 3359023))) (node (node (lf 1319063) (lf 837755299040804892) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 105013293416468) (lf 1564847) (lf 1564847)) (node (lf 1135039063399415980) (lf 972885281584218132) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3506545))) (node (node (node (lf 4630585349) (lf 131952334995520) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898317) (lf 1135001672419639340) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893198023) (lf 6124985639985762959368) (lf 13893198023) (lf 13893198023)) (node (lf 113643749955258445950943288) (lf 134148204068900) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 702640716170477700) (lf 1116971880478834704) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286629) (lf 102261024358458) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407855771) (lf 7748542312855034740744) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067577) (lf 891813888269008952) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237015) (lf 109957605818392) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 1004379691844468744) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047274567) (lf 972885281047347212) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 1099008065946943596) (lf 3375425) (lf 3375425))) (node (node (lf 4362346521) (lf 927827291588378652) (lf 4362346521) (lf 4362346521)) (node (lf 97926681115941660810297348) (lf 860285396503117862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8855513644349823500462) (lf 1062930883168501780) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 119857706958938) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 6863008549512073887796) (lf 25841409253391) (lf 25841409253391)) (node (lf 16107765904) (lf 74770817515528) (lf 16107765904) (lf 16107765904)) (node (lf 1153058410315055288) (lf 945847188192903206) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 13892968591) (lf 85768349646872) (lf 13892968591) (lf 13892968591)) (node (lf 134152768102578) (lf 1135017065582231616) (lf 134152768102578) (lf 134152768102578)) (node (lf 794709) (lf 666609714691473420) (lf 794709) (lf 794709)) (node (lf 3219847) (lf 107759119401020) (lf 3219847) (lf 3219847))) (node (node (lf 3959660571) (lf 1117024657037197336) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 105012755988492) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925227) (lf 9003074034455920082956) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 3691372583) (lf 783720897457799212) (lf 3691372583) (lf 3691372583)) (node (lf 118210990497927) (lf 891817741525762098) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986896947) (lf 118758664650788) (lf 7986896947) (lf 7986896947)) (lf 13086752792))) (node (node (node (lf 4899151881) (lf 6862891436130552741904) (lf 4899151881) (lf 4899151881)) (node (lf 16107552940) (lf 8043681235024925491252) (lf 16107552940) (lf 16107552940)) (node (lf 64327135158341) (lf 765686707470549000) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566573) (lf 8707755008982864412714) (lf 8389566573) (lf 8389566573))) (node (node (lf 1319057) (lf 1116987273641295896) (lf 1319057) (lf 1319057)) (node (lf 100617327796375) (lf 138546787385408) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 76972793561100) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 909834883848290372) (lf 3490073) (lf 3490073))) (node (node (lf 4093878293) (lf 6715425576528734748700) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311917) (lf 1004413776973873164) (lf 68723839311917) (lf 68723839311917)) (node (lf 68726792478765) (lf 7305712375291212873748) (lf 68726792478765) (lf 68726792478765)) (lf 3473761)) (node (node (lf 7046750217) (lf 837764092986343468) (lf 7046750217) (lf 7046750217)) (node (lf 13490512069) (lf 1004413780731969604) (lf 13490512069) (lf 13490512069)) (node (lf 66528305913909) (lf 101162049536036) (lf 66528305913909) (lf 66528305913909)) (lf 1134996726765027356)))) (node (node (node (node (lf 1204359) (lf 1135007172595253302) (lf 1204359) (lf 1204359)) (node (lf 129204227498123) (lf 900814489917128748) (lf 129204227498123) (lf 129204227498123)) (node (lf 7315480645) (lf 6272523563778688778248) (lf 7315480645) (lf 7315480645)) (node (lf 8121147447) (lf 945866977925742628) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 9297996761853464100880) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 1080963973643763766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 1062924286098374664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105583) (lf 118759604322360) (lf 2105583) (lf 2105583))) (node (node (lf 83417800140907063963435012) (lf 900822184887795736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 1135026961187029076) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047258149) (lf 972878683977482252) (lf 7047258149) (lf 7047258149)) (node (lf 3227955) (lf 118760812642378) (lf 3227955) (lf 3227955))) (node (node (lf 1269903) (lf 900805692213428252) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601568) (lf 105015306240036) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211023) (lf 891794097059708948) (lf 7584211023) (lf 7584211023)) (lf 3277173))) (node (node (node (lf 2483200005) (lf 109956800512035) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 7379508373079091216430) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165199) (lf 666607515668217864) (lf 13893165199) (lf 13893165199)) (node (lf 13872528070710125199416) (lf 828753594928267302) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 774704907479523460) (lf 1080943082923098128) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 64325255864357) (lf 900822185693216826) (lf 64325255864357) (lf 64325255864357)) (node (lf 1126021967331868826) (lf 972892977360420872) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034801) (lf 972892980581646392) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 113255335444504) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 860285394489851912) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911015) (lf 891789699013197836) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 6510092321) (lf 1116978477548601372) (lf 6510092321) (lf 6510092321)) (node (lf 1026930679425286276) (lf 891817740720455718) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657395039200723052) (lf 828753594659684388) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 774708755769425936))) (node (node (node (lf 13355786375) (lf 1135026965952036954) (lf 13355786375) (lf 13355786375)) (node (lf 11745452199) (lf 7379535397975390371892) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 118756382900232) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255135803) (lf 1062940778773151782) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 783720896249823256) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 117653516222528) (lf 31339772796967) (lf 31339772796967)) (node (lf 794653) (lf 8707529812508821061644) (lf 794653) (lf 794653)) (node (lf 3326211) (lf 1062960569982206012) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 6862963500321660567580) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 860280996711710732) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040960235) (lf 81367887282196) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 127005338427527) (lf 6862999537914772619308) (lf 127005338427527) (lf 127005338427527)) (node (lf 127007486173319) (lf 1062954527366152242) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846332147) (lf 97860561813540) (lf 16846332147) (lf 16846332147)) (lf 138549404860440))) (node (node (node (lf 900799099506311300) (lf 702640713149677584) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107536528) (lf 981883680853753908) (lf 16107536528) (lf 16107536528)) (node (lf 5704818709) (lf 765686710423339016) (lf 5704818709) (lf 5704818709)) (node (lf 114852675792889672658419772) (lf 828760191998033970) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570453523) (lf 95663149137944) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 963880277192114248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 747674507984289804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 945863680867319876) (lf 3178789) (lf 3178789))) (node (node (lf 720662262378037388) (lf 810733700471226396) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570810909) (lf 105012756545548) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389500973) (lf 828743699323617300) (lf 8389500973) (lf 8389500973)) (lf 3162467)) (node (node (lf 7046897673) (lf 8043618180232095678508) (lf 7046897673) (lf 7046897673)) (node (lf 119310502125705) (lf 1098986074036666436) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104933028083) (lf 115454224334884) (lf 139104933028083) (lf 139104933028083)) (lf 837764099630121004)))) (node (node (node (node (lf 1335435) (lf 981886984287633466) (lf 1335435) (lf 1335435)) (node (lf 8633913991695816810658) (lf 9150512896649229615148) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7315480589) (lf 7305541231908302716936) (lf 7315480589) (lf 7315480589)) (node (lf 16712130775) (lf 1098989367538040868) (lf 16712130775) (lf 16712130775))) (node (node (lf 3020038157) (lf 1080943082922835984) (lf 3020038157) (lf 3020038157)) (node (lf 31339638579221) (lf 1116992771199762486) (lf 31339638579221) (lf 31339638579221)) (node (lf 16644776150) (lf 972885280778911752) (lf 16644776150) (lf 16644776150)) (node (lf 2056415) (lf 7305793459875714990136) (lf 2056415) (lf 2056415))) (node (node (lf 99516339626131) (lf 109955995140120) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279119897) (lf 1135039055815114836) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852564549) (lf 882782497342455820) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 9003074068540780544074) (lf 3359031) (lf 3359031))) (node (node (lf 1564823) (lf 85768349941788) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 108864469516324) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 8707773011286746021908) (lf 16175194343) (lf 16175194343)) (lf 3424633))) (node (node (node (lf 10000343173) (lf 119857706909780) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 95663149285422) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13893181585) (lf 972858892499451912) (lf 13893181585) (lf 13893181585)) (node (lf 141303956283609) (lf 8707691956389057855526) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9731956875) (lf 783712100156669976) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299797) (lf 1135009369000935482) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389402715) (lf 118756383457288) (lf 8389402715) (lf 8389402715)) (node (lf 8657969217) (lf 1098997068683182136) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 131948912214040) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 891817738707189768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108016365720617126) (lf 8707773006888699510796) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227973)) (node (node (lf 319523) (lf 8855419025868775440412) (lf 319523) (lf 319523)) (node (lf 98531217821735768226848834) (lf 1062954526560845862) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175194349) (lf 118758396182564) (lf 16175194349) (lf 16175194349)) (lf 89619862126608))) (node (node (node (lf 13355901063) (lf 702640708586242064) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 9297996781644673400884) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970954113218) (lf 6789149491433807593480) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980598971) (lf 8707691958588081111082) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187983) (lf 94562295316504) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407757334) (lf 136347495596096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389304349) (lf 801717702841630732) (lf 8389304349) (lf 8389304349)) (node (lf 3490065) (lf 134154915053628) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 774704903452196892) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 860288693293219852) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943819) (lf 945837291111481364) (lf 16040943819) (lf 16040943819)) (lf 3277139)) (node (node (lf 1035923583015338118) (lf 8043591158634331406380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 945860937456959544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577880243) (lf 97863514603556) (lf 16577880243) (lf 16577880243)) (lf 837759151358033948))) (node (node (node (lf 2885787659) (lf 774698305040252944) (lf 2885787659) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 1135006070466052148) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 9002812823478508863496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975724) (lf 118759201669170) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161191059) (lf 900818886352863256) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1080973869248675912) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 6789167508031340363788) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 1098997069488488516) (lf 3309861) (lf 3309861))) (node (node (lf 86321998758028) (lf 9297969746852769595420) (lf 86321998758028) (lf 86321998758028)) (node (lf 95509714830349899516968988) (lf 1098983321835044876) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139104127639725) (lf 9002839851673342902292) (lf 139104127639725) (lf 139104127639725)) (lf 3342691)) (node (node (lf 1333122668064702472) (lf 9297996777246626889772) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 14564270217) (lf 111063493050442) (lf 14564270217) (lf 14564270217)) (node (lf 139104933028021) (lf 134148203708452) (lf 139104933028021) (lf 139104933028021)) (lf 963864889196724268))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 95668451049518) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 981879282807078956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 14497079400) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135043461982863540) (lf 107759119400996) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10403029131) (lf 7379508356586416799760) (lf 10403029131) (lf 10403029131)) (node (lf 102816485367955) (lf 837769590544482358) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415303) (lf 828737105206640648) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056887) (lf 9002902918560800620594) (lf 1056887) (lf 1056887))) (node (node (lf 14161436819) (lf 837769590141796376) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 1117005965339295822) (lf 4362543159) (lf 4362543159)) (node (lf 1990891) (lf 972870987395973132) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 118760544206918) (lf 3309867) (lf 3309867))) (node (node (lf 188431) (lf 7379535384781250838556) (lf 188431) (lf 188431)) (node (lf 516143) (lf 860285395295158292) (lf 516143) (lf 516143)) (node (lf 1135039063399416036) (lf 7305793440084505690132) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375473))) (node (node (node (lf 872488965) (lf 117658683621440) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 981879283209945132) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 8707493781512778776584) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 129756868476964) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293082253) (lf 9298059812248247402512) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140480991253) (lf 927843783054721082) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586635) (lf 891787499989942280) (lf 6107586635) (lf 6107586635)) (node (lf 1958079) (lf 8707746009480191049784) (lf 1958079) (lf 1958079))) (node (node (lf 98966046916740) (lf 136347495432216) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614297269) (lf 1135039055815114848) (lf 136901614297269) (lf 136901614297269)) (node (lf 16443547845) (lf 1098955282677465100) (lf 16443547845) (lf 16443547845)) (node (lf 3244349) (lf 1098993765584797778) (lf 3244349) (lf 3244349))) (node (node (lf 4362346525) (lf 900805693018800156) (lf 4362346525) (lf 4362346525)) (node (lf 1728707) (lf 129755190755364) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 118757188763668) (lf 16040911055) (lf 16040911055)) (lf 3391869))) (node (node (node (lf 882786900221427845) (lf 138551552344148) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15906218125) (lf 95663954755630) (lf 15906218125) (lf 15906218125)) (node (lf 131955221397648) (lf 765686706262540296) (lf 131955221397648) (lf 131955221397648)) (node (lf 1153058410315284664) (lf 972888581327110182) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892706443) (lf 900805692213133336) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 109957605818432) (lf 134702322573461) (lf 134702322573461)) (node (lf 1024091) (lf 9003074032256896827400) (lf 1024091) (lf 1024091)) (node (lf 141304157634800) (lf 909834881834975292) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 10330428896601853558792) (lf 131948912312344) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855786745484361882) (lf 1098983321566609416) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7584161865) (lf 1062968268711362572) (lf 7584161865) (lf 7584161865)) (lf 3211591)) (node (node (lf 1466531) (lf 9298239962830412316700) (lf 1466531) (lf 1466531)) (node (lf 127007486189767) (lf 105014769811498) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990771) (lf 93462515236900) (lf 1990771) (lf 1990771)) (lf 100066497314840))) (node (node (node (lf 1677860873) (lf 79171279847440) (lf 1677860873) (lf 1677860873)) (node (lf 16174669969) (lf 1080962874132135988) (lf 16174669969) (lf 16174669969)) (node (lf 5704933445) (lf 747672311913824264) (lf 5704933445) (lf 5704933445)) (node (lf 16846119099) (lf 882798992432857130) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187981) (lf 981879282806915096) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 1080983764853276736) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 909804095509135372) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 8707755023276515573828) (lf 3375385) (lf 3375385))) (node (node (lf 33537319477269) (lf 6641611578635998052380) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221977629) (lf 1004410478438940684) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224444023324234301610) (lf 972868788909555732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163)) (node (node (lf 7046750245) (lf 7379517379178834346028) (lf 7046750245) (lf 7046750245)) (node (lf 57729259986953) (lf 14497079356) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007157) (lf 891813885987192868) (lf 2007157) (lf 2007157)) (lf 89620667432988)))) (node (node (node (node (lf 1335429) (lf 837769597188259894) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 1135001672419377196) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053955576127045770) (lf 5460866824533992112136) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023543) (lf 108858631045156) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 9297969740255699828752) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 9297996782744185028662) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571270) (lf 909801896486076424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138689183988937637950) (lf 1098997068280528946) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46731190542357) (lf 1116992771199516696) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639543) (lf 117654187327572) (lf 8120639543) (lf 8120639543)) (node (lf 1876069) (lf 828739301277106188) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 1098987168515031110) (lf 3457327) (lf 3457327))) (node (node (lf 1319055) (lf 8855274910680699322396) (lf 1319055) (lf 1319055)) (node (lf 11806208975238779568160) (lf 1062954525352886292) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1135037413930598572) (lf 882786897804951572) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539313))) (node (node (node (lf 1409392645) (lf 136350381572160) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723179) (lf 9298276000423524368428) (lf 59927477723179) (lf 59927477723179)) (node (lf 16040714443) (lf 6272559592575707807752) (lf 16040714443) (lf 16040714443)) (node (lf 13872528070710259515448) (lf 1099008059235991588) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 774698310208405636) (lf 1134986279256752144) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538930286613) (lf 1080966172667019322) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407790235) (lf 972888579313844232) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067569) (lf 8707755016679445807160) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691192343) (lf 1080973869248479256) (lf 3691192343) (lf 3691192343)) (node (lf 16644513974) (lf 105012487553032) (lf 16644513974) (lf 16644513974)) (node (lf 7047274535) (lf 882782499758440460) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 1099008059235991656) (lf 3408193) (lf 3408193))) (node (node (lf 6509830169) (lf 981870486714220572) (lf 6509830169) (lf 6509830169)) (node (lf 125907571875973) (lf 860288695038050342) (lf 125907571875973) (lf 125907571875973)) (node (lf 1974385) (lf 1098959680724336660) (lf 1974385) (lf 1974385)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 119859854442586) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 819754092523339828) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 882780298319003656) (lf 1728595) (lf 1728595)) (node (lf 1153058410180837560) (lf 118758396723238) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7600842263877932630150) (lf 1080949679992307736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134152566751380) (lf 113255335444544) (lf 134152566751380) (lf 134152566751380)) (node (lf 8389402709) (lf 7231790286609372577804) (lf 8389402709) (lf 8389402709)) (node (lf 3285391) (lf 1062957271447273532) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 1135039055815114776) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 122604942032908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742795) (lf 747678904554389524) (lf 7315742795) (lf 7315742795)) (lf 3424585)) (node (node (lf 30239724199943) (lf 7379481350381815316524) (lf 30239724199943) (lf 30239724199943)) (node (lf 127007083520135) (lf 909832140035276850) (lf 127007083520135) (lf 127007083520135)) (node (lf 8255332403) (lf 93465468026916) (lf 8255332403) (lf 8255332403)) (lf 10939531288))) (node (node (node (lf 110510650499207) (lf 702640711002193936) (lf 110510650499207) (lf 110510650499207)) (node (lf 131953073684624) (lf 900818887963639860) (lf 131953073684624) (lf 131953073684624)) (node (lf 46734814781461) (lf 7231889363602151653384) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366077) (lf 8707773023381373927466) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 1135001672419213336) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 1117024657037197376) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 1062926485121433612) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3522841) (lf 8707773037675025088580) (lf 3522841) (lf 3522841))) (node (node (lf 4093878285) (lf 6862999529118679597084) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311901) (lf 1004418175020449804) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389533805) (lf 972875385979420692) (lf 8389533805) (lf 8389533805)) (lf 3490145)) (node (node (lf 3825508361) (lf 7379535393577343860780) (lf 3825508361) (lf 3825508361)) (node (lf 119310502125765) (lf 107764958167108) (lf 119310502125765) (lf 119310502125765)) (node (lf 112434676557187077582389332) (lf 1062950674377408548) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1135014318951071772)))) (node (node (node (node (lf 1335431) (lf 102265520652346) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 8855337969871575646252) (lf 129205167055019) (lf 129205167055019)) (node (lf 5033730061) (lf 6789032397843495747592) (lf 5033730061) (lf 5033730061)) (node (lf 7986667575) (lf 118760812396580) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 900799095143661584) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1116992771199598646) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1098953083654209544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105535) (lf 101162049568824) (lf 2105535) (lf 2105535))) (node (node (lf 83418980840614172431630340) (lf 102260219002904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 131948912312404) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852630117) (lf 828739304229896204) (lf 7852630117) (lf 7852630117)) (node (lf 3309875) (lf 1062968272872112202) (lf 3309875) (lf 3309875))) (node (node (lf 1564827) (lf 927827290380304412) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705568800) (lf 105015708942372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584210991) (lf 9002902902068126203924) (lf 7584210991) (lf 7584210991)) (lf 3309941))) (node (node (node (lf 4630683653) (lf 1080973874818842696) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 810743596881182766) (lf 59926403915789) (lf 59926403915789)) (node (lf 113813078204559) (lf 7231790284410349322248) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775554777) (lf 7231952430489609371686) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3154255887) (lf 1116971880478933008) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864341) (lf 7896107285733515526202) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126021967331803290) (lf 945830695518486536) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658034785) (lf 945857083797553208) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642899) (lf 1117005965339246616) (lf 14429642899) (lf 14429642899)) (node (lf 67624059232299) (lf 860288693024784392) (lf 67624059232299) (lf 67624059232299)) (node (lf 16577781959) (lf 8707754992490189996044) (lf 16577781959) (lf 16577781959)) (lf 3522881)) (node (node (lf 10805813393) (lf 1134992876326518812) (lf 10805813393) (lf 10805813393)) (node (lf 1026930679425286276) (lf 945860936248999974) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657395039200723048) (lf 91263491948580) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 837759150552727568))) (node (node (node (lf 11208351879) (lf 131952334995552) (lf 11208351879) (lf 11208351879)) (node (lf 16040452267) (lf 837768492375031860) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020455122562727954) (lf 74773770305544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599027) (lf 1098969576328986662) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784712) (lf 810742494416699416) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 30239992635415) (lf 119852807913536) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402653) (lf 9002677717688710758412) (lf 8389402653) (lf 8389402653)) (node (lf 3375377) (lf 115455700910140) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 774704902110019612) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 1004396184787566604) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846266603) (lf 882786895388770324) (lf 16846266603) (lf 16846266603)) (lf 3490127)) (node (node (lf 127005875298439) (lf 810742495222071340) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023044231) (lf 1098983324385181746) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443662547) (lf 891810587452260388) (lf 16443662547) (lf 16443662547)) (lf 774708756574732316))) (node (node (node (lf 109960357789828) (lf 9150287701274697891856) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466419) (lf 98962489638964) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 8707628889501600137224) (lf 7852433429) (lf 7852433429)) (node (lf 139105067245805) (lf 972878686527619122) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10134659219) (lf 1116988373152940056) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 981894675970031688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 972868788372684812) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 9002956971651933814852) (lf 3195173) (lf 3195173))) (node (node (lf 720662262378037388) (lf 8043591149838238384156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570745373) (lf 122604942589964) (lf 68723570745373) (lf 68723570745373)) (node (lf 110016824881924623630630956) (lf 7231952420594004721684) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3195235)) (node (node (lf 1333096278577676296) (lf 837764095133827116) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 14564270277) (lf 108864469794886) (lf 14564270277) (lf 14564270277)) (node (lf 136905641320629) (lf 14496006180) (lf 136905641320629) (lf 136905641320629)) (lf 837764093187670060)))) (node (node (node (node (lf 1597579) (lf 102265520914490) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 94564443127852) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 892997) (lf 7453115184498247565320) (lf 892997) (lf 892997)) (node (lf 16712130743) (lf 118761349333028) (lf 16712130743) (lf 16712130743))) (node (node (lf 3020136461) (lf 1116971880478670864) (lf 3020136461) (lf 3020136461)) (node (lf 64325255864371) (lf 1135007169977679926) (lf 64325255864371) (lf 64325255864371)) (node (lf 136354006221000) (lf 882780300735184904) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056383) (lf 7453367412465659838520) (lf 2056383) (lf 2056383))) (node (node (lf 99516339626117) (lf 113254932676632) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543129) (lf 1080983764853325914) (lf 4362543129) (lf 4362543129)) (node (lf 7852564517) (lf 909804095509331980) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 118761349513298) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627507527822) (lf 1080949679992602652) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 111063492804644) (lf 680003) (lf 680003)) (node (lf 16175194319) (lf 9002920916466635718676) (lf 16175194319) (lf 16175194319)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 119859854393428) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856010252) (lf 1116988373153087534) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16174932113) (lf 666607518621007880) (lf 16174932113) (lf 16174932113)) (node (lf 141303956283577) (lf 118758396362790) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956871) (lf 810733698323546136) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 1135009369001033786) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510305309) (lf 1062968268442927112) (lf 6510305309) (lf 6510305309)) (node (lf 8657838145) (lf 1062950674377801784) (lf 8657838145) (lf 8657838145))) (node (node (lf 963870385950048390) (lf 136347495596056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 909832137216704520) (lf 102816351084699) (lf 102816351084699)) (node (lf 7584161895) (lf 9002920912068589207564) (lf 7584161895) (lf 7584161895)) (lf 3260741)) (node (node (lf 352291) (lf 9298140883638609985564) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 1098983323579875366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974511) (lf 91266444738596) (lf 1974511) (lf 1974511)) (lf 1134996725959720976))) (node (node (node (lf 13356032135) (lf 774698303697911824) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 900818886352961588) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 747672308961034248) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315739) (lf 118758664798250) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731940489) (lf 900814488306286616) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730988573316399126) (lf 138546787287104) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1024029) (lf 828739301008506892) (lf 1024029) (lf 1024029)) (node (lf 3522833) (lf 129749620686908) (lf 3522833) (lf 3522833))) (node (node (lf 14698111115) (lf 774704904257503260) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 1004403881369075724) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040943787) (lf 118757188206612) (lf 16040943787) (lf 16040943787)) (lf 3293523)) (node (node (lf 1035927981061849222) (lf 810742497369554988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489704943750) (lf 118760075100216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846315731) (lf 1062947375842476068) (lf 16846315731) (lf 16846315731)) (lf 89620667170844))) (node (node (node (lf 5033271307) (lf 7379472327789397770256) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 981883681256456244) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 828737102253850632) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754468946164) (lf 97863514685490) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12013723795) (lf 98961684070424) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 1117002666804510792) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876131) (lf 765688906493804556) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 1062957271447568452) (lf 3326245) (lf 3326245))) (node (node (lf 87971467526284) (lf 819740898383806492) (lf 87971467526284) (lf 87971467526284)) (node (lf 1564735) (lf 1099000914021089292) (lf 1564735) (lf 1564735)) (node (lf 139104396091621) (lf 118757188403220) (lf 139104396091621) (lf 139104396091621)) (lf 3211625)) (node (node (lf 1400875) (lf 900814488306450476) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 1062960575552520266) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905641205941) (lf 891820483057057828) (lf 136905641205941) (lf 136905641205941)) (lf 981879287706239020))))))
set_option maxRecDepth 524288 in
private def p28502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30d40b58c189a7f014c01e8070952f10542118d3e88c3178c23049fb952e3fc24b1c9fb134226441a989629feb054c05181749fbf1b0c2c1867c88c3041c23049c389b613344e1483187fe10b41ef47d390620c7c3e949fb9fbe28341aa89fa9fe7252403388b686970e241a547098e561c2254bc31f061a2a5a7f8c90f060e249a7f7c0fd08c53fb601e81231fd700540384fe989d612727f3c15d06993f9602981de9fc714e429a86a884fb070413e4fe188de32727efc35f06d62ac27eec3a701fa11827edc65d06953f6623a84671ab939de3618e769faf0e9c230490b92160c1c48e4787807a01da386c7870e193f5605b8252869b0e241a64fd3871219741a64fd182aa05ea7e7c565012a0882783c5a90b4a143269ec3ff08660f7a698cd311df20f9c7724d3187d20f947834d2b9a5634f42098d309f9b0fa428983ac9a7b1064695cd3d083e34aa7e5c6990d2219327e4c1bf010608223a0c7670e811b8e3b386e29f8f1d0c372c72b0dc93f1620f8421184d3f0e28085030cd13f0627c84fb0cd1183629d860c9f7f1a7c34d869903a60bec0cd82609f7b1a7c34d81d504c13eee2cb8387016e0942342c6b30725081e05380a30d0a015c011407d8a3615440df807d1d56081c38186f49f7302d436086a89f6f098404780cd081d3ed604182068e271e943894fb38ae615bc5164fb18a1a17d42c34465820e119216dc38505b53de61c08f789f5f0e8c02c80cd07bd3eb6170860c9f57022c2064fa982ae054c2064fa789d616440118151033d3e963968fa38f5e1c327d0c7870ea102d632c86570a1902c6058800b016907760e181dc9f3f022c207460d838618327cec561081e102c00e865f0a193e6e32d86809f17165c2db4f85811610427c0c7350edf1dc43b74f7d870a0c1c7bcc1b5072d3ad632a814f06753a561c486651cef166c3544e5b89d20e2433386a8876b01141da4e398bc6041c148417f8ba6143430d860882fb05f40c5817e97c30aac23c80f1023103a60748eb88da70aec11a81c8876737ac7be8ebc81d303a41d98c848d9f3a5468a464f8cba1aa2325c64f0d26192a365c7830df10ece0f98dea81d30ecc75d85251d4603a43658d150116104c75846cb87663aec29284211d450ece2b480e91f0a14a41fc83b281d33e1475e8f8b09fe13f46f586d30d963a8c01f802317c203a46bc80350a4a3aec0dd850f1ef2396c11581c90df61b3c7c04be18b92172c75a81071ced2f7e33684770be503a66f58f8b09fe13dc5ef8be103ce38e40ee825901d13aae0dd8031046e0722369c4ff09fa0afc1548d791cee00f407d80228d971b2c01d84211a291b2e7cd86fd0da61d046f5803907323e2c7c28ebd0a1e13fc27e84f700461b2c6bc8479075a0f841f18eab00e60f6c070842d1f2f345420b8eb08d9703bc37e86d30e821bd4365875907323e1475e850f01f603f473b8eb50b9611b422a83ad08f63e5a7cdcdeb007206ec7c5850f03923de41128e5b045234547c7c03b1f1d3e660dd82bb044e07227cbc4fd09ee0f841f183dd1d553e5607580709f2703840384f8d9f1a38e27c8c0ab02e205cc0cf4f8b9f1637aa74ac2391d293e3e07080ae8e7b1cf43c1c79b0f053e360f38dea9f17014c0f38e389f130aec7c3c66f0be53e162918f851d7503a627f84fd007a008c7ae80e900e13de627f84f703ce3de27c2c527083e3a8a7c1c03b1ee93e0623b87951eff19b42f94f7d85763a527bdc629027a0bda7bcce3904aa07721d9c01f00160eca7bbc01300163dd607080729ee7178433382929ee311c407981189edf147c15f81c89edb18a409e84928dc31e143704f6b80860ed27b4c1310c260524319812b8dda1dc43d041258cb612d203dc12b001a049203cc07b001201e27b3c3a50aca02542074f6587420fdc1da4f638cca0d227b0c50d0b5a17543544f5f8112095410f4f5d81f203dc0cf4f3989da16ac21c468582e205cc051819f01ee3ce2341c6830d221a1279cc1c3015a008c0b881731e713d1e0e382c71e8d1d2e3b3874a9eb30e847ac47878f5e1e1a3a2c6cb0e893d6e07d81268e071e9438143b98a4a0ee27acc3f707651d76367875c8eff14b41df46cd8d9a1dfa7abc0fd02453d5600d81228e8f1b343a34f5387420eca7a8c3a1076d3d3e1d083b88e2b0e8429383b8825303ec09447058e2a1e6c3824f4d8eda1b6e3c586da8b2304dc09d80228b1b164427c858c9e9704e409a80229e93196c0ab84b4955702dc06b460d80be077a1cac3810729181e30684fb0c0d0c165558f49063a0c144844f4995562a5c181892695570c5c17f8315121d27d6555836506a227d44fb84b913e52aae7a48aab06b2281c25c8a0895572ab425c8aaa9e93280c1ac8aa89e8f03ec2ec82909e8b06340c9817a9e87106c2108e9e9e83054c0ab84109e7f3cfc75984231d3d3cfe20e84171d4d3cee2118ec69cf7063c0ca817a9a4f107c2108d24994b0f8c1f48ca4853f39ec14f8f3a9a17342c67082a91a4d0a7e14f8dfd05363a0279ec6970d2208441a64e7b9cf60ac414c82ad1bc10a7e14f82b51ba93cee79d8e7b9cf60a9415d8dd29cf737c41508e7a9e77378c73a82a91d353ce602d819e9e6f010c1dc4f35808204a2799cf331e6a009c0158cc89e6b3ccc6158031181d3cce014802f006a3042798c1b50725) (ReplayFast.packedGroup 6 0x62213cc2791d69429e13c833aa14b03ec14650a3827a1252522c0b9016e2912850c3a7074a12ca84fc61705b51b463688706a13b1a7c340509ba08a0e5a84cc043077141ae1c4906a9f1300f47c48022a12f00f484acf8900e1424e01f8f52a1231ba43988396a11f13e42838608a10f0844843508d8356019c06b508b81720352826d04d075942263b1876909dd421e1448022a10b05440a98022a10704bc0a450818bae3f7283fc19f05da098236ac6db0da941f62a3806b1ef941ee0aa8fd2a03b13bc80e814a9507149c3044a7b94f62a0a83cc6930d321a0283bc6590446092283ac65d0d0140ee3598357207541ce07e8126a0e31884354506f880641b62cc8428a0d719841a590698bba1aa2128c59904a1419e2b18222a0cb19941a65063816e0352830c1d105f2417e3508260a0bb156c10e505b8efa1cba82cc1b1013a40ea82bc06901ad41567db85b4a0a706cc034905189de40740a4504f80863d4a826c6ff0e85412e03480d920933d342775047841e159a822cfb50291410e7a582f8a08302ec215503f816e40ea81ec041015940ee1ca902501a940e67e685b4a06f341c11b8e70a06b014c0ee50338a4a0ec2818c157096d40be2ca8428a05b14ec1ee502b8172165406b81f30b6d16e60b08667096d16ce2dc86890b6540a60d390278d7a0e52812c6dd0e6929ee2668a7aa04706d435f839520331cd43b784eea0071afc1ca4fff8db6035a7eac7850b6d3f3639b878e847f027c2b9823e9f6f1e342774fb58dda1cd27d8cf8900e93e762ca85b68f1b1dbc3c64f9981d601e27c8c59904a53df606b8f7d0b6d1c2638486f29f13013c028819e8d1f06243474f7d8dbe1e3a7b7c01300e13d7e28e90149e630f1424a4e778172035a5f0c1070bc60a4a103c041040d2f7e0208f9090630e944184aab8a463ec24fdc3a51f6d1f4e28b8bde8f9b147c7c447b1871240623d7c4e920051eb61c68ffe8f5300b47e647a78cb239da3d2c7cd0fa51e7e1c38fd4861f0c3c4fd468587021a1203ec23700f91e6e2a98fb48eff0e6c3bf4795806a3dba3c5c51f1f311e2635f8f7c8ee30e947ce4767806e2f823abc1c51ebd09ee0e0827a872f0e041cb4251870e0942102c1bf040908260df8208878306c455543bd87360ef21c2c39b07810b761c282dc84a70e1c12942df870a0b7a16cc38505b1080e0df8202839306ec0e4427f838209fa39cc3811e610e4e1c0839287230e041c8438f87020e3a22ac39f08a90efe1cd83be87870e6c1e14451873e1142229c39f08a510a627384288e6f1ce439b46ef8e721bba36fc7390dbd06263b881888e571dc43ab46dd8ee21b72376c7710dd9001e39580068dff1cac37f47198e561c62368c7670da11d7e3b3875e8f0b1e2c3c447558f161d52387c78b0e1d1c6e3cf871a8ecb1e7c3b2474f8f3e1d3a3bec7a90f4d1c8e3d487228e171ea438547798f5e1de23b1c7af0ec51d463d787508e431ebc390471d8f5e1c723bdc7850f291ca63c287288e4f1e6c39347758f4a1dd2364c7a50d911d663d287588d1f1ec434747798f5a1a3a27ac77909e91dde3bb84f48eeb1dd427a46f38efa13d2378c77b09e9062637981888dab1bc40c440078daa001a368c6d1000d1b2636480068da706ec28b86d2a04301147a7433b87060cea19ec383067911f6272847c88ff139423f442b89ce10aa22bc39f08ad0ee61d083b8824b13a40925001871240021dbc3a1076d3f960e18fe49e6f0e8479b4fdb87123f6a7f7c3a71fdd3eb629d8fac9ef31afc7bc4fc98aa63f227dec0c91f793ea61d28fa89f570e947d544658bc611927c2c3a51f093aae28d8eaa9ee7071c7b94eb587063ad27cfc3a51f3d0ed61d083b49ed70e847b54f6580863d927b1c3891ec53d660228f5884c30e34130443989da10e210dc1c50435087e0e2821e843b071410e44b189d212c21d8c3a1076110361d2840c88170e9420542f587160bd217cc38b05f10bee1c582fa88bb0e9c22e434f87120d3a1a4c38906910d1e1c4834683bf070c0ef41db8386076a0f0c1c303c108860e28220851b071c1464291838e0a4222fc3a708bd07660e181d887bb0e8c1ee449789d6125a24ac4eb0929124e275849285e70e2c17942f787160bda14ac1c705290a3e0e3828e8527071c1494223838a088a1efc3a307bd0f6e1d183da87b30e8c1ec440f874a103a208c3a50821118e1d38462891f13ac247449189d6124225ac4e9096912ce27484b2896f13a425b4f41874a3d02806c3a320193f3e0e28fce9edb13ac7b64e39838e38e27bdc38b1ef5407e0228714a03b1dac374c79f0dd1406e30683fe8e031e7c380471f8f3e1c7a80cc20b068d405e0aa8174a02b17c41d687410f2d404e29c8646a02315e42bf850c824b057c092500f80a6017c1ff500d80be14ec1ef500b838e197432b8294a01303240628022875b0e641d640198a0a00640ee4f3d82ba3cf2548ca9108e211b46c64a919b4211e4779490b95220c7c48550078cb619fa548c91d061a2a42230c3a708c1401623c84711de9400e0af80bd033d400632e83489fff085c1a44fd99fb2380c2358d5689df138427743b7807e0eda7fecef908ea369a7fdc59d0b3614327fcc76b0f3b1e7c3ce430f864a0c3c19089088f9b0c9419087cc9fef029c0be4ff19fe205b40b78c0e9fe3)) (q (ReplayFast.packedGroup 6 0x14042c3474d83e207cc87e8b36809304545da804921fa07cc5a386411681012687e874d00720e640dd838907160e340f981d903b643f489891290026140459a82230b962ccc59c86f50e8a1dd42a9804896730e241c6822316661e2c59c510185a22edc1664bf9822a2ed41c2838b03e207cc87e832f166d2f1629186030a0e161a5dbc38907162d1607d82948f5300f41fe8072870b2e6c1c2873b87160c3c1978b96870b2ecc5ce8ba507160e345a290fd165e07640ed9131002600542808503172a0e241c682231726070402583e30a5a0e643d4873b0e8a0efc1c2842708f6103c7eb8b9f1742154c5db47a987321ea42398ba90c822e8a5a2d0fd174a2e5c0fa8b2e8c0b141c302429b852e44dc14d8b95167a2e5c59d829b052e44dc5ca8b3d172e2cfe8888ba2967b0a645cc429b852e2cf459f82a105362f145a24be7801200540934bc597b244445f34b4596762f9259fd13717a607cc87e8b34967b0a5c89b85e705520ad45e48b3b871644023a5c74b17de2e6c87e874d83e62cea3a5d121176644e42e5874d0e962e740f98bb317f2105459e8b3f0aa243fc5e2474b8e9a1d2c5d381f316891d2e3a683e30a5a172c0e0839907120e2c1c6913b21fa2cbc02581d903b6004c28082231726154420a86f1173e1d2c895840ea277172c1c4838b071a07cc0ec81db21fa2cf400985010aa2088c5995139a27244c45e95139a27244c61c4838b071a44f40ec512187120e2c1c69121226244e489d913d802a0a5428181daa2770e2c1c681d8a2730e2c1c68b9503b2014c0f98b34a26f0e241c5838d226b0a3c1468503002a0782899c38907162fd488a8bcaa2630e241c58bef174a30346058bd30072447c2ec828f052a0b1c6018297058a0034077801b171a2f8c5f4846f046a072437e86e30232045c211816502822dd4056912f81c22d0a890d12117de1d365d28c0b21fa2d0c3a6842316e91d363a6841517f944b604482228e9b2ecc5fb83e5009600e487f8bc704562ecc5fb838b071a076c896874d0dfe07241508be8a25b14042958f9f2257109c1df5121a24244ac87e8b3aa257107c5a2d0fd16892cfe87e8b3e967b10541cc912903821ddc3a3804997660e2c1c681d903b643f402480130a022cf459f840f07c6109c3bf512997660e2c1c6852b0a5a07840298b3ca24307cc5cd841f174d44260738272a1ff0e241c68bbf8aca02541114bb5822a0e2c1c68bb509ee076a5dec6e302312eee280840e976b2ed408a4bb98eba1d225dbc5d10ee92ed61c5838d1e9e00240ec4bb387160e3429d805f03c12e0e280801303c12d462ac8f84822b04545c18b5117663d645dc4baf802602b25d6c22504d52d4620f8421177a2d445d5c38d0b86091c0738270966317f42514115a24204545df847908e22ee45d98bb717561bd43a28bbb175a13ec1fb8f53218e00345988bb51fad2eb68908115177e11e45d98bb917230fdc1d84115a2422eb45c8803521fe0a5c5d7847517662ee42938bab0dfa1b8c08a816b1eca2d425d7cbb9175e0e2c320832e975f448408590ff175e05045988bb922122ecc2378bb7223e0b2a893c35506de2af2890cbad172200d487f82971756448437e4bab972200d45d5851517752eae5c890ff052e2eac0e451218dc6448408c51258a4e0ede1fc83b69eeb01547ba51238016088a5d8c5271e6d2eae5d58bb0a24305b45d84bad81e603c45db8bad223f0e241c5911d820e178c14a511b8ab2161a88cc7830aed2eae5c88225046a089c5d5511781be09aa885c389071a442a4f5ca0d061227aa5d5cbbd175641761c4838d20b92a6654c830d125144562ec828ea2270d5452e51118716443e320832ca21b25c44b7835712f9442e044821a976b11ec2408bb507ce14b40258384a213149c1fd83b6a20f07242f8877b0df543fe5c8838b177607c487f5101a2020caa882c5d71fdd440e1c58328a2031a5c1c586a30652191a87fc329175d43f61c5838d21f7014c0ec50f98b2e16d2342c3690d0943de1c186530ef143d687a8a5f06ae295287ac35d06d22a9238ec71d0e5941a62f09068a1e7149c7b5506d817641b2878c4231b1943be0db817aa1db06bc875c1450dd21dac27750e982c2199c25a40bd817a02fc01150e7a04a0e5a872c6530675438e31382faa1171afc16e46178366422a16ec1b309dd04ce30b813305b911f6098861308f9438637f86f28b631dac3b6879d0f0a18cc34685b0a1bf3d2c011828305ed436e2ca85b49f67436c7d98a28a1bb132c2628b1aa1b73ecc2ba8b26a1b305b40b78cd09f3b15147ce50d7827a125a86ac4bd11a5434e309862e82030414080819ea1a33c5c6a384171df5433e26984d5097626fa03bc3f9007e01da866c8ef0ade23aa4a7c573129d432e26984d511a543260bd8fd102a60882863c3f92125431626984d5099a26da861c6b720a306bc8284393835a0da43598315072543061c48155033d42fe0aa834ca10701a4841509f8266427a801c6950cfd1c8e0228126867b06d410083530caa053c801833d0e461cba85ec1b5200542ee0aa8fdaa173082c1a646d58daa035285bc1b3216b412406b50b3807602aa855d0ab02b60a32858c5230c0942be0348148a15738e4855828ea15b1a6431186291fba12d2855c5e1096942a601e80728eab1d543b641898262) (ReplayFast.packedGroup 6 0x1601c8521052e1d3437a87130e0629340028225044e442c5c24005800a2fe45c24005866a1e64102820309e6001413f4799866a2eac5c785510f320824002827a94af091c29185590b1d293601c8521052e1d3437a87130e0601240788907044e0cd413d827f09e628c60e68204920f2fe402481e7178d1d36024838d0392079c1128bf504d5046e1c4874d02362e1c1508a57066a241a08dc52100720e2415c8a5714c60d4c1aa81c913b625d437e80a70dc61d044448a7702360eb40d886bf20951d361c5874d170e11e45eb8bd117b6443c5e4474d8e9a11d448349f386ae275a4e9c6410c0d241e5c290ff176a2e2c20a8b8e8e9b0a84024838907160e3434f473b8e6e1e8a34fc3351462073452642d580062e6c5a682d50d3e2e645cb8b950e760a9459f8ba88e770e245cc8003172a2e6c5a682d50d3e2fe45c9833507162934024838d039a28c234fcb950e9a2e0434f873b17251a7e5cb82c9175211cc5cc869f07121a5c19a86710cfe2af23a6cb950322065c085817908ea1d323ccc1cd00911e4e35c83968e9b2e641c4874d22162e4c19a879313160dac5544793871227ca3a6c41f0f251cee87f8bb5173e10545d342d5969a1cec3a68b9500920b541c4838b17322fe45c98335150e2a3c1b689e3048e19cc5d3474d8e9a2e5402482d505fa2e644838799153d241e14c804905aa0e241c58a4d149e0cd41a98b930482274a3cccb99172a0e241c582cb059a17f45468a8b066a2ed45c9474d972a2cf431587990e9a2e5402482d5120e2a2c54fc46717412a7627c85070c052a2e5d3869f0d2e065c07e85d708c612dc87f8b930d020e241c58b990ce60cd45474799972a012416a82fd07120e2c5c0846f08f22e845d485d717320b2c5268609066a13e48958b928e9b2e543a687991729241e2398ba88f33012416a8bb517260e241c58b99066a241a3a6cbb51726012416a838907160c8c543833517311cee5ca804905aa0e241c58b3d0e7629445498a8b06462a743a685fd17320d5c54f474d972a2cf41c5804905aa294417e82cc8e77012416a873a8e7f02dc0d8903a8e770e2c48646e187fa01e2001c3890716447c3cc8b3517362d345d08b8d052e000c5d482c70bb230145c082950e9a11bc006801b002a2eac5c08b97006e2e9c20a8b9f0e761b8439f83ad07c2039c5a88075165d2d461f083e5173a10b4222473b8232045c0b28141015a038459746f186c62aa2001c799223e2cd45a68b8d052e2e6c0018bb717020e241c58295001a03bc00d8015174211b42e486f10e7617c2378c03708da17241cc87910f2e1dec3ac86e30e82115408c83ad08f605941f080b30de22ef43c9c247174d1bc602481bd0a9a140427a83dd0a622e72001c003174e447c2838ba108da172414b83990de217cc33591288de31e448958b930d3e065c3788553173e12d45a846f1809206f45ee8774888f091c2c540038a0e44ac5c9911f174211b42e48297073201240de8551175a000c5cc866f045e17cc37887910f261d043ba8783075a14c42bb841507c22e742d78b9f01ce10b42234bad8a0e44ac5c98551223e2e8423685c9175a1bc25dec5c917792e3688f838907160a34852828f001a03bc00d85d917191bc61cc8049037a1bc45eec52f17492ef62378bad8ebe115c25284151f0a2e7a5c6cba917422e6c5c0846f006e171c5cc82bd175a2e348948ba6975b1a7c34b866b0cfa17cc123879701661b8c0b28f70971b11e401b8389057a19bc5ae8a5d14d21e5c1aa8bbc966b1e645cd851317491e6613b80490f32148428f8b348f332fbc3cc90fd1f0e00e488f8049037a0e345c68c03225a0afc5ee8baca25b01246068c0517c7078c5f14bad975a1e52890c013015d445e006801b01591d36077874c9f0f43f45fa8b74980b0e241c585d9058a0a3a5fac04903ca44ba5f7d0fd17dd2f762e4847101e61bd437e86fb0eb21b8c3bd84571ee2132c2f94bdb83c6012259ad13317ea0b1459a4b5d88e217247c34799a1fa01241c4838b214a0b0c3cc8b3583c62f6a3ccc38b07124294161829700920e3401c8b350f321bfc0e481e32242089488b8b5c966b0e2c1c490a50586012459a8bd983c62d7259ac38b071242941618bb71e8e447c13b8c0517ba2cd4315838b225a0c3c5ec512d8b8e0a5c2f9866b0f9a302c894c4fb0a0e44a259ac04903c62cd2895c389071a44b25eec04903c62f72602c473180944a6123858e980b119c6024bdd87160e2485282c3052e2edc2e38277166a2f742f851218092078c0f28b3697bb0e2c1c490a50586447c13b8b3508da2f7287ec1e700913dd601d8f7497fb01540394bf98482442a5fbc00d00362f9607380ac976b0e241c6855b22592ece2d780e717070e341394b478aa2153c5e390ff17f92d0e5aa90ff16d52d061c5832e8e7718ac39d4b398bae3f5a59ac38b17ca3d1c5e4474d81e60e241c5911f052a1764602474b86220c8c4f243858a02163a14dc21d1706086a08ac913060e241a024cbb50092045428a8513173504565f78521174901265da81150e960a6c1c2804921fa2ecc5fb8bef16860f94025803907160e340ec81db2262004c280852b17a61d342e1826c8e9b0e241c68223178e08940e48be90dea0cd438187451f920efc5fe8427081d012608a8bb5070a2fe4024874c9667))) (q (q (ReplayFast.packedGroup 6 0x17be029803d1f291726170832888cb2ddc2f7851309d613a43278b5f08ca0a5c5a7803903ce07cc5a98b2d00a617245a582c905862dfc5ad85cb0d9211b45b786d181fa117a364c4eb202a18ac24e45c996c62d3c01c85c9058a0b845bf81d908f209541d68b570e861bfc3c545c9821613ac1678641093911962328b2d03e62d3a232cb4f00722d3c3278b5f16c617bc28984eb09d21b245a582b91fd218ac3208b7f08f240542e485cb16de2d6c1d384648d93193c5af8b630bde144c275803d169e1274315864116fe049c15d80fd16de172423690148c9f07c45a745f389d213b42f8c559081517be27584ed07c20fa41f18b2d16d201541ec456d936e12f44d7456b8cce05841a6454186de0d8c489452d80be40b2287c8cb21aa233227ac6c50c99129e361864e88af08a463b445588aa0aa41558c2a88ab30c415f8c4888a31d7c38b43af8cb612c21cfc55b0b1507062e1858a822f156420740f387ee315203fc50103b901962b28410800f010c01f80450a4e14941d78007001211ac03284691b5d019627b8065188230ac6218c0f00fe079c61681dd0496095403e8c2e80cb07cc2348d64800f0094005800700ca03cc08b8cd51992335c2e481c10df61dec3e68ccc83831b4c6664117822e07cc6b1411789f2143c0f98d65022e35641bf841d1ab5045e2e4839f0a5a0f9c41a841d1ab6104420784a5084e1c4c3a487470ef61d743bb84510ad611ec2f786d11abd03ce6208c2b1886303c2e4807f1d561bec3bd87cd186901fe15d8c3480cb13e428780250016002408b81c100ca31646088169189901962e480f3073e0194613807f08ae129420884a7183d01fe15f81bb0ec21d743ac86ff0f221e542f985f10a8215b427a4065857e06ec03f80650b9203cc22b84a50822129c6594065857e17240328eaa8383143c27b81c10de607cc2e480f309f2143c22a86e505561b2437187068dcb13e4372875b0e8e10746ec840f085a109c6eb87138a5a0f9c02583be8dcb115c2528411083a3762364c7970b921f4c22ac5c91bbe0aac22a87970be218ac36487610dca1c1e0b58f7088ab1724079875f08aa1d3471346f389ee07cc0fa81ed0de637bc2028dc08de707b40fa85c901e613e428784f702d21c4c3798db705c207746f3824b04aa0f741bf8dc508f637a40df82310f3611543af87068e2713dc0ef8db682d30af45ae81690f2e1b8c7b846f387ce012c20e86f30822103c252842708ae2ee43bf46f39bd20b846dd46c98b9203cc22a845708f61294208849f1c4e1a7e20e8e1688a70f9c78441c1838207cc0fa81ed19be3364202c2e103bd07060e082ab057e33720e0c5c901e60e7c0f681f319b2337467781df03ba0704169825504fa336c38987190aa21e4437985410be1045e08b8cf103e630a208bc1171c5e07cc6634117804a045c62d840501e6316c75586fd0dc604640b48c96880b0ae464b4117822e07cc714411781e613e400581f3083a3874208840f06fe12942138e130a5a0f9c02583bf0e921d743a68452800f143c34f80071e5e38b46a5811705723b8208bc0f3004a3aac37e86e3023205a477040078b92001c7948e251a8a06ec11b82bf0f2a019637d877b0fa5001e27c850f09ee0094005800900ca38ac6618d4903760afc003807f8ec21b9437f8f71013e1e52003c5c901e60094005800908aa115c23d84a507ba10447868f19009601fc00340658b9203cc27c850f09ee1d046768c25057e0194003811708ae129420884051a75045e15f81bb0ec21d6437f87910f2a15d42f9406581e6012c69a83dd08f611543b086e500ca045a003c2bf03761724079839f0d92001c3c887610e4d1d063a08775057a37e23bac5c901e61d3422a87590f221f4a3a6c47b09351d062e480f3037608dc15f87950dea1bec3ac877b0e4f11542f8847b0da318ac24f469f9b5a36bc6b08cd30d3e0aec6c0469f8b923aac37d877b1efd1a3e300867c873318a486b437f89f213dc21683db0026103a1bcc03903910b5e0e4837b0e4e1be213fc0310056306a101c21102ba0d1a0e7c01b016506f60de8bd9009106f6164911116e1064600d80ae82cf10545bc411b81ce02c2041c0f50ba2115a002c2d5000a01240f38be88103148c305400585aa000c0028b6516b22d2401c8521054202040e486fd0dc603c40b68475023102061128227046a2d5482e8b78800b0b5400180050102000c5e582a100920e241c5838d17f21a7c5e14081971200d45e582a1059e02040418bf10a3608d43a686f50e061c4c08d80f100920cd42a88a3104f5020e0788035009206f41c4838b071a2ed45e18227066a091c52b87f713c6272c5f581cf01061b447e4408197120e240c881970cd602045f88bb5178605e4113833502da091c4aa4081806a0a84595851b046a1d3437a86fb0df21c0c38987290f06020408dcbf917850206078804906fe0cd42a88205041209fc1bc837b04f615dc127824d010217342e786bd02ce0b5c34740058072148408d829705960b3c3a686f50dfa1be43a08783000a2e1c101890708ea0eb41cc8bd5170e06440cb817902da091c4ae43998f320e642a88415179e022c3ba8a4d0c0619ac5d98576949b13e42078bd3085a0f8c5e64775809206f42e385070eea103c298842d17991e663208bd084070894113910b1781) (ReplayFast.packedGroup 6 0xd46c6505d933a2ab41b18aec85b304bc16c505186ae261a825c53307bd299e2ec829092f725ec5338aaf06b6267a81fc6b70d722ba205fc0bf00c126f626a84bb137940ee0da81a9035e2312816ced91d960fa464850298abe088a572cad9098a2b9280ec01b05252f565ea8a66a02b02fc09c806094b713dc52d49eb95e2267c1b18aae8d0f27ac343499386a20d9c1b489929dcf248c0d1899c9a7b34f429983fe94b713e42d64a3986ce0d444c8496792ce0dbc51c497b9dce25ec1aa8a5a9dcf0d9c1a8898e8a0b14147734ff98aba103a7f4c087010a067a7edc55f043d3f56048819e9f93233408989009f2b0a047ed819305ed3e4e2ae8f9e9f0f002400980b29eff01047aa80b29ee304bc5494981821a04444c04f6985fa0bd27a4c1c705f51d561dd84ef0eaa4102797c4590bc93c7628185070b59331e0978cc69e1b0c5453d495592aa254c1aa89d492ab0d9c1a889549e130bdc17a813903b93c0e1f884969dcf14242d64ee18aaa1622755c15505020d2a743c1c3038e0bd23bfc55f0efd386e2aa858a949b169c5264dff827a37fc1cc4b8d9daa2e347674e138022007c0594e0f86ea255a68acebb1d46108c68a4dff8bc60bea6f3c041024527ae1d383a3091d1d2e3a589ea9bbf0a1417b4cd18556376a483c131120e434c23890ea8bdb383c1f28e06829704442a286b50bda052a343c591092918d66d490f119a118c631a86870c6137660ab84629baf033c0cf4dad884a34b2698c4951a62123a6cbc111021e259a6b6cd6d06460c5c46b4d6d91ba0c744eb4bcf86de257a5dec6b709dd2cfe1408f7a967b04f417d4455967a2cfc1f3845494f329e45de897a94f304340878a78977b04444d94a5192da043c5284b3d967a2f3c6b68e2c88ab11545de4d6d85560afc6ee4d5985020b3a698c13708c505de00d815302ed34361408fda99af0a047ed8cd583260bea258c4b70962056c7eb4ccd86ca1ce2663cfb5157932ae35d84ee994b13045724bcf967a358259fcb3f179d1856698861498ef0fa41f38dfe98830cfc0cf4a2389a6288a617c6bf20a13016081819e98073cfc68c8d11082a344a5fcccc3196210746124bf582c20564231412b8d6e0524095862e97e304f417c4073802a01ca5f5ccc31dfe0f947864be3a2321be25eecf191a92105c77f4bdb9e5235142118ef897b30404231468f821a050a22ac45518860a9c63e41818d361a54347414b8c6a1e843768147829606040a34bd7855234325eac925063a2bba5e9c32512492f4602d81de979f384c6ac82ab1bad2f365f082fa9797382467784171c351d0635b8740979305841a74b95972a386c2098e08978f017c0ee4bc38c820cc25d5c05b17552f0620f8ce2977b115462d4bb995b61ce458b4615997a329464e42db995633141f18ca2828b06bc30a812f0d6e13bc3b586e90e3e1e7416d8145055618ba5dbc6410a512ed6029805105f52ece35b8bad835e13ba389c0090e252e866f28ba118952eae17381de975319b45114739836a1ce25d3c43300be0f6a5d0c3e51bcd2e7e18588d8805300a4627447f877611fa5cec0fb05212e661f383e91dcd1ce635f90190e711d063a084ee972b107c20c8e0084bf097c2d649fd972a0da41a889fc972b27b41ae8a0e9727347c20a8d1c971f2e3c700841d19c52e3e211841519cd2e3620b8d24971702240574b899e063c7420b8d4c970f06dc0ba4b8589f613dc1708405002a0a52103c1c3040d2e060d7901c96ff06ac82541698a2e05a25bbc1ab21052dc60d8903e93f70e344fd4b2f82062cba253c389094d2dbe164910296d312fc86e4b65817641ba5b1c1b120c52d7e1b5902884ff00e413f47ad8cca1eb23cdc1bf0f351e560dd87948eaf09043ab47398d7e1ce25aec4e91e912d6e5ad8b5d10460d543f64b5d86ae0dbc3ee4b5b902e20cc1b187de8f0f00f409343f580aa0fd43c34b578c52428a5aac5d9058a182216dc61505b52d4e105856a96a3055c25a4b4f8a660f6a02cc059033d2d2e5a58d6f0542357a5a5c2b90546376a0bbc12702ed2d2619381da967f2cfc15482a71b2d2cfe6b682bf1d0d2cf659e8e91057e35c259ec2a9054e36ba59ac04903ce2f8a597c199032e2cb68348292965713b4061819e957b06b40a24a9f83860e8c29d80b4951f069c0d881ad10b92a3620f84191d8d2a2e5458a8d14c604344904a8d8226043c47d4a8b918a25c4088899894af0d441aa8978949b168c2864a318ae21abc2da49e38172165421549cb811208824aec6950d3619ea4a2c6c10c89241e35b81af211211f2465c56d136120d602987f780763e4a3ccc2e105220054202479785863d6a3c8c2c30f1b03ec3c5c041024d1dfe044821e88cb1dd42328b668eef0b84147477589da170c3b0c0e708911d7e04c82488ebb00f47f581268eb7156c110475987fa3e623a6c0b9216d1d2607d82928e8f09540f043bf8bb203ec163829286f314841bc404d809a14c41df474389da0fdc07384448e833fe43194727864a3da21c2c4f707091c66292902081a3092c068826a8e2f17641494713802602aa383c4e909da1034205800b09f23d3a287c50f0e0e250c26b89448e0f12fc265894a8dff1764305425181760942364c6c9072d1bce3c685b68dcb1af41c846c99faa1cca327c00909ee3d42232c46516e5)) (q (ReplayFast.packedGroup 6 0xf145ab4dbf9db238fc0f38df69abb2b644cc84bf15ad0ee62a28b18807f00fc1dc4cc382922e9e7da838e95cb132426a8b129393024c2558162803303ac00c4839907245e24decf2708de36ba41cc2270466340241bc83722c6359241bc46d08f2357200cc5bf00311e9681b8cc28e130c844a44505a2d631a20c0c54520dd006670b80e70d361a542828709030219f42fe8b3100320ec46228535174e18544de87a5107220dc2a28eb8937b1a6c34a867d0bf2060413191672076016c7b040198a0a1a6c34a8e170e1219f42fe80e70d420cbc12481c50abe098c2219151003e006466b82228e13141470b8709088616ac4de8019188926f62c28c450b561a840e191672076293402d8dde8e131a84282870922b60cbc2b480e70d361a5489e844316ae10bc33f85f913791c2634d86950a0a2cc433f45059c2e1c240738505087a2b944e48263227127260c0869b0d2a19f41d185f90d423a1c4e48f610272459c6224ae59c2e060434d86950cfa17f407386a1065e09242af826304be36fc66b91231e9d141634d86951c2e1c2433e85fd093a06042fc80e704c6141457290eb227340ec62250eb827a3d8281dc53503b53d8635386a50d2a1a8474382f9149a14d47b0824895cb1a6c34a867d0bfa17e40c086a122ea09240e1855f149a097a3cdce3f192207946fb470995ca1a6c34a85fd0cfd0b660e682d88aa7154c384879a95cb385c131850515ca31140e1853521d6420c0ed4ae5887a385c2c280e70aaa098c8c28dbf1e9e002c19785691e3a16b408b853316ae26f617e869b0b2644e42588d25137a40ec8be8ae5133926f689f89bca30b385c2aa82630d4e1a6c35286950d4210f42d68fe322ea19fa8bed17d228d460e1409000a2eb0b141978b3d0939097e29a825ea2d745ac60a4e1784da16ac70b84429c6737bc68c82291cb9385e8c58e171c66319665e8c6503ce315270bd1752306462c21e80e7030238cc8c291891e9e10740058ff91c8e079470b518b87ee039c8c18e332312462c609842322d146268c481e503e639142118cf8a31b08c411c8dc6a31730442118c4ea31345b42118e0703da36e28b5cdb122d608c48b65183a2ea38cc6344c15a30630528c3c07d18e5461667b81e519d540de81b8dcd046233aa8c1c231046e311a661ce711a8e08a47134c6998d2395471581e5198531a68c18c5903ce31a28c1c1f3225144f62198442a2731a6c34a913ca26f44e489b51819c9e0794712517fa2fa409a60ecc1d07c63092787c3e907ca3c3a8becfcd228945ee4b08a0aa2f337241168ce2a2ef34846fb82291cbd04960928116997711cc2338cbaa2eb386c30091738d36400a8b8cced03ca33e28b7c5251c35304e60981e7184945b667681ed19b145ae6d881e503e608a467c504d86f2148401c904ca2cb07441974c4b98960cba6ddce1903da36ea894cdc103da38aa6dfc3ff087a44a26dac2d118970b841674c459b6a319c62b8c4503d6312a633cdbf03e2078c6334dbfa2ca321a6dacdb503ea07a40f78dbe9b6b38ec6da81ed1bd938ee0f981e51c7545a664f81e718c1144e28c85131c55145628a851b0a423bfa8b3c53503b945960f38c5c9877459461b8c3b08da310a8b2d16508f211bc65d5165994611c464d516388de388a8b0c4970939073e00681cea2bf381c6dc81ed189d317e8af8c93189a079c62f515fa2be37e40f68db6a2bf07940f98e40a2bb380c6ab84711c15456e2fe89449c67096c1364db19c6607b40f98db09c67373c0f28e32982b30541158c109ce708a47394457984e115c62c5037845640da8accd5f028237aa8abc2271db53d7e01b84791ebd435e2f190d6a2ab00d461b5137a26e2672899c6010a5127be4f7899513fe0d7c5524d25a26634928a8c69b0d2a19f40c091508e971d2c46e51538d361a5434051518bf22932282c43d0a091bce35d86f2a26f2ab41af8a0893df44dc1b5835513dd44de4ac8353130d2e7e3a58b9f11d940ee89b89c09dcf1aec8a84e638ae64512692d03b1dcd27e66928e63045237ea4b0c9f912c20d4c4c740b3801e007405951518ae641528a7ccab0a861bca8a6c5430b6d452e0da9149835a1f3a8a3c6bd072d451635e85b4a03340647bc514381f6048a8a0c3e51a6944fe35d9054a27b19fc164817ca27344e44c6835312bd44ee2fe864693f30dac1aa89f8a2730dac1aa89f6a26f136c58b43a387460e841ff5133a07606b40d388cca25f44bc1ab836f131944be55f8355138940a610590be95870a5416749c98d361a5433e81810bf23c1a4c8c9c906ae0dbc4c849c993920d5456148a191222282777c6a70d4a157c1119029011a067a695cd2b083610942108eeea25b22841ba8884a2572f841cc489190da21bc1b18890a25314cc2d6511f8bf20b3a88cc35b06ba268a356c6b90d59290e05c80b71485444601d80ac90db0d5c1b7886ca21f3c7452d8608834706b40d1886ea1ff15542c3499b897a266a73acd751cea0a9c6f150f1836a13ba875c55521bb161428650d7820e118a447c88f06d20dbc435488f90f20d9c4474f618abe3d8286ac3d300c12ebe007801d015929460048bae9303260452850d3823a05d2356c6ad15d9429620984211a75428e1ad8ab0a1130d6c55250838bf20a14166506f9d7e345c2118ea4a053024481450638072) (ReplayFast.packedGroup 6 0x12648dd4b8f971e2f2a889c36f20e1264e8388993222548b61928321125148ae291858a9dc7196c2314d839b0637ec15f8ee2a45348a415d8d72a45348a46b282a51aa148a615182bd1bc1489e35484a924113ade6bd8ea508de3ada912c4bb09aa13344d74bff8846105c5ff52238d82488624d864c8aab15542ab86a89baf3fa46eb4d6f9b56357c1548d6ea43f0ad41568edc98830bb462048cf94f2233c0898902963b26cc58b84d716392b06164833093d71b0432649c78bfe14a24c7c9eb138e263c1b78ac0938f0d544e3460589f2181290ece051c3e11bc6af521b826e124a90cc5d708c5145635086950c99144e28a85131c12144470352178bea17ec286521592520d744895213871a0314049819ea4230dd45594f2d9b5211e4796520f8a6e18741ef44938c3a124a906c0a31ea9001e7a98007076109162ad824513952ef60d98bbc90ff21fc035806d10bd21fe43f806711bd2cf63148b3c8ccb084c332834ea3cb4794806520b885a3992904c5db08c52eee1bf842d1ea200240058bbb07b53a06293860a9ad70aa415d82bf1ad535ce6b982a705723a026b9cd85054235ca812d02501a5481e184917ca25744ac7bd510d89f2141c3055071a21a264c88c898489d713ac8385205a0d20a52246c4fb0b0d060e12c81dc81b312341ef407f84aa01fc3ab40d381a6060c06c52038d6a1cc4399879d0f0a46968d28632a403188c17c82fb050a0cc28ffc3f1087107a60f481ed0c653e8627b85030c152d967d08b64a3fb01ac65e4bd9819a176c5ec4fd5843602347ea51fb8bfa192a8fcc5010a0e0a4c78451f786320c9453d51f5a1ae0e621fdc3fb21254246161833083f715140fd427d828e06b484840f581ea09f252dca5b21fd47ce2ac8410969b06b423841bd837a2d328f8c50b09fe163a684ccef044e34228f7c23919bd2e7e86b910505991d2e5cf874a97a70c845e951ed929a0c7c57751eb863e45f28f4c50b09fe161a8f3c50909fa161a7f2cfe504c1465e0e29196a3cb3db430645eb96ae2f1c5f842c1862e0da42f582c0980b0e2c09a8c0517df187c17b4b9b97de2e6a8f1c38907160b0c14651e19eba1e1a790cda91df611bc79051df835a06c44334b2f86862cba8eec5252235476e02180aca3b3056c0844f81a3523e048a3478da17605547e8878d02f1475e30e848ea3ab0e342d486a8a38b06dc053817a82bf057c8e245d1807617423d5c7ab0ce90ef63a283bca3a70fbc8e351d1821a29da8e7c2410ad547362918586a397197c2868407096d47260b0866706951eae3d5873707291cee30e84991e6118b639d862ca38f149c1d851c1874a148c8e051c582b6008a32fc65f0cc614327aac00b1ea9470e1318bc6a383156428651bf8b7a1aa28dec5010b1546ee362861d0c891c4600a81228ba3022c011427d8ba209f228bc66f0a2e15da2a9c0bb0e2106fe0df8552a33f17d42fd8a4ca20f0e2c30f86a88e4f06ac03387269ccf1af48cf4065812a0192732c05f220d31de30e8646832300340c84c6f801e00740574c519cca399c1f38c6e8bdb314463b85ec910f23f40338886a20f14ec1ed4c5198ae313c1f18c509b3b01b403588608a3f147c8834d919b22104c6ce45db8bbe176c3544e0388d2380a8dcc5d50ba61aa28dbcf850cca15941a651b586da0e528d9c11d023e40227c8c0bb1f21406635f9018a3631a3431951af8d7a40628d6c61b0c3214325bbc1b1061242445bb462f863e18ba86ec57d21b9404636290110c3217d432350e78362439a8d5c1b100ce439e87380d68c5f019c61744718262184c35c83970e621ba43b2879d157a11f4238862ea15f06ac85751a98d760b7233dc6c10cf5469e1f98bfca34b1a342db4cdd99920aac66e51a38bea2512603c38b065e0c3c59a8b96974701245d181e7180d468630e8494a33f165c05b907ca33b14dc35445b5817616d28cdcb2f053d1c3687a870ca33314947a84f2788ce11cc79351978386098282fd05f05f5465623a8daaa29b06c41ca470d959a0d4455c45b58b2e16d43868252a0db1ad48a647118b3241b43888252a327439c06a519188d63bd24dec9bd1e01463e8c689d913fe0da450c518da31a297c1b68a70a31b0d941b98acca31716548bf50398b2a40e28c4c5d90529461627b85010b1127ce0ca817893ab27544f989e0817b063c0ca80a7170e434c08f80bca2f301147a951758ac2102a8b7c5570b11453e35a914e979b04f45ab8f6d178e2f328b1c3311ef545462fe8682a27b196c45884cd115144e635c9019836a4062388c72b0e2140e635e9039072144be121839e9e173cac1f38f0a938f0d5c4e3505da25e4172891c6bb0d622bc283fc47920993f9e2a385b282d300bc0b445bb84223f9a12fc55f04bd14862dd916e8a27148428946ad8d6e1ab20d1c1ab034540fe35a903e9bbf188c6ef4dff8c5237fa820c599208140c632d903097e318a45f84bc78a762f1a69ec38d20fd0e8e1d18d3ca1d716ac2cf826c8de71bcc6554f8d9f1a3ae25a7c433169d40de81b81f103d636f281bce2503c6393a49fc31f064224fa6e4c2371b8927e666d89f89a03340411b82311b913406680822b19c538fe0fd87010e61336e66d8e3e9ec315742054e739c5639cc6a44cdb847208bc11a8cda9c7f38fc670822b19fd38fe11b918c9c2f)))) (q (q (q (ReplayFast.packedGroup 6 0x173e12685b70ea202643e380a709a6035c2e7881e8f8f1f9c26787e28ea3071412484ff0a161cfc13485868e7f005c0e1800f24950e561ca90bd2291173e39f87bc849b173c26b84dd1081062606b8387038e070c0e6824d0fe62cf43fe87c309ca0622395c0d70c2f092c13645cf89b621122dbc1c7038a39ac1a381550b6e214c26487ec8b6f39ac0e381c5068e05542db87e509861f8a2dbce6b09ba132c41e44e7838e070c0e28349068e1a6466a44298ad21d7a095c131064a184c338812a87073f7c3f64381975e092206bc3831056035c11288070702099c63784e70706070c403838104ce1ef40d8925b107602e406b85b7002e0714007916b00c601d41fc8e771a021b5c20a875108524162273c3830386201c1c082670f7a06c42e180d7044a16dc92d883b002e007428581c5001e31a4031807507f239dc36d840f18de1ccc5c78e7303e20e3a1c0c38310ae0e0407580e72292201c92d83831076165406b85b7038607148b5917e8703035c112827481af0e042db880724b60e0c41d84e71002098c3de80b90362099442b86bd204e1cd439687330dba1cac3c280d68b6f0e0c403925b24ce207c41583531002098c13284488707201c1c180c104c6465c2db92670b9e1fe440b926906b2006440645cf8b9e0d4c1b683651046006440545cf8fea0d5c1a8880500321fc22dbc807070603048cb859301ce03ac13182670b6e200c3fc81b522fe109493245b7a046201c1c180eb04c6099c41684ff0a16162c2b9925e8707201c92d81c7002e070c007838300e2311417e87390f7220943e581b300ce39dc36c86e9029204bc0988811167a209a29fd0371f190e0e29f83830d7e43c43b98737038e070c7bc878905fa0c7c86887c68707201c933853f09c2496c3dc8825102e06cc05c83830b6e20b435d91a90b2a1da43b690550ea21b6c3c2923301ad16de4039267102e170c13287f924d20d648a8880c8a7f201c92d81c3038a173c29f87b9104a20bc0d986b7177a1db436d87850fa209943fc88430b6e185a3e8cf9d105914fe0da86bf09de1dcc39b853f1ef1173e403925b0386498462282fd0e721ee4412882f0d6e2ef43b686db0f0a185c7ce882d04ca02743fc45cd967a12722dbc22d1b6114fe0e381c307370bf418f8321060e1f1c86887d0837f0bf40e382cd0bfa0c3a06bc0d7038e070c0e2859513c6436c817902b0b6e0e6c288853f03da36c46d981bf0b9a173c3bc50e78172439a938c7e706aa207a3d9c7b90f6e0d543d9526f9c7a3afc0f38deea4db49b43eb83550fe949b61a9836b0fb949ae0d89146893f2cf424f52698ff220cc1b088168d930c842a286c8a4cf071c0e283470692065434d919688531a2421452658386304e6c18c131821498e0cd8260a4c3005c0078070a29b0d5c8a6525f838631a292ec569049146ae18f91aaa4b703342d5919684e3170c13852598386496467a81e71a4549660e181c50452495e7188e6183ce398292ac4ff0a160702929c595036a45fa928c583049209a45d74809821a051e0338146900f201c2668808a49f070c926c0eb18bd492e0388c5ea4931abc2b88674828706ac03381429cd70584735508b8b4a09823b1c6b921cd11fe5b2864b0c3e0ca2215c3bb0ea21d8c215868d08fd1fbe3f7908aa3cf1204296513b84aa09b285ac6370c7a1aa2850c08b20793d3635086950c893bc630d853c93e7063c4f94ead8076092228fc2a90a3d131626284dd09a22c8a74ec36314d106960d481a7034a226a735c1c7038a199c1a74e139ae609aa6decdbd06d20d9c4db4dbd94fa0dbc4ba4d3389462d5a364c6bd0d91347e68f8c8b07ce3b3268fc3e507c6324a641c6bd04f9147628e83ac982b0f9c74e4b8983be31125b2c6c50c892a5e64183e3190d216e1f283e91d5921562cb8b652289211e360913a908702e485a4457982a115a41fc3e91cd51fbe7a683c08b1f187c17c45098d3219fa27ecd2f08363bb2008c4fd0022134c42144fd89b200421d2cb89152e3bc420e8d3280230e9442d83a5108e004425c885480230e9400890a10fdd0e8668e84131a3d007e5468ed508263b3a008c3a502ca13f400f85090022163c0568dbd0741163e1d2816509fa142441f82690b1e384c1d0483f874a479c07383a0874b0e9441f484f835a451a41fd249107e1334427430b86163de2924c4bb0982210a923c14101a52af60988abca48b0a0416547558b321d52921c0c30871490635990e6833306643545113846e37da090c2c9024143862e18274a1a3187c17a4fdf82aa0d1a788c6991fbd06ee0dd851b0a9e43840e44dbd8b86161a4c9d113132534b68688dbd1dd610746964d399a723bac20d8d2c9b333c442378d989b7b10546de5181882e351269cc413084234e26dec4231a713196632918103e607b46de523fa47e37ac0f98eb8a47f07bc0fa8e24a47b32746578415197d48ee0d6831f228d2a465488efd1b5611bc7915239813a034a8b8c1b301a935ce2e182489ad735ac6b94f7d8d6a02e42ca85451ef945b617481de9b0745b40f991708e4f48a46c143a78d6a151439343a5874a0e9c1d752378b2a44fa91ac281059948ce11c86169daf3b5c2338ecca463064c0c68178a143055c85043a187420e946954f39819a3ce26edc2bb1bb548be0a8811d02f1177e2ef845c9797) (ReplayFast.packedGroup 6 0x448cf47378022421a395c01114991b5e00890de8dab0044783468980223e2230bc0111ff5081e00882068c1f00447dc45cf80222aaa2dbc0111f4d05fe008817e816b004405a459180223d2a29bc0110b21008e00880228a1b0044286451f99ba33c2273c131185d13962e5851e80430084007812689c7151490144e1835a330a238cb3d065d10a60248ba503d62e5a1cdc61d093213d21caccf303ce345a0ccc19703310e1e359914c870706d47c043818362399a068c0d118cd0ce635f90f081b314dc06c4337836a477a188c08b23b50c2e30c91a284e31afc891425387da2eea0a8c0fb23c5052e008824b01ae40220a2c1af120d04b6192814a81a307bc71d40b389b62b92055c3512231027e0a890d280eb0c740a2401d8d320bea00bc1c5002e02cc11280ab0b86139a00bc0ab003a10fc05980170386003c21d807518bd007605580b3013e034400e850b038a103c818812d04d2160c124809904a612ec06b88290f761afc5b84253825a02ac0688583013e142c00e840f206220ec426840301663b5427f800f1e9e2a32096c0d1013e142c00e840f20621ffc25d8800815702cc92780aa816702cc073850b01a2027c05981b7025a4954127c17d02f63d0469581bfa03e1a0a096c0b3013e0344134824f04a640c409688510976215a096c09f014e03441299031038a092409680d70b2e15a48be831f062606fc3e24253813e142c128cf41238906fe04f80d1038e070c17e81bf1e8a0bca059c0d101561b0c06b824b016609ac2c18f9b025b20a425d882a8167071c0e1839b025a035c055824b038a02cc7bc87350dba2d8c04c8e12816704b406b80d10156092c0e280b3102607341358583049202645b1818983621b5c36d8fa30e661e7c3448396816702ac0598353025a034436188010b063e6c0c4814f109906260e381c3167a138c06b824b04d606c406b80b701a20e1c0e285830492026436a81c703862cf442581310f9d04b605980d101561b0c3dc83530f6a160c7cd87bb09761ef2059c1c7038a034480080b310421edc05580d70496205c13580d1038e0714800812d0db61ccc0c48f79103d06260e381c305fa0c1c868880e8167071c0e280d1200202cc3e4412d838a034406b8583049202645b140b38312071c0e280d120021edc059812d101d06260e381c501a240041918816825b071c0e280d12002070c59e881b0356205c2388818816718ac18882d3038e071406890010f6e035c00b81c3001e01c403381cd065e3172055c0d7049609ca04fc25104a602cc055809f038e0714068900101ae49c40c4812d049215a426a87e90b2e481c3e0412d838e07140689001015649c426a80e70156071c0e280d120021f741a887d901ae094c3f48597013e49c405987b3048e10a418591510fd502ce059812d105502ce059812d815604b40e381c501a2400406b8387038649c427081890d7e094c13887dd0fb61fa419b859719561da43b987790e6e183c7b48f7884e3071c0e280d1200202ac26a927084a70ce404f4201a17a3e941294189836a06a43ef40ab81561f9c26d88408157027c06880d704960714055827104e502ae04f80d704d202ac2b480b3036a13543f4859722fd02ce26a87de8157027c0e181c509ca092204fc09f0156071c0e280d1200249b43fc40ab813e20043eb81a9038e071406890010fea053409680ab0166035c3fc90bd0e5a3e8c7c887fb087e1caa059c7f9217a062439a40ab81ae092c135409f825a0e0404f80b324b1027e1c080d704020074007809f01ce02aa04fc1c7038a034480087dd013e33821c0c1c7038a034480080d704021f741b58816825b04b4128c7df09aa20aa096c12d038a0344928838104a20d54096801d038a003c3f483830ad22f94124438381ae165c3f386bf036a415219cc1c524a20342096c12d038e0714068900101ae092c3fc880104d609b493686bf072a1cb47d183388703071c0e280d12002207c0e381c501a2400426a87dc84e3160c1c0412d838e07140689001044a04b440b926d04a104b6096835f04a307146e381c324ad04b609687e701ae0944112861684a308940e381c501a2400406b87df24da42f43968fa304a20e0a096c225003a003c055812d0fbe07141af809f19fd04b6112800f003a02ac0e381c501a2400406b824b24da09c44fc40d1825a034411281c523e2139e4fc80e718dd0e0e21f87e081a303440968225038e07141b6837724d23f7c3ef40d1825a071c0e2883301a20d4c1b583831045034609680d7038a03440e6881509ce208c1008e611b8d034606887bf025a070c0e28db71c6208a467a84e581be317a068c12d01ae089406844298e661e1439a86dd01ae07148a2842916c5138e27284e31091093e8a5882b035e1f2a126c0e7049104b62db80d7049609343fc88050fea20043598357036a42f439887350e5a1ba47d1872b04d604b47c8824e825b3e8c06b812d06730944127c43f0ff504b60e381c301ae07343f9880109c2093c87b860f05f60bd409682fd03121f0c19c814903ca3752126c5b7049a173c39f885906ae207a39fc5cf16b6035c125873f04e647140ab87c706ae1d423e3c823097a207239fc6bf01ae09a426987bf016e46ac3ea424d849a173e41984d31055093612685cf0fda216439f91c502ae1d4642984b91089)) (q (ReplayFast.packedGroup 6 0x37f603087b29baf204440582ce9b970d941b883731345371e2f082cc8aff15e42bf80b519c936c631382f69b4b01148cc4d978ace14326cac091044123c635a8632917b365c45e811311e1364e04584389b17002c7a84d8788263c5a324c6a10d2a1922654c3890d521fee3fd8ca887cb3a9c64483e51d5d35be3bc86449337135c4cd4bc98cce2f226b5c5550cd134f629e850c9a6f148c30285889a5320448584bfb80262fea175c2eb0d5129e62ed8fd6919f29e4467893c9a3f016c0ec4d0381b6204c0b14d01906634aa672c6270d513076348834e87d3339460e83e9228133fe30f8327108d33d6360880c99e31ff40ef4ce59a5234bc1f38c1a99bb0ba43544cd583720cbc173819e8c4338e43104cd195ae12ec56c4cc388ea210a084c109004532a6330850c991b13ac312850c90db35bc4368cd11c5131d62838220915f128c63b849a87970f2c29e44ed89da12e425e88ae98e306bc4314c6f80221eea633c65f1e5d31762ed8c3982023f5a4a7c575129d30de23a84771d510f8e1f18d8f187e0f946ca43e3986e0fa41f18c38986f30dc1f38d868c4f189c311850c98a3206c0084c4b8ac21aa2620c5290a1930be38a864a981318e431f86a8980b315471283e91c0930062ad850c97f7006c09f4bf99bca11d46a94bf38c76190c3544bed8aaa162400c8b8a955f267c1af8aae97d711d46bf4b9997d62e6465083e3195120fe6288bed107e31c25f6c3e307ca31d25efc6c50fb62f663bc8646966b347c59a8ec497772dcc34c8846975f024c08b4ba59ece34b25cbc53922d92e2e581858896f7072c024880b05de15542864b738bfa19ea5b8c1df0f6616440cf4b6d8d321a443234a8d96da2a344ca4b6d86da0dac4d54b6798960cc25adc04317152cd676883e919192cb674d82bf1ae92c0e3bc860e95cb19e44084aab88721122546c37715990f6624483d8856f0adc6fe4a6d902602ba526c7fd03c121c604580ae90c313d432585230ef1038e07d802281b7038c06d819e90bb21c4526886102262172526c10f022221aa438c865111204344384a35832a066c0844a178a6e125a4f1c15f0969241e04b8022918703fc09f48a985760a84744485990b222a469b82291cd922a611582371a0512b62568198896f197c25b4875846a21ce1198d4690db35bc15f82a71d1d21666728e110462372a42bc15900450cf64ec8a5f14da28d452a833d14dd214e049841090a30d4c811484d8ad6435a3e2cd6b0f8a3552425c06703560c7c822926a8fff052c13047c984aa1f2202dc05b00ae067a037c05100de013c3ff4767867e067a28ec4790ece3f1c28e48498036049a422c171033d210e4218da508e6362a421c46708d2364a347c091033d18c62a283250c61069e0d383150d1d210605c859520f920ee41d8a170ade286241ec2bf20fd20ee2b98575160520ce207840d0ac212d22eac523010244342e985d50fc21622326c61d09321932417c3f307fa1252232d15918a901662328058905b119484a47dd88ca1f723dcc4650f711f8623287e09057119485a482988ca484a413c4651bad15562328554904b1194913482388ca4822410c4651881207e2328fd4903b1194902481b88ca475240cc46523c1205e2328c04902b1194596481388ca3fa22edc4650bb5204623291b8901f11947d8480d88ca441a253c465094d202e2329068900f1194860410188ca0402344c4650d11201623290969007119469e480188ca41aa3ffc46517bd1e9e23287a68ffb11947f1420788ca081a307c4650c1d1fee2328e948feb11947ae46a988ca1aa20cfc465033d1fce232805907b51fc60e685528fd724844a08357122d1f8e12a82488eeb225c43688a68ec3006c110471186320c4c48e470790f221cc25e88748be71f8c4d5459980121c42100c0bb0b320802276c8a9099e22ca274c50709f6162a232c4ed09d2106c2f984650be613b4274841b0e0e1d0e2928b908e0f1dd45b945f38e8613b62f9870689d313a43f98bed180210843ba8b6c89d313a4276844307ee2fea3a1c4e909da1d843f5469d8a4a162a274c4e909da1a7420587f10b861fac60087f30e862fea3f8c5c3083213b4274869d0816104c5f987eb0e86302234ec5c30d391a9600491208d3b1a9434e87070ace1fac3f887f31802104c5f947f3883e10645f647f1808613e47b584410fdb09045c547eb8fd62dec20d8c008fd7109420c8b6c8e0f13a42768fab0e0e1fac5f9842516cd1fae20f842116f51fa62d584ed071a2f623f3c1f103de2fe22d1c6a10d2a169c2d187db0c9110a659a84288fcb1ac482947e3a0a226522a0c54111860d5c46247e18b8246fa3efc00b1edd1f7601d90948fb717fc2fb850c8fb32f1c5ab47d781f60b1c09347d58ad60a52310c621026e12423e8c4d3098e29fa357c6af0ade43e23e7cb3d06591f2e2b7917c80b3017402c416182c2199c874846106951f2604a8565043d007675582810b2200723e3c32322711f166fe82ab1ba91f0e06580228f8302a405185368c43123c5ab862105211efe7e78265177d1ef68958e6517e11eee35086950c8d1ee6299919c8023004490b47b7802243722e8c0110ba11ed600891ca8cbf004432f415f8022057a3d9c011210902f600880bc8f3f00448084779802246b23b9c01123651d4600890428e7f) (ReplayFast.packedGroup 6 0x2824036875507d61adc35883bb141a283c502824f18ee07344eb91c70aa60c642008c02817717142df80eb088210fc0f48201043a09a400b826708561ef446a80bb11b60c7c0368b37190e1524373861d073a196c35448db91d2135445d48d5942a13544ac47bd979e23943a9c31f203110ae2e285bf01d6170c220843f03d20874134801704ce1d4c7cd88d5017610ac18f806d190e15241ce86e7a03228aa1cec24f0c3a129c3de9019073910ae47484bb11cd02ee373831f035a01b480c89d11436289405d842a91ab285425d8a128ea703b40738441040209a410e88d51fa2236c036831f0ea51b9e37388e891ab28542698a188eab06bc3aa8bad140a1da40e688d48f3f406447441cd839607345f889e4849f1e7c5dd41e984ce0bf4127832f087e11040758c9303d11d4e80c875283d309a4133821d03d2283446e89cd140227fc5048a050d6e06bc3aa41e9a03207a246dc8ef06ae236a5e7cbcf1459324e2518b5714232f1c632475391d21d4c516474f85ca0b3a309c11d023e008a0f4c26904ce087451589d111d228943a786b9035a184c1cb87310e5a1e747d181e91f2210fc50d474f945623a451286b9035a04c484d424f85fa08041338269043a11043a7843f0b86039c2df80ed142a28244e888e9143628440d6806d01761d4c2158a2d144a187425387a7049e44da4fbc0531de11d4e1b786b306ae257c13e875313ed2396477836f1175237e0cb819902aa35aa3a9c10b202d1d3e17e8269043a40642668a0287d741043a9874f1f8a0faa215c131085523567d18f908dcf06d435f88e511aa1b9c46f4a2394320dbc4ac46e78eaa2382215c14908561b9a4b2c36906ce2592508c38b009207344f4420181d608044f3ce5913b327646fc81ef192527660f881f51899115622a8de31b6e07ac6fc44559c6a07c40f18e408403039c2e1844104020bf4134821d144611542a48d23139f109476f4455941a1ce451543918d720e42100c2fd04ce09a410e86c5087e110407582010c82288c4e78b351eb2317c327832705c211544ef902313ad273e5e38c5e84030804193861f0c8a317c0e589d9238e40b2100c201205a193c62f420193fe273c4f38a15040228424ecc9ff139e276446f8a11062606b47c88fa5071d3d460888a029e9737ac75c8f3b83e63212797cf2f141a0c7c4764f2f86420c9446e4be397c607223cfc79f0c36211a78bc59b0b3a1f6c3dd4f07a1d211845e44edb8396076c3fec0490ff9289e4ef901913ad288e4ff87391429100e59e8bc707310e764e889e91436100c51341bb873a06ea498c06d11b91f663ec8b3c8ceb133451143938d6619d482d83928a0b141448e832112613b560f98df29c6b38d40f38e969da3057c2594ec59b9625c41b6897c9d5f0d7c4b84e95859e11845484e678c72399a744c34302060a5272ccc7f1bc607cc74b496f86a60dac4b742299a1e378c1148e58837b06f40024e7387161644011819f02060bea683d1771ce6341c1138cea9ce708b41198dcc9ce3006c08b4e6d89ae269a5b4cb6909ae2c52735cad915be12f456b4939927224ec25e89409ccf15543ed4e5d8fea048a719c8110c0508762e1821c999300dc6644d83a3ee360c189831b124d360e6c18a7a9ba3189429e43cb8c4a0f2a6ddce371bca079c7524db983d607c46dc4d83864a0c8447d4395872a337a699c13109c108060e682009a130e240cf49bf897226fa5c9ce591bc608ac74c4b2f9a6612824fcc7f51bcd21d614b860690e7164419748599b76314a3f8c9f91a1208b41198dd08f4b33ac43a8d208ecf13dc28186028e13455c7384661864a0c7c4d04505864a0c7c56544579cba089c74c43d98ac61aa21a2cedb10e6389a19ec70912450a6e1198d18846308d411b8d0e843b039c10e826705361414220843f01d603742df80ed0d8a20341128231068a27e48c6865d0cb60cf41ac836515490d16362880d0462115c30f838b19b639cc1f387a510b239941ec8193165e0bea118c457064e08c210ec0e70536141430f838b0d8a1104112826701d603742df80ed101a158c10e821f094e19841a287670026067c3f88d8303ba0b9c27b860b20251fc630f83272441141607385048807100c3f842eb85d62e4a6e4cab5158a214457c46cf88ae08c61188dc88a0b110421f86cf04ce03ac22b850503b6076432785010026103c5c781f31b9f336c739423183ea07bc7398ced0462373a367c0eb04ce1104367864f1b051b3e21f8f671a550f6602c83d9033d0bae20e8f3a853703b42e285bf01ba03ac13380e7088210fc14d82eb09461e92175c2250d9e0bac3b3822505d63d9c1988281094234b41988d8ba2f2471c1674767871604f4314819f068a1aa2175c38b043a207c2b182ea8d9f3d9c1128e331b161d9c2508e670d9d1d9e1c587669ccf1f9c730ce2503ea315271dccbf1e5207cc7134e339ece0e2c1128e331c761d9e09e87671ef538ee2508d2c9c67087410d850100260774622429b85360cbc719464f83b6193c0ec4e3381ce0c3c6e4ce331c7608c46e44e3b99be08ac67e46cf8d9e3aea14dc32f0535360e62f8c69046a08e46c18c108537099c07585c501da089462284291c720a6c1a28d1e9b17087410d84f91b1538e662284290ffa076a718c4f90761384e09e862905020bea708c54111a5))) (q (q (ReplayFast.packedGroup 6 0x41fa764c0eb0b8609cc121807907e60ff41fc8e7f05fa018c7c883290f0e3b240668f39085e4244130911b05c213ec3e290089fcb03ac2244f9181d6170c139824300f20fcc1938ec9019a3ce42178b331fc93c7e075807907fa39fc01e82c91a7e052c7a682609d9303ac6b3c5c308912ab636a902a936f141c7c849ab9596151456446f19ace26dc3788ade8f4b0da41b389aa8e1b402c33f435d955a0d745764345a1ea1c345384239868a08e43d24e8d8a46160c2de85c11c65394e4c78545132136a67138da9054e3a32677c32f007620d4120887319dd394629186d50c0615f48744e4b88d63b22055c0ab13262aa26d3c03b106a1ffa6b3d127136d20de41b915c99ef36fc67b81e71e563c7c7948d4502d2369a67bce531c9639446b3816919ed448641a827304ea39fc3ef8017007609042c8814b24021b54130511f84e609d419780171a7e3b8c6a6820f0c4d34f636a8261041e189c69e505f8b0a1edc36a853c9a9b39fc3ef8017007a34fc161859119df052c82f4bd79a9a2f5c67751198d360982889c0b31361441e24c8b5699b7264c54542398472444a3f8ccdb0fe125a62cb859512d140ae860860e8a6740ac2998400a02f15f480b47c5a4521f12804d00921b943e64c889a0a1ef333c0e450f1850a447a874c6790cee3392586cb11097a2c3272cc1931cb1437e01d87df015d43765398a7714c6139c47f50d3a0d6088a60fc6a30d2e1912557d1f5093903fe07f8c1e92c32584557917aa1973e042c650538796208c32f86a8905b00ec0b881731059330e3fa81269087210c23b8cc29e87187c3224d139e86414c2098d128b13148c2aa86770b1143060e98ef0a17b157420550b594de406452f47518ea20e62474c4ad11d142c64eb831f11ad342608180ff1a120a3a851c55d0821242618c831311b90c0618c83130602242284dc6c10c8d29ae531831f11fd269e4958a6b021a269a84bc5cf0c95312e78e88108abb157462550958aba15845f946058c0a473207ac71101ea297a848d10d23993c361918f0ca10f33d41945085901a33c283fc30b0daa10021bbc37706d629a283ec5fb0c1d3d7e7af8e28a0d7158c2af8c08a0d32034194505b86260c6449050598716187c2aa4b3389ee2cca82ac58d0d823e0432250539e863442667c039199d41464e38d6ea08715242a38aeea0831b045ec4a23944627fa81bc6c10cfd33961c58ce4a05f1ecc4834911863e0c1c488502da3920192815c30b0f6d405e2c28400a0231b046b746639ff2103c2068663181140267eb8a909ff7187c36b4feb97a647b2324c7db0c91080610089e5061a23724e8c56313a208827f4c4d1099e26aa664c0331991333e0188035199d3f8e0aa88ee9fab1a6434886449f8f01948e48bbe9f731a8434d85e50e553ec62338f229f4f2f3c549830d12412a961b78aa493ef005c03889f70a193e9600b91c11e721122200c6c1080126de4c589b706ae26627cec8472309399e31f8e669f2313ec2c44f898d321a6c29e4f818a4619e42aa858a9edf3f0c3fe4f6989ee46f2246c507091939fe0068fea9ae339fc15c82a11ae139fe73f82a71b01380678a91811df1339e67384130836338a673cce708423802771c7df007a01c439e9091176939660c6817480df004c0374dcb8cae3b8a5d6c1ad1cb125be26a8bac92ab25bc4aa44419b9611024b7c36512dd147601b851c9ebb17643ea4e898bc23a2206cc05d01b13bde00b850c8ffb072c3fe45b18d6a16c274ec0eb18c939662cb9206828b1adc0a24e418d6a3e72410c38b10412f363148bcc8e6f071c39b46d79d0e1b5a71ac4d91389383e8628bad13612396865831f11c937e6192889e9b6f0ae415d8d7c991b3bf423b8d8c92b3005c4ac4c87990e32341b4836f12f136c62288923063229926cbc313063224a2228c313063e240207ac31f11f9020e041845101e935b657684d915b11ab635686b115e535ae17b8e870b210c6e6d881c305e507a60f4897106362682661c46b19863bda649c01303b923de190831f11ed24de190831f126d0cf619e831f064a2baa646ca6506ea2672643c9c515da0d9c5424bf595be0dd44cc47518bc62fd45f0473d9d0e1d421a7c73d0aed0846108834e984f0c2454d4c1f8206067a473c31f0a82239a5e7c31f060e243252bc01f055a2e52473c31f11ce246a4c6c98d14ae29941ad8aac94af295c1b38a58931b267452b898c975b136c59bc4df16350a1e143834695732d2c6bf8df7054e39f2512ced91bee07cc6484a1996362aec1ab8ad88d3f1a7c6754a13800a375a502d0a314f5275674e8a5293a30d0416749cd815648424b2c3551571256630b8d9692a7254c60f8415184d254e2118417196523be048822291db25cc52f836f14e123a6080882291cf0d5470848e589a613544d148df89a6133456f48db89a6133458448d99ada23b47868a0c91ab23a4515832314111ef60528f448eab323435441cd93c207344eb455393fa2752220c9651c1e283a21fc6c30d0110ae50a901913fd10063bc8d6f0cee1aa21f5cd2b012610321ddcca905290e7602d81dc84d3175c16740a58142029401142678cea287a10ec15711bd080618f830711b107a6189832114f507361b7895281770874134801704ce07a421f84410b8603ac07385c5017623744e689ff1402) (ReplayFast.packedGroup 6 0x58c02d4457a06e1632117c22f046a371214dc4571bdd08c6118882d053637ba116c22d1b8934f607f829499df09d4677816899ef019c0d58f7c99df03741304231905a08c48f7449597a2125266dc0e70fe131060f78cbc97eb148c274860897d710f41ef4bcb8e920a7a5dcc21702d1293e4db808091f3095c7ed43018602293c47d830711f1293e18f830d149d2ed66e6822f1bed2ce646b806710f52cb63068bd123412b56399878515a92c462b2826095e7132c458448f9eda183424784910a722f42518c38d02d11a2e1b9868b14612b562b885b28d171a2c9244ac18b2e44fa556c6c504e9296690f8df7056238a24fbcb2d1bc526fe07f829292132424858486d8ad63e12416cd0f1bc608dc74c47b58b8608e23d6c81d052a13ec87f47a581be437a1bac98f1ca615141ba474f93622b641aa8aba8c6b451c1cb903f1649171e26284cf137d153e52c835715090dd687c8ab106c62bca136cdbd17ea298a135c7a5159a0dd44ca416984d602ec136401d803a0e2c19781690a9b19045d14169803a0e2c19780eb0d460e3403c827307fa2d9200ec0eb0fbe01e41fc83fd003a09d421d85bf0b8617147c781690a9a34b420784f90ac21a04719454d81d6007413a85c300f20fe40b4833107fa0cbc3ef8f8f0b8a10ec1358d2d0fbe3d9c2078d4d0e9e15720b4c0eb00f2007413a83f907fa10ec2e187df1f1e05a43318d2c82d303ac03c83fd003a09d423f85c31faa0fe400b85c520a216fc40691bb0fbe3e3c21d826b02d20b3c3d68f1f07d73f3c69541699cfe20740b0821707d60d32095c5c316663e94139404d9ca217e45e2401d82d203ac03c83fd065e0cc41fc82fd0f6a2b04162804d0a9a10ec2df85c30b8a099400e812b007601c483c8bb4825734b47b38248803b03ac03c83fd07e62d5c1fc87df002e1d9c719903509f204ac2078d2d007600745f2454d81d601e41fe83f316ae153487886010b8d1536075827300f20fcc2248f39085e39fc5e28f9104aa082c095404d81d601e41fe83f302d20cbc5ab8e7f0f6a2ce45608331052e08941fc87df243a418c026866b21e218042e385af0876170c2898f2103921be43c185770a9a153c2078d991dd5171e075807907e6005c13984492242394406685c704910136075807907f205a41fe83f3065e2d5c3da8ac11cfe2ce43ef8767009a10ec2df85c30b8a09947908e33206a13e42078e46809b03ac03c83fd15820fcc1978b571cfe2ce41fc921d06620b1414b822507c21f7c00b827308922f1467784271e7210bc2898f911e4243dc12a86f50e8a18d4026846f08463502026cee5009a390a3dac16901d601e41fe83f3065e2d5c19887df002e0bf4416886d007a34fc7718fed0f6a0074788812a90db03ac03c83f907fa05a419883f3065e2d5c416801705fa35646da82cf05ca0a14095886d0b7e170c3d3853d188121b600b82730892417c06685291a7904ae075807907fa018c6df87eb143206bc80c8add15aa04ac56f482d82d203ac03c83fd07e60cbc5ab833107f239fc3ef8e951a7e3b8c7f686990c4620b47eb8b510f6a10ec2e1840d1a591ed6198832f01d601e41fc8273223e353412185288b8f095469e416981d601e41fe81690c3a0fcc8838329002e1f7c343803d092a064c24785c701d601e41fe81690c3a0fcc883832922b6005c24a8193091e39fc31f85ff0bee34c43da85bf04ca43ec82947b58bee17fc075807907e639fc00b82730892402459987b48b8f2f2c7ea827321724474167416981d601e41f983fd0fbe005c76481690616171c194861f128a17ec3c382730b7e129c3d390d31d5a27da3c3c61f1559171e2fe8fd516e505a64368ec90b8e05a4194861f01d639fc03c83f90fbe0bf43c3843b0b7e198c6048d2b007601c400f8bb51ee6334480c8a7715db0da458d478780c60bf488680eb1cfe1e1c03c83f307fa1f7c139844921ba3ce4217841118123dcc6d48b4b162215bc5dc486d81d601e41fe8e7f0b8e1e1c764816916720fe4790863f0fbe21b421d85bf04ca198c408860b09ee40d4723486d81d601e41fc83fd1cfe1e1c59c910d0c7e0ca430f83f30fbe005c13984491e7210bc2088c091cb63dcc5da85d115da21b40be8cda95db36342338da090db2fac765416981d639fc3c3807907fa3d3423f8aed00c60bf407590dd04e639fc3c3832900f20ff443682e108c203ac73f8f91048203ac03c83fd19ee36fc7138e1f1abe38a40b48cea95db03ac03c83fd07f2323420f8f2c8b8f3b24075807907fa0fe417e85c702160b2469f82c31fda20b41248aed1a5601948e48dbf143234ce80c88de95db03ac03c83fd07f2005c0318d2b0aca414435584d9099a252c13e8aec9623250456f8d331621171e075807907f23b244e38327052e08941f983fd07c239fc3ef80170b8e2ce4804827321f610ec3318f5f172a41348154f5f9e42391e90e8ffd03ce390c20a8e468b8f0c9c14b8ec901d601e41fe83f9059e171c16780eb00f20ff47ea8f4d07f2271c1938e7f0fbe005c21d85c516ca41446eb881d0c360584109840d12b1171e2308f4d0c5601e41f08e7f04e63e44120825504160a542e3863519ee3d7c815ce431c0a079c77c50098bee1b546048f910ac6095477887da9f23369c1244ec981d601e41fe80170b8609cc764857d0b0a)) (q (ReplayFast.packedGroup 6 0x42fc88c82728f13133c13884cd0f1235b23f5c4d913351e2626084d9164625f42b6c1572389133e13884cd1666090c00e82710f12133c19386c7094612741c587eb0b320b0c59e81dd04c6096c12c81b90ad91fae6ac8db520ba317a267c4cf0fd51e26194832f1d5a0b3c085859903be1e224cdc94b164e22e44c1c067190525f6551894b164e13b445c485582ae12ca267c32900f60b843e2885509a2133c4be4855950a13744bc45cd8b9a0cba3c4c2fd064e317c26284d1099e234c4c189a3198e1e22262d05d0ad61314261c9c5098626ea3f5c07b1086317c6e18c8709a2133c3e2897c8adb0fc456944eb8e9e26c416cc56b016509c613884a3093a0cbc2b6899b048e15a417e82d902fa047c08582c3167a13ac13191c5087a055c3f5885515b113ae123838b0b0a005c2b4827303a2074c12d87b30f6e02d40bd84eb03421aac5b48ad9127609f445542d99a4a266c2b6824304e20cbc8c1838b0946127400e856905fa0b641618f55167a213c1318019087a2f1c06e80ed15a61aac58e8b69a03213bc56d8add0b6315142d84b1d95b21d3c58b90391609213e59e813d002e16142be8627071609cc0dc81d304b21edc3fa819f18ce058a16cc01721e236d43db82d90796196c801456d84e21b1c197849d0c520e2c2aa899b002e090c123848d1c1e05f408e8e7b023e0b0c59e8fdf0ada098c8e28bc702ae3fbc1cc456d871609cc0e8825b0f66008c35480970cd21026204844884e3266c17e832704e240dc32d85690fd62b6458b8a9b127615b45d68263148d1fae80c8cd08adb2b6458b8a9b115624ec276c12f1095132e1398dbf08910b6662f92250e9d09c64cd8327003a090c12382fd16660b6408582c31c1e3f7c1388b4904c63b0a138c27118bd0b6619382fd059e05f413b8b1d05b244c45a48bd104c6096c12c81b917e63a240cf42718fd6286413890ed20323dc216cc17d18be1bc42b58939099613b442782630e621c7c16c8b690ad9266e198863b0c86007400b856905fa0ca44cd8dbd0b0a19fc32b80b50cba196c76781d31d913b3e17e899b065209cc76482fd13362f1c17087c51fde33441cc849b087a406442acb17148e2c4c42a8b049d93317c668835120322aea6dec2fd1336090c1238b33091a0bf41948dbd04c63acc17087c502163b0e6998ad9163622ac49d86b304fb019c13e4eb3988211226dec32904e639f462f8dbd036e02aa73ec2e103ba2f9c3e24dbd98be02ac7a28e7d05f5266e531901914ed02ae0558c871b7a15ac4cd8ade9d073a0c1ff4ead858621344214ea5899a130453f4e9f9b8639f403d88429d070f1c2244dc39b86435a73ec17d1fa21d22716c7d1099a2a126e1c56b17c113b60be84ed00ce3fc446549c9820a2722454c2a111520aec2338e8298b7316c71681ed1b85390e15082bb1d2231f60f98c7c9c4711cc2338e229c3f026c0694ddb9f9a16ca6e4d0d716a62f826e3cdc71b920a946ed4dc99d1e0a847144dc79dba39f41548df68eab1a6435086a30ea9214e2ac88529a1334241484dbf9882183479c4d9388d23bca426c84d223909a686b826908c50b6654d82d9148d025604a83410445353660881f519d9105e20b84231e3131be19088d095a704f431488e9073124de2b08f9e923f24dc5698325123d29b60b98a6c937b3f146508425183511b64de90051b4611b46c742db85b63c3c77483e71e011d862b183410ec22072030c3f100c12b5e4218dc8951b05a42df8260900320041098a8c952f447433390d68fe702d433e468f80b2067c3f980c700450236046868e951b20046a64a8781f620521f4cb99084a0fa2511ca8d1445132e4cc8ad709962b7a441c88310b62a5a507c483104908ae5cc883f045617b22cdc4a7002e166c2ce8c6e8f57283c80c8a2c8ce319cc3388ec2861b1acc3d54115822a0c7c1868a869afb0d0470f4d778c3636fa61bc55d1f09223e09d888e982b371c28c48ed810a364a447c0cb21a921be447912d10dd09ae13588ec929330dc6bb84731af90f6688583d9139521f643e90191101220e7528c151901217e43e88830646217a276c4ed1155023e047819e863b390c18e894912450c7618e831515d538ce7198421083e3462693d0bf0ad645d268ecd271a3a10947674e958a7a32a2721ca7b14ca0c8c4804949862e25225c9cb93083e390a730c6990a792e4e75384131d650a6e00b8ca90d3242fa117c29b045e2e4a72fcea5190207cc6f24e5384ca2f1a728d1171e69391e05480a30e79390e20c8e9e815b204c0564e339d4e10946884df9a1a20c025a2c93f12420c9456e486990d20c7c6fc486990c60c84434491f926e247a10ac2150159084e109850c8a330b345a282d0875b04741034215811608542b3434f8a320d3c1d6449596ae1252708c00907b924a600b838919521a644ac880b069115062a08e1112520d5448d405b802a016a54cc56f173124464888a989c3f158c3344e0d83be098252cc2d11b050ece52c83b29b9b07440b44dbf8d3218644ac4da9879a018268bcd17182d086610c82609a2f345c0f98cde91d323a40cf4c418b5636325dacf4b1cc207c46204709976a1c2411a822b1cbd2ed65da8e2688a73ca42298cbe9b3331541f38e0c9b1b03341304d4da0ca14326a0c25502d12fae7ae82ca905b2fac1ff405b8026) (ReplayFast.packedGroup 6 0x2b4e0bd8fd111dd2afe0168037185522a64548afa957b118437282ce955312345998523238243fc21c4aa59666399c5e24aa3814602a40114a378cee19e42fc8a36875b072c02483ac94ab0b8489a412980823cd409480f9068d213e52a8a5f06aa25ca267d225099e213a4ccca6315520d6c4cc4aa19fba1b4428184b68f9f1f3c24e49a1a03213bc4cf85b113412a7e8ff8448940b06540c7817493ab28144d045f39092049c2c880fb05f50d0e2b582030821066617182e5068606640cf436393aa2a7a160c5f305822a9419983630be52a7e15d8cc503ca395a4eac2bb03e6079c635491ba42a0d441b4891a939b079c616499393aa41c44c989cc95232f1c0ec903b00ae10e24eac99313aa41c24b4c969227d29f6198832f1b6a26d23e1c0c70f85261e1a8898694933a0c226450981fe20720dec6930a1102ae0558a4914fa06f48488641002e110c39f85339746405a0deca7d01562924320801d037a424225ec4bd14ed06f61ff8523002e091c2be8533173610840de4a7d949202ac2fe86410c7218fc8e68ba30aa9049609285f094930cc40558bc50a46005c2be8a49003243a419743d187a2374252dc45d1fae39c42584a49802e090c33b85f90cf226d451bc7fd0f6d2716026827293870b6c15d85ec854b317c7218c5b054a37746d981ed189126ee59e8dc31ed92126005884893732cf46e18398924f249c4a8836f11a1241e167884d1521127e24f832e879311241e48435085a241a4daceb304e5268e05e877304e5266e47f8a630f8e29da4b2c5e1217d23262668ca48687067c1a189be8fa3164417d479b8cb6177a3bac6b316ed1c6e7b781dc88bf388c22f41fb83e607ea372c5db1fb90b6679382d8898b1f441ba8f2b08e63be222fce031c150b6677a84691e010b064b28acc84a3150403680670ee907ee65d8c9b08d2328a055c01d0486091c0fd825108be23246e180ab02fa3d1408580fb05b20b041c882fd065224e47b685e487233dcc5a842c184ee0bf456c8b1714ee2c6c41486e50e621c6c38f82c11632124c587909f15360b8462f42d9848e05f40a880fb0486131419840ab84860944464845f03f6007445882d901560ca4170879a85b3090c12888c908be07ec00e856905fa0b64912856b21560b8463242d993620b641c844bd94fa12f453a4943897629d220dc41b08423b1a464c24311923f7c123845f04a207ec00e856905fa0ca4198861f128a250c6e3896a92fb1654584496b89a629f24a1cad9162e29dc1ae86e51a161ccc3c284210b663b5464548c988be0944458807b0f890e464d88391206e196c05948b194ee13544ba474f8e9e11cc6c9474f9f623bf222fc1fb04a20ca4198845f05c20074632454f84c209ca262c6c1206e41ec34d881488bf1f44121845f098a3f7c266835d8a9e0d741b48351157d131603d87c50439117e30f894487232b6458b8b190e9e0e442a28dda84a307ec121824704a2117c161817d1c1e0b0c0be84c5206e196c427d2252225117e12881fb0486117c7078fdf109d22a625e8af6909f007417e8d33143228922f2ce6b161a3de47da8abc89d724ac03388a288bf0b3c0fd80170b0a15f422f857d0b0a09440fd80172022090c12384c5898a13544cc88c90f8e26d2262c4eb1d961084690425183f609441618271991a11cc8ca4251859e09c412181fb098a133408581fb05fa091c69c85591ada136469c8251133513163e884cd098909c616781fb0bca09c23e8cedd08e63b2a2f2c57d0b0a0b3c0fd801708bf047408f901103f6007419780170b0a15f431382471e8a0bec42787b7016a179473d82430fa2117a427c01703ae074c3d991c504e5117e7ee845f0a0640c40ab91c504e60744418844c8fa316142be862716ae017c29d80230f661edc04b8c67085a102a138c271206e196c91284ce84e33d5417e832f138609c426687d109b623345a689b890532bb456c47d995b226c41b78b1a8a9f153c53247898c1a31922dacdb518c909c612190010fb2098c427421d899a136c4bc41fb84e213341238789043a15f42c28271048615a40fd8643200e32942da882909822a844588b1f09da250a414c26309822a8458f8943175a29222dac643200e32940be90370cae3fbc00b80b50d3618ec73d8f45064e25f417d8fbf153e09cc8e28f4108720bf44b584c119ce2c2c58f88a9207107ee1238e7b1e8a05f42be8585002e090c2b482fd06620cbc24e84a3023a047c161862705f6072c2da827303a2074c01187b30f6e025c4148c6703f6068431a8ca483f71cc438084c1164222c458f894300ce07ea2dac1cb071639ec1318019238a06dc21e8bc702ae2b4c35584c116162c7c2da8a4892d70bf419381d312022a0451b81ad0b2e45f23f5c5450b651e2613884cd0f12349410e827104860bf4267856b0cb640dc33f8331093a128c4e186ab0d2a1f4431a87330f0a1fac7aa82c3109e098c26d89c112d615147c547eb802e43c46da83cb0f6d1f4626d899c8f130874138832f206e196c267c4c109b626ea10ec21d099a09c210ec789048e133c0be810b091a2ccc138824305fa1f44193849d09461b1c3148d6d0fd6123413191c5087a296c10e47d182fa042c7a283310c7635b44be82fb1346098c8e28e7d02ae1f4454249a385fa1faa4bece7b02fa0b8474f8749036e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e2022c045010204ac2e1801704e60cc4026832e8257020409580450b8618e431f801704e6139c1c6915b154904ae022801701021904198832f07163a344e24081808a170c53e40458b8604ac022808104862f144bd89b48257170c10e8045010217f42fb83ed0255087612380810af6090c02282730bfa0e344ea82cb0a4643fc88d85f7099608741418017008e0ffc1e487ff00be057c4fe457b810201142fe901f0a46446c1238273071a275469c40458af6170c022457b802e1d742de85c10b0215ec5ec45bd8486020416682d104e61eec5b68719166616f414090b9217e06542cc8e0c8b7b0b34168864b093211842de8fed03f6383a2dec2cd05a209cc325849908c21eec5b6810b002e268c5a882611a7e07ec4f385c71272286418f85e4898b098451a87fe843b0fcc0954081810213142eb821d0b82160c2de8ba31a5108762eb84c50c0a360c0408523048e21840be821d0c1217645a58e7490c309cc1c68243002e407c5248d3f1369175e04080170bae15ec43045d7898a148c00b85d70afa19e43bc84e68baf42442624081898a020451c8d830bad28e62c186068baf131429182470c0a1824139838d0cf2175c40885ab024a0fdc6894081898a18f431b808109cd28de39f84488103160c2de808108522042273c017212209cc2be867718a113162e184c5002e139c3aec57d0b0a4102273c4e70562091c0be821c89cf131412382430e32123403d8f45146e1d2414f8bef0602192c3ae84991fba07ec2734a3796da42fa4fec17d099d27de0be8e7b023a40ba4eacbc5239a18f431b8554934338b425e44bb8976134c58a498d899a130426c8b22930b2f2c158457f871615fa2e8ca510ba11dce00b877290d71354435497b838628da4a1c5a9218124d61938ffa912b22544fe43d18b4e0f4204ac5650129086635991b4818b031410c40e3838e038a0e2c1c51801232e05d8bec9193070c5b840e581ca340a2bfc6c30afd0e4e1b48392849f005c12745c791923342261c8cb0b8e130a3b0c8f90ec1237649a8b050f8e2c1a450ca7309f63f7216cc2b1173a0a7a0a3c325028d05b616c816f02da332a1b8c7b302f50d661b8895506b2261244ac36506b20dcc55942d99aea05ac687422d845a0dc41b38a08845b257c1b2899c845308a4119822c83f7117c0fd82d8907308cc41c8227082634123cfc79f11b91d863b086a89123458c196446d88da20dc0f98c3a90a70fdc632483da1ae11742318b3d04b204023aac3f11e71040e148828f02063f4a313c95514a63abc4eb408f90a6023c8f946239d4a250c53b450380820644093404584ea29f402244099cf63d146fe817a8297140c3118f08808b01142048755098a047c00b824320f60b34139814b0a3244742818b5d099617c48f985ab0c4d10262468755098a011408e811f0486091c139883d0812446a41ecf451cf6005c5728023107a418428c483d859a0a04265440989f23d142469101059a1b1c599811f1e8220f428c8891215a0be40e884090dad22462f88fc10b56363417786a8907b0a0485f856b1a4e1a6c8f986278c4e36323aac2d10989081e0e58049040d189e00981de856f2c9480c8aee8563189c44882b1056e3552158c2b1055e3592313c9f71b6e37c415e8d52898b29f42628d830486091c31389b51a7e2ed2313c71907fa1eb2262c045048e05f20d4c6930ea9052e14182851619026e47b8a3e808b29f402282d10136052c14f8449098a09cc06688950a4a3724450414b94fa0114168821c813713141fe8045098a09cc1218a7d0ad208941688d251b06091c04d8449019a16ac54f86270ad6214c7e9409b87c229ec81f81a90296026c6658d1b19be20f41fb8d10829729ec81f814a8c4f0b444f3898d12f632ac3b687850b66151451c89d4898b29f402282d1044a13146c183e11af237ac75e883d07f23a8a262ca7d17690116022807a829726844bc404584e629f402287190296189c12384c50eb21eb672f84211a2d1316472833c82970e3453e82cd01f6131459986c70f5a082c0a544c5808a29f416680fb2016090c8b984c516a63f4c2dd91f3032a2a7a262c5190a06052e2cc814a808b011403d414b83be26d2022c27314fa0b34585828501f6005c2628525008a1b540a58b0d16661b1c2c3824316f6422a262c4c516152c362c287b70daa074c12187fe898b29f416682810c4e13147074b0b8e323fb480d824313692c262d584489143210c7074895a1fe446c54f489185660ab415a8d848793005c1e483fe8c4f29f42c2857d002e189c12190830f6e09cc36a81d324c60be2435c4df10d521e64508891112a0d5443c4af7a06602aa576cfaf201a0982561c00d008a2b0a53ec44d015629f48ee83ed08923ce41394ae582a6025a53ec273071a15f41218017015614941fb907f14f925de25d84d512ed29f638c8a7c9557304460782bf185123a6474844c9523183479c8a9095430fb41fb8b5694e71b440ab8aa093873c2c66048e987da2aaa195c38b183e0caa458cf890a1901ce0068072911b121424188e8903320640ba45d1802e445c2e841298252264a444c9c3166921ae2648b2289cf298c4448a7714e623fc03384e68ee71dcc50245b1832a10e20d4c88d0b6221ac0d4888a843b087445841a9835213ba524c44907fe29242198ae50f6d) (ReplayFast.packedGroup 6 0xb3483d8ae50046301c67285190a1217740ce85b51745301e00b80b5182a0f3c0eb901498030114121907b0ada160c0df80ab22e647148cd8622975f360c68941bf837e1c640df90331fee01120dfc683037e149c5d741bf837e05f25ffcebb08323ac25f6c30f01d12e3e1988b8e97af03548b8840c97970cdc1cb454f8482153a5e2c3311a1a0cba5d7c0a91e9d2eb66f484151bdd295e2df8a56973b01e46224b8f9b0612740744b8d8eb203a252bc265145a41e43d384a714ae2dee0be82491092088a52bc6c320f228b43d38f9b1f0a188c52b8b928883110400f4b6b87623d4c27b8e1096ab364420f84191b1111065ca8441044e08d42098e6e9643039c0be480f807603844074aed890a067a353c2551889102600b84088abf03dc06d421b8442086c280855f071a183a2d8c6a10d4e45cc7c0915286ff0dfc2d849459a0e2c821bfc0eb06fe2ed2416cfd70e9d0dfe0758b550b86149429184f909ee163400c80e701ba03b4518816906fe10f41ff8b6b128a0cbc5bd882d201a2bb402c8cd71b292dee197813d033e2ebc69c4b778c520cba5b5c5c316d616321bfc5c30b1a2d541bf915b16d7148c0de437f8b8616340738b5505fa03ac5b58525065e3a7489d82e923060dfc2968a250c2a27ba1bfc4f7092a0dfc15b8e0096e33d0c1944b5596aa170c5b483310652187c82a4b6b8b8616345a6817d169a43842e1852309fe13e45b581551b2a03ac7a081bd22e625145da816906620cbc677811f03a227da5b5cb4d21de43825b4c0eb17692d562918c1f180d2d3607390e0915322a457c4b4b8c0a1132592c11f008d06660cc8d088f3313ec27b8798964305f40b588ba8387072c02481c320f9255e05d80789177255c45d47e58d622c843f2495f8eda061c7ff495792be1d4c4ab4b23a1862c860c390b6963b0c7c1cb47cb8b2a1f2a58cc6bb1f6e3902517c6b70d6228ba175c559245508ce2e78b8f05d60794119823519f52c566fc8d82961b333c664416797fe059c5b54a178c3a285a222c4451b5a3bea222c421083e351a221c443017611124c4c48913111c3638682ce8b6318145864347868616c41a34b0d8b861132585c5c321c2011457b4b0780d21e7a559c2e903b525562e180aa90a715d44aa45b589463c0c24e40918d0602422b1c489094102461678017012202ec19786c71b6a0a1414082e305ca16d40b480dd01da067c42985290daa158a2dac2cf050236d405d86c70886030c87580ed033e158e67786a90ac6365205fc4a31979024655980e70b6a0cbc06e80ed059e0b8417182e50492011c0cf8091017e0fc463245b595660fdc2da832e95670cbc0738b07002e0b3c6da8249008e0b8c17280dd01da067c04880bf1ce62acc74e4b07859e098c073824901ba03b41978d5905c6067c71888ee95e3173c0f98b8e954f10845eb435f92c20d7c91b913682d743646bf816b1a411d0634687409493106477549ab9356387415e8d5a93570aec15c8d9e932f1494055498980ba04fa4aac57315e1254e79489531a89207e72c8955103d256e4ef84d313c1255672c8806929f0b8c524819e8dcf1b9c50648c38176253a310c62111850d7e4ad835f13120d4c4cb435f86be0dac553462792aa0d644d58626956702ec1f88443111e1282242c48518711f6e4058d7d0d5119f64ae867c818b092c06b8ef1018a1f6a51ac64b13d6182a26cc4d904cd261e3dc83dc92a7107478a484f909e28d41b389868fe7005c29487f291bf1f9c5c745cf92a6237a2d3c63d0c6e15542e789d50b4e19dc41544fda14a13f2257c1f103de327a049c6430c7610e45f98093095d2a960f98c98951f0eac4b54a859ad239342378e4494ff47d47bd4a7d87ee413a51cc1cd0f8a28e2539c4751c9528e68008626817f02fc51c43b58a4e0ed24f8c093081d256e500895b06aa27c2257c4af214529b632d84b08ea31d447bd4a5b84b63372524c091067e31d44df4a3f8a4e2d5251ccf491ce528d68448994945b1a5c84e4441844e08d473441cd888207321bbc41f1b0d07361bb81cc93fb078c72242b5910617b415a82da882f105c20e8eec935727b41ad8956874b0bac1d282bb171d25de53289df06d625e2175c2eb171922c64588d2f083e3522458c42508423bfa2c4c6990d2216221acc3590c4d0f9e4e183e7116238921f3cd99055231ec1f38e84899325dc26448b185523a2a15bc2b7203215222bdc5432405152682189aa856f15242bd82b68a9315242a28afc8ccb005c1a58665116115ee2a38afe899315ec2648a7e8ceb0cdc33a440d866e10340d5889a881b0cdc33a892288170e2c85e840d08160ba406249c58a02074c871822124c526d6609842518d119f633e8e610fe51b2e3ca86cb0a2d268e20a885892f7290c8d5496b9942106464c48df9942326420e8c1a8c432d5c310412594b604921bbc3771d8921ae46f8d6c8ceb06cc63844d98cea136451648618976286242bc0b1008229b23aec83309651b5e1b2917e8c5f01142c64085810a033a302c04521c117965e482e51cb5175e54788c48b8311ac75045bd8b42459a2bdc97712f10b7e09782de8a83075c36b41098f660422261c86b0985139e1a3820310ad132e354853d0cbd0f261e48a7709b22a121e4c4cd12d50876098862e825730d4040cd8103e63552026c54100ce)) (q (ReplayFast.packedGroup 6 0x11ec1e18795105e304a1e1c6f50df61d143bd83c309e21f4a417c2250f92373a404ccd31eb235122afc241016114c607c8de6846f106411b4417a4363db414842378abe34ec2b48417046e3d6478a42379b36157c69d8569082e386411b88091e26431c6588f1507ee2e448e384431ea6126c27b8f1b084e002423d84810f2a3c1479c86f500961d141e1853103ba3922404c00707ee3c52400c5bf0899157e400841f1dd903e607c855f222d200653e8f148ceb230c05d90cc897706b458e43a980e2215a143c4cd0975060e02b8182833b0bf40ce421187522c320acc159050d05760ae8210881b19d420645818b02265a0b7c0bb02dd1e1e0b980711089085610a80b08c6b3de431a475b87161e1a2f9c38b1079008601085f28e1b283c53c4563a3d22aa22adc01710010dc600b837086330c6440443439ec60d0a1cfc52321d10046008867a86bf257c861416f82de090c1acc37f225d05be417889504aa090c2ad839f01d627f4122875b0016006c1af86c114a6304c62f816f11760d6419381230e190d7e12188950ab627f42b48d25071a095c12a8fcf0ac60d7c9264563a48610f42b18bfe93fb22541c6825704aa20bc075865d13fa294c19783311c261272529c89504aa03ac62249fd97e631124f0c13d065d225612181688ab720bc04781b70ab6039c864482f848616321cfc2430a460e7a3eec56b099d069e0d68367174e069a3c1cb0710f91be637c86b70d722b1a37ccaff0d7e2b2a351c1b320922f5a34bc9fd1c0d14567e585150acd0de61bc8daa8ce310b422143799aca1d641bc8c428ccb091c5a645178076469a1f5c03b17f90de60f98dae865700ec438431b87a2110a10bc4d715e506a67dc843882a3169418d407181ce2e0c2d781a9013228c4112824702a22e6c16a842916760a5c1bc86f90f0643f46068be900e2145c605415183523d640a88217065610a210bc6970d4619141c5832f059905460a8842883532dbc2144071968e302a037cfed007a03ac03c8071035228c40378216835306a403c8045049205cc0b8834b832e1f720d4c03d048203ac7a28d3f03521f5c17941a99e8e4494075875900f234fc3ef83f307d606a413982230b7e17141c48155069620447e58bed0cc906a6120912507d6099410580eb0fbe088c12b838d1e8a34fc1df82f300f20fcc73d8759002e3f9421c80650ce24204417873b03520c3c5c6467196a21a643488fcb17da132a1f5c241048615946954217807a03ac3ef8d3f00f239ec892866d02d219c42ad821707d519c673d866d04ea10ec11081550fae472488285c31a0119b654682748aa719c474d866d1d310d8653884d314dd0d4e44a836114d227841a98a5c86c319ac2a9836106da294a607c0cd04e5301e7d09012980336e46dd4bff817633bc076855b011a08823a5c74b1a25202e677801906610666405819882bf057c2314baf8a2a1002558c5590d39244e489831f064a2ac2489c9190642244a49cc939063e39aa5bdcfa10e2e3c22142c28502952ace34c86930ffa2aca569c26300892a7e03681ad0d7a151c71f8b1c94af3f2c28a9084945b0fc473249f78a4645bc7708c091a6d20661f6904e8f830fc490546899d2237843448c7c8e93187c84d472b864e2fba344c7591d1d1966851801b104505fe354882b211e05fa2f8c6590be206740df8759083e397a32cc5f10eb2023c0ce8c891d7e07cc6f745f1811e06740df85dd9d4616d620f8eba8b074094935456d84c60764622450997e22f1c895444b90923fd212fc7591889067612f819d06010f5621683fe879f2a7c226431b8cb2411a12fc19d1b06067404780170d82187c32385fb0bea097c32e8659016a0f3c0e9831b10921d246b580a916f50f3e30f8e471e8a163a18dc1bf1fee295c139425f8d82187c32385f50bf6023c1c5819d002e1aa430b86d50e560c6c12f907b079e2fbc38b801522cd0f3e17682490152028c6b5431b8c3e0e2c723858f032606340cd88191889083e00b87c11cb106760ce817d014602a404786830c0217e45169079177606fc00b820f0d861e9c7cd850d1f0a2e4c18785411c8d083e0478bbb041e0cf42668b44841f06741658ff7089211340be808f0d0617e44f9923122a641e45dd81bf172610b41078e7f020e16d41ff420f8152005c05180230482153c139907b03a20a520cec08f002e0474516819d01460eb40b981710d1231120cec08f0d060b1c83c8f4505ee092485d86010bf2047408f8bbb061e06742b6826324322efc2da8bfe833b023c124915320f2005c0ce8273041a095410780230a1a14f41e783d50895067604782491e8a28b48a990790d861e9c1328f9b1046088c2da87df1769065e3ac8ba2811f065c0478f98832f160c047844d011e005c0db80a71fee065c08f84430b0606fc0558019017a15f48e283711e8210e402f8c44832f023c0538583037e02ac2be8585002e47140cb8f4108862ebc3bc89eb0b4e4102047c0451fee01140758045014e06dc2c181bf015615f42c28263011e19e433b8f451fa20efc18d8e38811f0114131856d014e06dc2c181bf015615f42c280172082067434986971e8a2b4c0478baf1e8a005c08f89f7173e16d48078c64833b005c2c2857d0b0606fc0559041008a15b405381b71802047408f80bd003210f412185f1173e) (ReplayFast.packedGroup 6 0x295c0db82f1090e0554477845909f2187c3014487a38a025a22cc19302aa0bdc1df817c85e336d41669235023e0bb45df85cb09f23d3c695409794ae039c00b81b701760bf45da81692276037412d81d103a6116421e83f7090e2c943d9881f033e200c04b82f10b6e1b3c79789c70ee2205416645b790da0b32243c0bb05fa360c484861f0d9e1634436909a88b3005c52b816903a6074422c83dd036e039c06e80bb2276482c57285b7090e2c940d28908890f0bf45da845914ae05a40e981d107ba121c07380bb22763d648e98673213636d46c1467385fa02ec2c686cf09b1116606e82fd176a06dc24d8a7f073211640ab867294af0bf46224a4792660c7c5664a3d9bca108c6f745d58a46175433c817e940732b465c841d184125f62df8a56928308ac5d48b98925712cc218875c91ff09047f1817491eb06c48c94395872a13c23b7c8f50ede0c7c51e476f8ede28f246ec06903561dac3b686e90db605240c3858690a33cdc1ff44bb8976280c47a831f0edf406452344bb84c606d210cc93b23a226c20dac4bb1406086449581b50ede214458d836d0ae210f48c58b0490a31dbc50184bb043224ac2b981b5087a214246dc7531281214646d836d12fa214246dd25311b521461b68941063e15cc8be476f91ba280c25d8219125615cc428843d0edd214617e8313179e0c7c49d885111fd1dbe0da86bd228e45f439a85950ede13bc58248dd940612ec10c892b036a02ec5a286350e661e1421e88dd0b2a398a495c0bb1256280a510c02308b6278a49fc1d11b51086605d8a03043224ae49e88e38ea62c5a10cca03036a12ec47182fd06262f3c49f831f11fe24ec495854710a2250456a821890a3187c7ca8851122d06d60da81ad1275238e50188e320322be2471ca03228e1ccc3c284bb0ae63f9a25dca030176288435e88e309761cd43b78339143d2976613893a94b71aa432d88c29407280c52d8acf124202ec56d8ad9035e16547734a5b92422b640d780bb15b615cc655876d0f0a10f47f38ac4940728f41318a02826f18742d58f31078a3ce409b881123ad295e40282ca8d2f41e429e842688d73ad419d814d135d11a6235837908d23682278cdbb18021a5a0f5c1eb03c607c472a4395872a13c452b842303d738ac0f58dc094af33b40f58cd8872b49bc211839489e3078c0f88cf908463952001c00309e1109e001842681f3000c07c4a53800634f2526c003198528ce0018e5c9463000c5d7408d800602320bfc00302fd203e001880e941f000c52b4659800619623a2c0030e89261e0018986929f000c4a74199800606624fcc00313f1024e00180928b4f000c2d34485800612123edc0030fb528160018a5a873b000c1ce49d580062752265c00309951d860018760911b000c44646e580061b924fec00315791c36001870c93ef000c54349dd800630da347c0030d1d276e0018a78937f000c4df405b8006016a4cbc003214503fe00180fe92cf000c84a4589800616224afc00320d5232e0018c389193000c82a455d80061572461c0032179228e0018c4a8cc7000c331489580064212436c00321951006001840090af000c73348458006375a072c00301c920f60018cd49073000c678482f80063022415c00317e5209e0018d1e904b000c581482380062e2a40fc0031191207600188ca81b7000c06d45d58006175202cc00300b11ee600187b88fc3000c3f04815800620aa409c003104d155600185549023000c41248098006208a402c00310391fee00188148feb000c40947d3800620423e6c0031655040600181008f5f000c40247a780061eba3cac0030f4d183e001860e8b6f000c2db475f80061fd2354c0030d51067e001819e843b228c57c8ac51256087457a474180063172339c00315d919261fc83f71769176e00181710c2605cc02c42d588ea0b522ebcfd700063c742ed45cb8006023411145878356415a147c003051e299c32e80150d521b54526454d83a605a22a0c5a50c9114c629c8540819f000c5f380cf198514be34c87fa897302ec0224473800614c2214c7df2221106e8a785430e810e862c08586871b116c8ec438b8bf21804286438993b6277c26884b911762d744ee437b800602ac4fb420992ce28ca000c3350542146c339855106f61c9439487030df6082400081c885af0ae401a82d68103020461a87591afd0b56239837885330ab414c82af1aa106ee482836f117d0696673883908360e820d1cadf0ade2b6a0cbc2371c5502b600180430159059e884824880e321b412440498b422c22001c42900e2059c0248f530005059e881800300920e241c583b109f62b0a038c049238e000a024c00307ee2e8a002c1a50346175a001c0031462255421440039462065c02481cb188a000c2a68b40800708945cd804902ce000c16a8005007201c45b08b7516b22de45be8249057614bc2e581ff03762d0a0b3cb9b07120e3404c875f177e059a3bdd02d1f9d11de2168f9e81232d04048446b88ee11ac791451d992e322c28e8c78838315640e04745940a207a2c7c58f0d9d1bd68e388ae8b1f350462244f1814205c42c880da88f70c9c2c744278a1a02d42aa868087871dec3e6404b99da202411b82531a6a15a48638c25009635141fb91c7000e3d4c1d88d4b1a86002c00684f909f60afc2078fd7084e))) (q (q (ReplayFast.packedGroup 6 0x10419fc0fb040e450a10dc5fb0bea1b5467a41c78d6e019c1928b2283171b0401e9006820704341b3808081ff223c22140d7858a0cc416281030bb217ec31c80d701fe02ec055824c82070b142ec85fb0c72035c19482e104c600f403d86c101fe00740e3895f0482143402381030e2e197439b87b92029040e00d82890445035e36081c702060b840b480d701822034130865d203a086a081c2910206006c3b040ff858a28fc3608329238e0b142ec8a3f007a03fc0c58195137e0cfc3ee42e59e6e092207fc2e105ca0b1429385d9038e111c35486d502d2454c121834d01fd111e29385d9038e1a6c33b83ed0d2d03fe14980ed01ba03fa110c03d0bb2111c27c86010a4e14cc5f0829316ba006c2a685f1044210440c887f111b2300a2a6c4470c0200f4198453382aa41ec2238601007a17645e285f1171e05a412a8c4517e239fc1484447888e1b0c01e9079087e41d41df923113e614cc88a911d20160b1400d85f10ec239fc3368bb50c1a4582299c4470d8641d41df92310bb2071c83c8427007a1824162849185f217c42a64447807a17642238608889702dc3514447858a17c413a41c58cf219dc291817f0d521f84225417f811e170c13a866502fa023c0b78447220a3d142e186a1002e148c33b803d05d6162c80f817f0a6618a40e285d5059206943a541c5838a1242299d01f05d6127469c44478b86174c00b852320622d748e085590c4a4204223817c838b0f4c1e6844282ff39ec572817d002e184c847403d8bf600f433b801702fe15e43bc87e082ff00f400b86770bea17ec2fe86c10e7e1aa40bf861b0a6607148e0907b2062188c3a2d0990e3205f2311c62313ea3b2c2098ed28e7f00f42fd844b811e386a20bc0170c2d0e8e02c920e81af092c06b86d482ef002c0bb403d8bea17ec2fe86c1002e112c32e907b007a190431b817f0be2166c36a88f90efe09bc42481b70e8900f6225907b0cba00f412080891f1e23e44178bb4807b1b047cd844b2176435c2fe85f5082e197400b85fb0eee3d1c7ad8be7204233d401e873f0746110a3bbc44b0bea055432e80170bf62e1c3bb882f0e7e185c2244777889641ec00b85fb0be227ac5dc87788897112c0be907908961b047cd85fd10921b0480f89971a55112e22585f101ce0e2413a444b8c721b0400b85f50bf617f4225877707121e1c36a860f07b21e6e19481d319dd1e1e22581688eef112c0b48639002e17d42fd85fd0daa183c0be83bf10922714194444b8c72005c2fa85fb0bfa112c3c386d50c1e0ca40e987768f0f112c2fe8787109209244af82228f0f05f4225c389014e005c2258a37105d112e2fe85fb0712005c05a844b0d36090405180a9014e005c7de83290046074c7df80fb13e6153a3bbc17d1e8a0efc17d444b8bfa05a42258273071205f44249076889717f40db80a7089641da071c0e31ad51dc621a819e8e8f2814197471396da225226ec713160226a426e8af88e273fa47368afa8d1f0d4c00f45178ac6197a253ce950ff50e2605d85fd0d1e140c2fd80170bea185c19586390d1e17f441786410176005c30b86c50b86183c28b84a707b20e2429d8c648713196c34b8d310eee1e6c55c870907111a3e2fd86c50b86005c2fa8617065618e4417865b13ba19043478f6b03d51b3e1328a108d1f17ec00b85f50c2e0cac32085fd0c72129c1328329179a007421d8851201a3192195c32b0cb61a3c2f884ce8d1f0cac05d80170bf602d42fa86170d1e145e41a85171de11a3e2fd8017065602d4622854d0bf60cac2e186c51f963d9434c85fd0cb627741808b928ce7010405745d1845e10aa195c5c30d8a17ec05d80170bea185c40a86a9101a186c3bc832b0ba2159c12080890e2642cc33945d1817602c42e8826503b63112195c6c5002e185c354861b101a170c34789590be202ec1958bb48d1f186c05d824101121a947c786738e8e31122e5ce5f08ea2fe46bd85b783e630ca2c7cc9d08ea30f22b1c16912860ca225ec3451fbe09aa1c2c8430979091634c80bb032202c41c284a7048a1ffc130804113e50386070851680bb017400a804102e205cc347404f9eee444402790a88a73010407e903d040e02ba28cc43d087618ba278c399145a3db2243c3ed076911662e189d480a30fdc8e3404f80a2013c3c3439d8482046a1bbcf3902d10bc616782d1064e294a176c43d00890a16132881283d70ddc5248efa817b0c045f78d82813f027c17e81eb083e13c204fc3f900f2025e07581b70176039c04b809f033a098c52b882703b6054c0ab8501017a193c599841111bd02f604b809f04c6295c0ed84f703b200240db882701ce067405d843d1f522ccc7a788de813f0bf46228097036e02ec17e8301061e027c06e828517a2201c05e42858a723e7205ec097013e0c3c18080bb05fa163427485fd0a31027e04b82fd01ce163c1004097813e360c30f809704c6067452b80e7036e0bf406e8817017a06dc05d839d1e12064c0aa91f90b9626fc2468248817b039c52b8097033a098c06e81b7017613dc2808b3304923f8c47f9021033e237c1768fc6813f295c04b8263033a02ec1788b3303ba00240db839d02ae039c00b80bd05fa0a1404f8bc708c611644ea85630e2a0ffc221445982ae36d438c81fb12710bc6073809704920bf41318285033a) (ReplayFast.packedGroup 6 0x152c75b8ed711ca417209fc93701520eb429882cb1d1221343ae898d1f4e2e4a01dc5c3138e03fc12085bf01c202ec03c83fd09ea186c7e5839b0076170c36280bb002e2f7c28a82151f562d4473f89da81ff038405d843b00ba2e72070c0e1003a04fc23983ad01fe3d6463240ff827e11cc00b80e1241a184c2e182c90d060eb408e817104ca007417e802105ae0e1413380ff0935099e05d847302e21b1400b809908761264133839116361d74143438588e61b1400b8385087612640fd83918dca3e4c45043858d8a03fc0fd85bf0dc90b5e36283ff0c2a19148dd8fd51e9a18644ed84b5105a22a209fc0e104ca007419380210d8a02ec00b85bf027e17fc31c86411e6e0ffc30a8c6503b2002400980150d0e276c10e921d1ffa07cc2c7413f81c2170c132801d027e13dc4e38b49053729f4632413f81c20b3c2df86c5108a09042e18265003a0c9c01080bb002e3cdc09f8a51222e076414a8ef11d2a24a430e863b106209c430a821c827f3cdc19380e104820b3c42685bf04ca0bf401086c50176026409f907b053605542b58ef1236e2a44421826715be236c58d42678ede099c56c88990d62112a133d0190d6622ac4bd893a827f3cdc07082cf048216fc2e18265003a0c9c01086c5002e201400a81d90cfa04fc1ff8615120e2b1457d8ab506ae317a09fc0170d8a170c01080e104ca0c9c2df82cf100a00540ec867d0482213479b801d0c76132c16b40e18176064419386a5070a0e4424c813f0752170c1fb86410a5218ec21d86c50042005c2df882b13b624dc1338e9501c1099e1d48d410d06210c220826687230e1405d81910d4a007401086c507fe010c5ad85bf02d21ffc44a87151fa90e1636285c3017602c4352801d0042005c221880111da05a405786131e72033402183850c2a190431d882b05b6265c4e8865b0952210c4a0438585fa0e14320863b105610ac4cb866709522b5a1c2c9c7002e0e143228d6f172e2c421c2c2fd058a1dec18dc70908550a160e8893484a3190430a405d8b8a099402e81838c8e2db430f8eda80bb413c02e4121875a11ca02ec38904ca00842e285bf0176110c476805d02420b2c1d6903c824302ec2df85c5004209941c4844300ba0b1c0c1861f0241060e12085c50b86076c0ec8a910a020054038897c824302ec2df85c50042170c13283890886017416385ff11da005c9228283024210e40ca818f00ae203c55189e704a20b0454786f082431754298803b0152279c37884cd20b90176603910d0306076c0ee84390c3e3c2400a8a511f0a20441c8404f81760fcc1f8804f0d9e02c2027c04f07e20fcc367404f8b8a013c05d86a5087611dc0458fa90c4614041ef848b1065013e1f683f1017618140f540239346457a010c0bb0046010401083f10876013c5289117241e2d9409084f4809f008421d83f1004601040b98171074601645b284f50592013c0cd8a4c809f02ec14283a8804302ec3628023009e017418d838502e605c40108c450a5a39942448770804302ec010850303220ea419389888043010400b80a31ca6176c0108328870b11cc011431b8d8a02ec011805d0c460c6c02085c3002e191427a8389059239440b9817100b2200422184350fda1d7c0cc8aa31fbe1a3a02ec0170c36017218dc0171eb20fb47b5848709ee191402ec60900ba2942070c805059d01564d08c6918be10644d540238b861b1405d80171032008c006801b002a064488b80e100aa0fc43048e53188a190418d82cf06671f44194431b87e200545a78e53188a2edc3208017001a1ecc36281070daa182435487f30ab6197c16bc84310c2317a02ac02301c202ec367819080470ccc011843b00aa0eec16b920f16ca0e247d083df0b86206400b8aa309ea1b14311832906363db2199c01700aa008c55183bb05ae206436286090c4619141c48fa107ba3dd41c485c318ca123c18dd2190b721a3a011c2d7017602c40118e5307d63192011c0bb016201541dd82d7004610ec9078b6509ea0e247d083df1ca626ec19440238176157c00b808900461b14054831b0876483c5b284f5071244347d089cb043e0f7c2d0825506521aa41a08b3c8637005c044802301521b145a786090d520f6432284f50cba199c7d0880906523db41ee42d7877601541f88b4f0d8a182440c82d70b862edc354833309361b1400b831b065232a43fd8b3c866719042e180170a7610148f38bb7016a197c195c7c507090b5e2e186c50c461aa405d83f101c2206404c8c450c8e0cac72991e7221a1f4c058851310aa1d5c334816506662e545c9801f16aa1104156918f05ae235c4ef887b13ae1acc5bf46179726110448443bb8c2e038436280550c12188c5a788190b86005c1dd8c45108e191c29d8e530bfe32a41ec84d9888213621ddc5c30d8a015430b8b4f0d3e182440c8099064e190430689c714260b3c1dd86d58636126a34fc0550d8a185c30484f5064e18347ba8c648c2f01541f983f10876483c27a83270f11015602a805f18ca017c02a83f101fe0fc424d43bb802e185c1dd426b84d6317a336c5bf0d51188e2ae84768c131a6430e898688f3357c23c8e288bab1aa432f89968ba71a7c7134579975a37922a6ce27084a33aa299c02b22a9085e10b8706895b1c344ed8809096e120c2564217842e22cc25f88b8888f)) (q (ReplayFast.packedGroup 6 0x3a41db844d1d460a542da42d7809e0ffa15ec5c3001e40ca14ac0451d7237ac0758f3a806f11d42e0403580722afa014c037006a00a2146c6b90d662ca2143c0df069504160828dd884a70a344b2829081f303e4091415b857a358a003c3ef04a6056c1fd80072066388479281f3197109ae15c82bb06f1094e1f7848116d5056e1f7909307de413c00383b109ee3d4c00483dd0902056c2b48253140610640f98f1282b733a4129841d1c2900fe2c584490ab23ce2007c15b007e003c34e85570b1a1484133d0870661056e01f8b0b001e0d641f6852106fe33bc0b4824b15621c647a781b50012099c5cb886c807f00fc5da400f84d6003c2c080ab22360e84246815b0aae0cbc550828682b702ac022800f0b0243fc1d08557105e446c59991e9091a05bc14a832702b61d14261415b896e056c3ea8719059d0a56055800f0b020e842ab83ed223612341949107050f1d1425884c2801f01141768585011e15f413580ab07da3d3c005800f022e0a1c200830b00320ca4883828994da133a143c58504d602ac7a7800f0e320fb41438331065e06f48b98b6721e214f43db42878b0a09ac05580451e9e003c2be8331065e00641cf426b96d20112133c2cf08d2041c86b85e308c216e45ab829480b7016c0ef425f920615bc482424f81ce21c2122cec103e637c210ecd531af616dc3ac8d78806719e4354402d806600b401c8c10810b015c04288c6842b287447083231401067635f86ac814b0bf4052803d033a093c3a48300833b067404b8274832300f434140a59b06029400b830f05fa06740bf816904ea1b0c2d086a90cae064434182210c020bd40e98426832305fc36185a10d5215fc24881d3048a3d120bfd07902fe06f2052cd83061e067417e8215038a005c0db922f037a0644052817d023e0dc210ac30f05fa067400b81b7245e1a0c83c8f95042a0be417b83bf02fa37340524215802e04e43de41918012004c6e6873c827f42bc095c1872119044e25486588197082c13a4087848605bc8704085821e044c47e405d987a3f8465a4057821e04444b94055808a092201dc909144d0086362803b00ba015c5b8808508860214827805d0c76021c00e812b00ae09042df85c304ca00ec01086c5002e14a409f89dd0872066c065832903223a5417d89f700a906460ee871b05c214041a3413f8b86015c0438529004216fc476805d0c760074095808504820994112803b0d8a02ec00b8e5b0996295409f80411ca205cc0b890731256293209fc5af0f8a0d845cc82db07c62cd42f6883f0aa21b2a095c05701ff170c341408580ae170c341843b00ae017404385bf04ca00ec05d80ff14a2394404286c5017606e40cc87c5079103fe21d805d010e16fc01080a301fe24dc207882b09f2007442840ff80ae00ec07f83f708fd03fe02b805d010e09042df85c30076008436280170a5235dc19480ff002a2f9c1e487c505c2129a07fc087014602a405d80170076017402b85c30652164421d82fd04ca2a8c3d9881302e6007c1e4886b0f8a4064144835c80af0174010864100ae2ec400e83fe80af0e2401d8fa121e6017431c86410712021c2df82650076008436280bb002e110c476805701fe3e0c30a826b01522a8c1948c5f0fa20a241a240ff91da20bc31c8017001200540658439132e3dcc199405791da43cc41786390c82090481a81dd00ae076c24a8615002a294421c82e1040e265c25e812b095229cc10e405d810e017427a803b0c3e186c2e1826503b604fc07f41839f5220ca09fc13f07f2319209fc3010bb903fe02e84f50c36021c132861f03b602ec5ce405d94fa021c07f843b00ba097a07fc0870b7e099401d86c501761b84622805d030612641c488151f4224dc0ee801514a22f9c4ed885513ce0f24435828710520c4c2e5408781fe021c05d86a5004204fc7c1844311da02bc021861503223e0c5da82fd0b8601fc18d41918d4a3e0c632413f8d8a021c01d8021027e2ed40708b70827f02ec86f40ff810e008405d8f4d10021e94070c3ff018b149c42840878076021c0108a7d018a12642df80bb0a06170c5db863b0c82064436280171056276c2b185170c1e14bc3fd832a818b00ec2e180870176008453e8bb70886200447683770c761b1400b85630ba9021e53e80bb21be1a9462285bd0b861b1407f8637071202ec86f8c450d4a01fc01d80871cb6277430b408786a6279a01dc0e1017600ec35280210d8a005c78b816901fe03145078087017600ec00b80e11e2e03fc31b8021016205a40628d410bfe1b140c886a5088623b479c86130baa265c0e98bea810f00ec00b80e11e2e021c07f881502d200840628d41087624dc1c485c309b1031600b8f17188a03147c740ff81761a94362871321be311201dc0e10076021e0218a7d185d00ee2e180e1177609942df80210d8a005c4e3803b188a060c02e88510c6e20540438ca90cbe263443089e6810f03fc2df82650d8a038401d8c45030600842e189c700ba214440a8937073617dc5dd813f0026006c04380a31eaa07647eb84b305960a047e1413f8a5603fc2df82650d8a038401d8c45030600842e189c700ba214440a893707360f842fb85131776090411282970c5602ec2d7813f14a2445c2398be503b23f5c165802505020854378801e842b3f640e486f70d9a) (ReplayFast.packedGroup 6 0x344a04dc0eb005e3112047c51900b710f401780590afa161402d86c10c8e1eec30d80171049016e02c808f1a4a02ec2b4805b04c63fac19e8cab0eda1e1456087eb0135016e02c824700b200bc13180bb001e023c692857d0ad2344c2078f5502da25244d889691365016605d858d005e0164360822880b302ec017805b09d203ac0b782d113ce1c640b48665049612ec0fd8059020a43ba02dc0bb0b1a00bc274816f00b6360c51380e7010d016e4c282b120f601ea017c0d900b605bc017823105e20c2c67f81a9046200bc07280d900b605bc178830b19fe10f47aa81170e323dfc17e81a501760334373854509f90c2e81b833085e3039406c81cf8cb6133a02dc0bb04623da407280d902de0ca41978019039e197432d80ed00b633ba0e7c0d9005e40da0d4c0bb03510396075802f046203640b4824b097602ec274816f01ca1c640e7818b050f3fbc0fd41cf800205a40db80bb06620cbc00c811f19de07441b840e581b200bc118816f017603940d4cb6710150396075802f046203640b4824b0976030405d84e902de41ec0db86c105e2062c19485f320b21a7423640d9846202ec2c6402f817600bc0b781a901ae19dc1a481c501d602ec21e800f1ed221b4175828707fe03640e78f8701ca0f7c24583ae839f0a1c0b781cf059225120e7c0bb035219dc2d8882f17e903960e780e4850f06a433b80bb0b6220bc4368b77093906a629180bb002e06a41189185136e215c3014231817600be007802e835302ec007837a81ef35340f881ef1849012e0258d4881b703ec39140cf8db6387a066c8eb14521d4c50540af8aa20d3a018d0c50061028645e876e81130c842a286c9072e1a34316405980b2133426d80bb138210f44d68595133a233469280e7049215a48f54059899e15ac2669136807f165c38787851f7600fc8a24003a2761fc2000c0e702e605c4143800300b200040448330800300043394089875a319202cc0cd000605cc0b8828700420164224800100820ffc80f80af1e9a303c176838880b30004001801702e205cc02085db00b21e5c3c58a4d20e603dc21a921b07be47948718328800300040b987f502e20a1c0018089009e214427b8bab18c9022605080a304e9000605180a1011205cc0b8828700060594020879716160002066c02108990006384887f197e315463d8c7300023242001c3d9000602ae010849c80070f6424e80e702e205cc3d78641000602ac53e852901461a0c32180410f2e0f6400b849b0352176c02c9073149a0334825875d0462033c18587b11f85033600b83c7086e3ee4066855b076e036a0d4c3d90c82000c0558a7d0a52028c31d864300821e5c00b844906ee04741d687c303521b9421788a083533ee40d48ef10ba90dde055817102e61ebc22480a300061904341864300821e5c8398a4d17ce24ac06680db04820dda06dc71b074502ae1ec80410a0602bc1d4832717f5000e1ec85c3093a190c320863b0aaa2d2c84c80ab002e05c4020816f07363da400180db22e62f4467743d9802e01041ed85370912022c1ec8f3908860f741ed43d987b205a21eec49913c10f6e1ec817101b60ea21ecc3db014e11343c883d907b701043cb849906620474103847087b3008419883ad093d0eee4aa8248876f228442a43a3854a26821d0cb350bda0ab4441439f86ce0d9445d435b863e260a108c211211d05361ad814c87370e842c64395863e2a7a146c6bd0519003e1fb800e833707141104039807214ca0a8c57d02a106360cd818c87230b245e143898a9e09d2049c19501250e167b0840a834f0c540d3437985fa2c521bbc01709cd0b6614b82d886c322343a0418d831a12120dac84303690d761ae8d8f08ce368a1aec47523210d1609e893e862f367444342ed81520eb40b98a4c84ff431c13f8bb5057b0fdc251427f8c92049c1fd91c722f23d4c004827f0d820ac416883c884ff1eec3898c44824f471c32540f38e860af206fc0df085101ce5ea8f0d12060c5c4a6403f83fe4972018c96f1c6a383a017c4b9015500b64c9802b84160922013cb510b32278a00ac0310056009c0178015005a3d646754031805e00540168f59002a308c013c015005a009c01880f3002a00bc8bc802d805a09fc627802719c5005600a802581d639fa00ac1270eb2007432580150bde00ba00ac0eb002e009400a8e7f0f8500562ff80eb002e17dc01f801d0b463bc42868015087215941248261068900fe0758025234d00560758015003a3e641fe843b23f618ba00ac02f01d6049c00a80730f520fcc21d82ed06fe00fc1374127805e00940934345868a01e2108c07b007a4432017cf330422431c6678ce3005e355a1acc5a10b3a167c6498ff886971264198423187b612641ef422996da19fa043c227010e08c2113c229044d0d1e07687cc83871b042968609038631da0a6c14d214d0d16075843b04dd0cce2e183948657020473a82b3053a375218dc50b09fe162a019c67700650c2e415849c85ef06340cd8f451465021603d821d010a269a113cd0f19fa089c66f429580f62a2c10e41c18b1a187c436874881d31a4c34c86a1217e1fea03bd23f190a3e3402980770bba03a47518295038219947cb4295a47e321414a88351f190a5691f8c8501d60bdc2e1829485ef48fc64280e9076e345214ad23f190a)))) (q (q (q (ReplayFast.packedGroup 6 0x19ea048c009006603ac8e3833122f20242093c0e7017608e40e180bb0492098c15b8fc712a5030e251800901d645e40038a7d0886030c19480ed024e43ac049882b0f9a2e1c0ee82e718bd049e00480eb238e030c19491790066049c0f0872705c231a20f0c00914fa471c8bc80c301d60ca409384250066304c0258aab05c207cc28f412780660f2433d865b1fee1322061c00922f229f4019915102fa00c2004c0eb0012030c093828b0935049e62282630c9d030e093807722f2471c52c400981d62ed424d80070886030c0f08f390b563d4c1d88009001613dc27c841101d63114076825503be3dec1cc84ab1005078614591c70176128c7a983b10f76002400584f709f2087c0f08cee8517471c003844301863dec09e8399020e178c25184630f7610e42558346850f2bc413ec23717b909c641d806d0ce9084e03c88b103ea26f20e1c2710199030610980e7050e084c875828b02d2030405d843d04fa05bc7b4858d04c2017c0e184a28517084c1fa83f1072205a4125849b0976120400381fa850f0fc4221421387e2084c0008443006609f621680071a55084e1f884a3155a126c1fa82750042170c63b83b5188a1f04695408f811e084c14941a7834e01da138c6e70856106c50491470af61b9a137ccf31c7a108c71b423d87c23cfc33883e480f31eb40758e331ace38cc689855900f201141fe843b06fe162a07bc0f71a2d08ee82d8a6a839300e40e44229874a0c5a0ffc0011e69069e0d38971117e0c244b641a78316231417f88c083170c54181897e830b28f466f416d9296019c45c414f9f92043c08889788287039c601413b98aa32fc8c38c22826f0c0403b41318a362f8a01bc037043900a60148d56821702e435140fd858a173206cd0790f29032e416874f01fa09c2059cb2f065d00be11f88ab15b202cc065803d0d8200bc53b893b04520c9c2768a9a805f00bc55d80d91626053c32a80b3019605b41f0803d02ca08fc56c86bd115606c41a890270e5a1c8419d82771276029413a8067037e17c400e851d04f90366065818b0165032e0178abb15b222ac58d83870e6a1b7449d80d901962b64455802f15762c6c1c3872d0e42194c50c80b3036208fc8728277021604c42f382cf00020b32098c56f0619042e0178abb1636286456c88ab070e1cb439090e504ee032c39886e9016605f4085893b1e8a1cac54d8a5d025e050a065c93b01962b64455823f02160d6a065ca7715b222ac0178abb1636286411f83870e5a1c8439a86dd0ca6020406582ab21ca03660c2908c819715bc1c940b3847e22ac56c89b1016629dc49d810d06b502ce4d88b3713621b042fe9007016500be4558ad9047e032c0178131136204dc58d865d16e6011406c8a1e826f137c4d84131805e24ec4558ad9047e04dc58d813b06da287c91d856f0d7a1cc439687330e3e3e8c3c281310d5e436c8a28fdf0ede2c1434682770502310454d81cb05bd04ee49d802f026e2c6c4558ad9036208fc81387330f0a04ec26386af0ade2c4c3b78b530cce3aac2c68a5d1d3104ee4558137163600cc00e80670ade325209bc03d0d82197433f413183fe082c7dd876e805f09cc49d8ad9005e04dc098823f109622aa09bc93b01962c3c0d384991c2d00be11f8ad90d7a22ac49d8a77062a2f2c397870b019600bc5878499027607fc1058a1f06ca069c09b86c11f66027411e413b819600bc58784991276069c39d8137078a064c09d86211839069e11f8ad90d7a22ac58280b9235500be49d8a9b025e08fc56c86bd115629dc18a8bcb0e661e14397877d0e161cc438f909f005e26c403381a6805f09dc53b90bb163600bc2638b1316a62f240ff8a1f0d1615c4154823a81972be411f8ad90d7a22ac0d8838110821dbc58280cb03960e5449d4247893601da11fc93d11c62b6a118c1af0de506d6124826e83530b0c4fb41a58c861b1a019c5c300662d2a02bc00100f500ce00780bb15ee02ec0078057065e00740d48033034a0bf469281b5094628920dac961226e27bc20d8962834b05bc05d91830b19015e05d81a500ae115c05d81a500ae05bc6778033064e06a405d8169049612ec7b486910d32005c0ef881d0b3214941678a971085015e2c4882e806702ec0b781a519de0ca417480570066293a02bc0bb02de0694677832905d20cc44648231001e02ec0b781a519de0ca417081a9147202043e281690f360cc41258017003a20ac2ab88230a4a06d48f38b3511fa015c25d4231835201ea0eec6270cba07320d4c1b7017605bc00781a519de05a4060824b003a16342748f69038a2eac0cf815701ce05f46d282870975069600790eb088505b622680ff807a03fa065c0cb1881057e275806d00d62192022c00f0089049663788c4822f02a4051893481cb22b44328323113103665af87330f0a1cbc38587350dba0dac2b9823f1c3e07cc2d9409b8012004c0e8873c811f141c145822280b7003c3024059833e04040af402f905229da007c02f0176003c5b480590b1a21b417581c50c6e127424183af099d016600780bb005e2da421e89d50cf2071433b801700b21edc02d81250511016e3fe80bb0c4a0f2c326881b0032443a02cc00f017600bc5b489d50cf210f456988a2801f02ec007802f00b2026c04780bb00b62ccc13181dd0026045c1238031012e) (ReplayFast.packedGroup 6 0x1d4340865d177e093203ac00f02a5004600c80111b06030a008c011001e454a023c3010d423c2429a8378802300442fa86c1000617c400780190012039c06e80ed00ea1aa432d865d137e011c1808f7b244610f44618d2a808f011c048d019012101d630f8637026d004600786828007003c0088683000500460088003003202ec03a803d1a4a025c26684d5047e12ec45d89750ae6165c36b4097800601d401e801900f600440438097010101d603a800f0032002407383311c65025e1cf897680eb000c00c80a500ea0c72048c07b043a021e0a7821880e7128403b4011800601cc07381b700222824007801900121e346958fcf19b501ce00c807b002229944918ad9022208b404040118022012e26689208023006400884cd14c50046007804b0022000c3608019001e01ec545868103ba0202025c0030322004602580030176021c5778bb30ed61d940088ae700e6267c268823e80e702ec0db8b5d02ae0374227819f08fa04f457140118176021c5778bb30ed61e7400c8073009600440488ae3028a08fa048c0bb012203740db801900e6003c09e88070662070a048c0bb097e267a043c1af0022000c00c809100320cc40434091814a01d626a81e8809700440d780190176012c196830500ea021e655876d0f0a003c00480eb0ae632242d981ed01ce050c13787c9044d01d657780751529012e00c83290006012c052830303161344549404b8006003c00c81910529004605d80cd0d7600444f28303025e3d448764011802205a2023d09b007a0a52008c019121202ec066801113fe011c2c985470461011e00889ff017603340d78cab0ed21c843b58701008e1aec0018cf51262196c32e854703fa2e0450389ed054e0ae475a4011808e187c00186c1001e10f40088a5b02a500463fc869b0b4a16a40084047817603340d7801911b2283420d89ff087a2c645004003801e0024001804701ce38ca023c019008e012c534831f1209011e001800f008e021c048857506e63a62048c087008e000c007800901d602ec048885301ce050c68c8227047a3d9c21e8acc8123021c02380bb012233345934091808e0d940438003001e15cc74c40879b2e012e00c84d31b61011e00c8909017603340238003001e00240758c8901ce41bc0f98184800702ec00180cd05fa003c00480eb01ce021c048844304fa012c2168a990f5502461f0804b810e039c0078009009609f2043c00301ce02ec066800f001203ac2a38af10097012c00c83290c3e000c17e895b01da02ec066800f00b2190432189670f5610ac2b7843d1186103c3d3884905c61c9a02cc0e7001e0452001c0190652012c02c80e7001e0024075861f00060b9c3f8877b0465000e00780bb00060bea02cc0ed01ba003c00c8329129e336a025c0190661011e2b787aa801f012c019804702de003c00c800901d602ec246858d2122098c3258b6d0936016404385090ea20d32043c30105b2220c85a4059806602ec025858d01d6059a025c0e70066011c007801901761b04221804b063607047b480590c96425c0e281a7042205aa02cc00f006602ec2d388ae80971b04019857d0b0a005c5ec85a71461011e007803303790066075809700960064019800f16622ed200cc04b01820064126809701ae002407382631f8e34aa00cc04b0182025c06b82fd0bfa02446928019087a2cc4093401981ce030404b804b0bfa0cbc060808701d6002402384430096005c04b80d70bf217f400c80dd01da05a402c849d11960ffc5d291e50989016659e813d09e2074402c40c181ce025c02580eb03c22ed4598843d03023d9c2fe87f10181060604b804b0bfa03ac0f08bb5093a02ec00481d51e5e0c3c0c0844083c3025c0258b69166210f41268f6702a5075600480e71a25021e02580eb05922ed4043809700960b240488599058e17f4075849d1ef615b2043c09700960b2416385fd012203ac5da849d08e63dec060830f010d070e00480e702863f3c113404b812e012c0198682830344ec5f840c1817600240668f2f0181012e0258181037b128c5b44181812e003c341417b8b0a44ca0a9c00901ce34aa025c04b012f00c4048c0970122030e07380c2818306043734091964202440608e9c812303040488169049612ec0db80090592047c000817b06e21d3c0ab81d103aa1b44596832e818302ec04880eb000205a412584bb0592047c08e8017006606dc00485290182096c341837103f606940ea84ac8183024407580010182047c0db8408822b002422240a792220d5c08a4091814e02440be40c3801201e2048c0910486029c0db826300123f445df8d2a812302440758009014e2c941dd80c30946126c877815702a6005c0758b9f142e059e8e18c448187002405383bb16d1024600780eb014e098c00480bb0122059c5df82868123039c0db8fd0809717f40de8846802b1f6c167400981ce00241fb800f01d6005201dc1dd0d01005671d84250a9a012c0f98c228013471c00480c301223f547a680eb0386099c194862b00660bf42218c6505c2039c00a803b044a470c0f08dc72169078607580bb07ce114c4e1825f00da315465e8c7b0a8e13942668a808077039c05d913b1b8e341c01d41c3801203ac04880c3006602ec14b832701ce070c632864f04aa092c1318e3b04e204ea0e1cfd50066)) (q (ReplayFast.packedGroup 6 0x62e00190a08313000c3524185800621f20c0c00310d105de001887882df005c3ad416b802e21ca0b3c00310790596001885c82bb000c81e4157800621fa0a9c0030621053e00b865e8297000c5284145802e1a1a0a1c0031fe502d600b80b4826f005c2c84133800606e2098c00310c904be0018884824f000c44541258006224a08cc003116d044600188a68203000c45a40ff80062272077c00310cd03b6001887681b3000c43140d58006226a069c003113d03160018448807700ec0e640bb80fa027c0f980dc81633c640f98cb2813b288c8e782c080fb0274645807d01e6325203ec07d084a306204ec07d1832279c0198423192901f603e809d0162360c63f40b1813a0cc203ec29700f902764f38017189a317c03e829700ae020415f82a7192e31e431f86390bb20b843cc828f0c150216001827480fb31344f38c5f0162092c12a8c6d013a00cc64a807d010a306204ec033013a3252058c033192a000c55980b11832107464780bb0b8a16fc354803302d2025604a8248817700cc06081b4816300cc64a8085013b107c6454095812a3f1a042ca7d1921013e0338084803f170c21f80d90cb63e1400f804f012e02945da8a7d1725013e05d8a510fee170c04e804f0d0602c453e80c48163170c05d8a51013a013c0588265003e10fc32d8c4505ae076453f80aa813b170c05d8a5101620994010801f0d0643cc7c18c451ca6076400288830c2a2cc46c1407380420cba00fc5c3003e073c21f401f80420cc400e85c30d0602ec00b80d907160a5c8a98073037e144c1328225000227cc918819b02ca008417e843f0cb63e1483c80990cd60cbc20682fb0396394c0eb8439154603bc5ca8b55003e00e40e486fd0df61b8c394811906fa133404e8a4301aa23d40c486b91495027605d84c1227901ce2e18683087e197406c89cb0176066c010801702d20cc41978fbf071500160698005158e01cc052809c81a701cc0028003112e2b1c076891d00ce021456580ff013b134c566408586be2eca039c003000a265444b891d00ce387c002891d132a2b1c00188970db21b6c374876d09ae2ecc5668acb19fe0c6452f40058006049403982fd013a0014452892d1352019c04286db0e660e3c1cb83670df20c9c537409d824a000c452892d00ce0cdc03982fd01a60cc453780ff1602490404e868481a7049400188a5125a019c19b807305fa0c9c57f87930ec6027639a80b70dba2904069809d022101ce09280730c561ae42828003114a0cdc4968bcb00ce04048d5411184ca2852042ce1f135101ce0928003114a04940d8807315fe24b407f831f00ce2c0492086b3022101ce0928aff00e604940428a6f108e1372042c2970e220212039c61f0a0a18a40394125a032049417e850501fe187c423859b109e408a092c1250a0a4062092c0030d7e049430f901905fa03d427a902309360d5c59f831f1229049645381b11266291c0338115a35604461cb8101830e4112076c1ab123903ae07680eb15f903b6497831f159103ae80c8ac881cf000c226408d811a419c777882a81bb37dc06e8a7d19c103763a184251bf5027e06e809f1d2e00cc4e740dd9db2348c04f8e9700663b7c53e841f1d99035e00090a0813f027c4ec40c184aa09ca04fc7591db1025e07380c1012e16fc2e28d8306023f2c406409781ba035c04f80eb1456282435c80bb00c6255c46a843b012d03ae06e80d7013e02ec075895710be0392075c95707fa10ec06e80d7013e018c03b80a5042a28bc3a640dd81ba039e4ab80e587fa01da06ec0a501ae02ec2068063067a067427784cd0eda039436d923881af027c4ab802107fa13d430f87b5040201da061cf2f00ed027e04f80bb0b8617bc13288350fbe0b2c81a90fb04921404140822280a7014c3628a0e81830ff44ab409f92ae0ff42e1809f00ed02f61248168812f282444090e71435023e3308124801f1b4c00786fb09e60f0a01fc099007d01d6184813280b30cac14c821d05720a8c6e9401b990e21bc3f782088033006c00587ff041a09d2008c00304e5003e11a866f0261002623c8e048007004402c80bb011e0694001826301da037400c807502020024221834b0bad002602c80ed002202ec04781a501ba01d41b080e7001e00242178d2a80eb000c00c808f0652004402c80bb034a098c07680dd00ea10f424d8399080610cc0cc407581ce003c0048d2b0886035c02c808f003203b40738967018205dc03a408f81ae0164001826301da0374073800f003200240618301102e187c04b843d093208ec075863d011e47e405e84611a5627c408840bd81ae000c00c80c30602098c02c80eb0c7a002404b823b087a039c00780bd0296064c0c681119a022124421408f81d61a440048059012e10f4001801901860c0413180e7001e023c05e814b02ba064c0c68d00811f000c0758f3d01ae016431e8695012e0fc400c80c30602187c74380ed01ba205c131800f001214a4126808f104214f2075c09701ae10f4001801901860c0430f80ed01ba205c1318011001e02ec3238b7b1f42443478485ad101a0d0412640978012039c0078d2b0032030c22180e7001e0024075842d012d035e073800f003200241988d831c6503364c98080818310f4207409787d203d203ac0310023006400883310006098c3608003001e) (ReplayFast.packedGroup 6 0xd4130400f801e0084014802305ae170c19780050c2a3014039842d018207cc91e40739cca3192011c021001e0cbc039843b0052170c01182e900fe2e5404580ab082602c2055c96b03e63bfa045c237083e1064552407f926e0242011c0290b8631a403f8023046e07cc0f38c63082a318203fc5c5001e01cc010832f08763e7c2ae8629015501ce01084a2805329f46328029001e00040108bb116cd00a60078073001e0a6c17381330159007e03e81f3013d003e010800f188a00a40c4807f087617142e180af003e03cc045824f1f3e01042ae82ef00b208bc1658200803f007c04c8181067a0674085891e815f003c0148189087631142e28839126e0c3c045cbb501e629f42e1857903e604ba014c00f176a29f462285c302d2095401485051e5e08ac0078bb514fa31140b482550b861f042208f2e8053003c622816904aa170c0798029045e06c2014c5c30ba1003e5da8a7d001e099400f80990052141421d8181067a06740da810b038a02dc51d4029801e311472985ed03de07c464f83ab1689003e0868c451ca609941208225003e170c5c988830052003c3b38a9d03b63e7c21d8004801f252400740298116070c0c5818308620bb2007c02901e6170c2d782b1027a003c6f88ba11bca37146f1866f015d003e2d7813f1d52003c749413f90b6413209ecea71bde0f9482640b99822107462940b7817202dc5228a430f8e23ca097c237032e07bc75f40df810a2d4c0084097812e037a082c0f301cb03947cc40f3820a320409780f3191104be0978425182d04be0828c81021b29f403b4105883e0124644410383e63912070ccaf1846107465f405d81c201742698a6481c329ec47d8a65038e04ba066c5430d6a03343c787a3236241b2066c6df0dde04fa050c0cd14c210ec05040cd94ca038401688fb025e019c53288fb14f62ecc3b686db025e06ac73b40a194be2994050812f11f60b743b686db0b0e028409788fb019a0b743b586e9030e42bc05280e189a629a2066c4d512e1028635b86b114f601760168a68807b408c017402d8142002e00581410189002e00581410bfa00f401680e68017012436086810092050409e85f50bf61b0432e805d001603847b58085019a17ec7b580490fc604f463240e1816a19741e3810501c202143f180cc8017002c38a405d9f9617ec05a865b021a050409e81030bfa00f4360813300220ca43f4805b00b905062e1803d0d82073c340413d8eb200742fe80490bea17ec83c8a34821b17f401e807a8207040c36080490d01040e2fe810314ee17f4081803d12ea196c25f8a74820719742fe803d020605044cc4103807a196c6ae803d02061c843968d2506260e3a081c5fd007a040c32e85fd007a043403d81dc821b17f401e85fb016a196c32e86510d321b040a0810d05fa1ce2086c07b01020434235813d028a2604486410d922e04344c5414584ee0a747bd82f5048e075c0168a0e82072b644d8807b020624ea0a0c35106ce262a09ec14d04f226ba08dc0a9164904660648344819b19dc83b40a180921a0a034c0690fc902462e2866c80b7074c00840498b86016c07340178b52005a023c0dd1be500ee30e8144805b18f432083f1005a00ec023860b00921f4a023c5f502de0c040488294807700b431b863d0c82126401d85f5002210ec20b8a5b051100ee03d860b0dfe00ec3e98047043900b603d863d0c820fdc24c84fb0a4617ec016803b01020334136816108ba00da01dc165010e2a2c05083390eda408c80c86db055e0f040a081ba805b064c1fb84990232021c0168265004200ec68e402d951605944678cab20460e0c3b681cd005a0abc36d8099248e06ea08cc0cd023200ec040411984163c1c26140379fb200dc0f8835c822324cc03381108113096c0084039811217f401c849c820b454c0e04089803a2ec400f80e7018a0f5401981ea8073007c042811b032a0b142fc8601059200cc10780a90146090401c8b5d021202241e983d71f5602d477b91530acd02260bf84968073046c05180a9003e065401985fd0bf2180416485e701320bf408289f322a641e40bc81a100220cbc0d381d303a202d40db81bd0d56171c80c80390112050c2c18118807308fc2608b1e806b281441c4029806a00e4014411b832a046c0ea8bf7058a17f42fc8601003e00441088b3d027a04cc12c81d30fea059c77b816304120542108c1950bfa0cba104c407018907560ca82c5041106560ea801f006608240cd85d917ee046c14882411fa606541709153034d082632e834921760e720eac01f03aa00420eeca8b1332020202ec05d243a07cc0f28a8483ab0ca40ea8bf70e2e04f44488bc30926372c0ee41d5806600f40ea8890818308dc7944017802e1502001c0030181035e00180d680df000c037401b8006006a00cc0030031042600b81088217000c085416d800605b2100c003167107f6001822883f7000c8ed41e980060c5a017c003005d009e00b802683c3000c10b41dd802e086a0cdc0030335075600182208393005c5514055800601520e2c0030895070e00185388383005c34b41bd802e28820afc00302bd012600180488373005c30940ad800602b20dbc017084d06d600186a28363000c3c141a780060e220ccc003079d064e001840c809b000c0264191802e3b420c6c00311d1))) (q (q (ReplayFast.packedGroup 6 0xad407a808c81573e6402e83910946002c02583a101be0da44f340a58d4e004204bc0df06d2012a046c68301e6154c441811081173f0c0ef408387e2014a036c11501b101ae035806d010502161f0805280ff12bc72f407980960284056920313210196120803f9882008a013c33100e6042c1d68b66803705545a991b6802b006c0138015030214142a38f9923f9009e251801b80960c4c02e80e71e5e0c3c00d811d023e009c0b880a302e6072409b80c9033d009e03c804b0626017400d811f01ce3cbc0228b45061e00fc17e8f451cf6377c7ee80110fc6092417982f904ae1f5c34c80cb004e0194058407980960c4c02e803f0939006e025831300ba00fc24e807900960c4c02e80e71e5e01145a280a5007e0bf4168805917621184790831f003501e60738f2f00220bf402287e30a7d00fe17e80e71e5e0054187818100f20ff419e91a90eda1b6c18782fd1ef60a0c5f880e71e5e060400a8049009600fc08581c9023223da03ccf7b05062fc40248b570bd60f340e487e280ef082c6df404b809600b4435404f826a04e40e48e588097012c06a804f0356248a027c04b15b22bac07380d5009e01fc1f080791246019c1d3832500ee041457083c5003a01f404287a10dda1b740958148810b248c06a8067025a0c941d38cf7012e151431886330bd218441be8725077a329a03cc04b1246012c56c8aeb01aa019c0878147019e1baa025c04f0d76012c0d78cab0ed61db43ce878501d6151419291a480ef03544918cf715a1013e0428079011a06cc055804f00ed01fe045808d00f2031404280ab00fe01da045cf990166022c0698acb00d602fa045c08b01aa0cf456380cd1245022e04b81931f3202cc27786f30ed61a343ce88f10a0a022c05f4115a3120162086cb6705a1042e3f1801082030b3414f805c81df0acc04040598596016402e40d985620b4402e408381de1334098405d80ba00b41e4405d94f6266c266805d05fa040202ec1270106017435e890100ce0362080c05d1202049c2288067020903fe2128bc081d72bac2668adc81cf0894039409180ce0242064c0c9002103861258010807f00fc5b140df9602291c80c8acc81b306b408a40c787720302002c00501bd0226002808880b7001402d403d800a00f2001c0050005031600280ea8033001400c40c3800a0692060c005047d00be002802e817b001414640bb800a233a05cc005034502de00281a6816b00140cc40b3800a1522058c005031902be0028634815b00141ba40ab800a2f4a050c005131d025e002903e812b00143634093800a251a048c0050201023600280fe810b00145774083800a2a0203cc00515d101de0028924802300140084073800a0212034c1bf03f5014e00280e6805302d42b38ef680470014062401b800a3fac2b7922d12a100560028fea80270a84344400f88b6120c408400784a20b6a002c5c3000e003c0028d2a800f001c2e18005218e008c03980c0800f0af4034800707ee01a43ac85c3001e00141434007802a01a4009863b01223e643208005001e170c00d82870b7e110c002800f0b8645e40298007059e05a421c8249018e0d04833401b802618ec04885bf08861904002800f0b860ca40f481fd22f2014c00387c502d210e41718249031e0d0404640158886001436285bf00d2170c0078f990b9e001c21c80c7031e004c049805302d200a48bc863b01221904016824900fa05d4833826b0b72005400d80a080d3170c00280c100d201e47cc807680f3170c00280c1001e34b403483f900ef07cc011407383e601a600785c30ba5004e002800f0b86004c60185c500d20fdc37a4069802601da029c00507ee001c79c84428027004c00285c300a608dc0f78e2a80a707d4009c013000a003c2e187e70053003c2e180b918b1008e00785c301c1004e7cc83fd07f2001400785c31a590016002827f004610ec7cc80130052003c2e183e8805300140078079004610ec0414013885a008a002c02308763e6403480530046167c039882b0c7600a41328005064e1b1400785c303b2004c4cb82490cce1efa034c023087600a41328f9918ca2acc039802904ca1b14011859f001e170c04a86a8805301cc002832700460bf421d802908560614016879f0f5601a4504877513d100160148023087601cc04b832905fa00140ab8185005a1e7c51387ab00d228249208369030e138204bc0230b3e01cc362800f0b8609941948095101901ce011807308763e641978331094631941708d8a811701ac03680d880ff23745de4073804610ec2168f99065e0014059861480a7003c2e189b48047003c7b385c3049201fc011801d0052110c17e82971ece003c2e1879f030a019c0b4824b02760fdc4de40238886192401180730052110c1fe808b00a6030a045c00f0665020e002890a80ff110c04183fd00fe01dc01480231211020e7b3800f0b86092404180291211020e03f800f176a0fdc03c407f9ece01fc04185a113f61584048869320d20cc2041cf67001e170c05e407f80460d647b3800f0b8605a400e833106521b1430f83850bca296c1a980bb1a39008e7b3802280e7003c2e18212806b11bc0414029801e170c3f88f67087608947e780650cce1f240488029006a3e6463240358c76128a014cf991889008e6b9800f801e025c00e800e8043) (ReplayFast.packedGroup 6 0x27e400382fd0396012c0088009032602bc398870103f20cbc02d825902ce01cc02e87e314fa096c0018b67000a460c01489c91fb240640634005800e0bf40e5804b032602bc398870103f207dc19782e105a604cc004801100e61f8c53e809904b6096406183610032004c00290cf1fb2031a00cc007008e02046ea80191bea129401a4021859e1184236401f8932004409980c30096096412d83f70e8211b401e40198a1e019c0f0400980e60074015800918c9004e009804a8013004412c8009049201040008133146500260158008802701340bb85830141002e003804d015a315a004c00700ba00240058019003e31540038011064e0b1412480390026028c010860d22be44a462084150cc62162010c007180a0ffc06281110ade389a00fc00700ba0024162800b0022092c00c8225065e0b4c00f8c59189230ac62380f1066a1544102870504f5007e162824900720cbc00880130236028c027803f000e025400880c9172e1d1c0848b950952265a009c007009a0d0c5ca400b8012149c17240098026001c02e800b00220024167815f07fe3eb401f4019800e37da005c05d0016004e0038c5480170924005802d12ba01a408680188017001c008824900860374167800b00263f5485f802301623102009c10d18c9002e5f2804d1ab216ec7ea832e800f01240098007001601fc03e8033013d004e039805d003e001c0318c450242018c0038013203e084a00fc00700160162009c00700160402003c07300c6004c02e8007003e0144634802114fa00ea028c00b0c820b3c0168327021602241d6804101ae0574415814b1eae0644101808a803f001c009801f004229f40318c690077107c06a40218136014402e800b1eb20b3a00fc00700260174001824914fa002c031801f0002046c1678039014600040058011019202240b5825903922e5c24e8095071a277405a401f803e004c02e800304920bf400580bd0072012c692806b00f2472426140078026017402b80b300420214025802d00220c9c12082fd0016018c0e5860d00e2000408d80a31fbe0b3c01d85e7000e007c1ff80c501be0d5c5448915024a01d455b40718096018c0a58d2503be406c280801f0c2a031406f809d05820dbc3e58f8500ee2692010c08500c6015c00980b300e2000402e800b059e00e412080a30236004404480c902d609645cb8109012a008408981ea80e3015c009805d0166007c05e803904820bf454e80cb00e207aa065c04b1a4a01e403540bd80ba002c23982ce816702cc02bc01300ae017405e800b00022ec416740c9a2ca004205ec04300ba002c0a58bb1019e0b3a02bc24900c600ae0018c64802700ac00f8013203e0a5c02b80b380221f8c04dc0d500c631a42118c128057002c01581f31ae100ce0f7803280ff018c0f881f301e500a62fc817b005101f6031807d055a03ca019c2a11cf100ae005806300fa0ae41508c308027002c15d8012801700ac2ec8033001500ae019802b01b600cc02e826b003d002e0158e8100162a0a019c07f058a0b0c0198073002200ac53e808516ce3f5404d902901632e1479b409b80223eb40a98f39004502160318c6480ff00cc01580731762018c0158c4500860cfc06c4037809a00da019c07300c601fc019810b136901fe008802b00fe018c62286a70fc601546d2407f802200ac16880630d4e01548e3406b817a0e5a01bc07d11ce03ca015c0e700e601ac0158036803f018c00f402b80ba00cc008806306520b8462f82b906c601fc07d83bf03fe00aa03fc063016501ae039803700c60b0c035801100960b14197808508da01fa042c10704d22d4c88e407f85fa02da035c037052e0b0c16282e101aa021416a904c806f01cc0088037013603ec024806b077e082c12480b11e6901ae02e804b00c60c4c07989e70576091201bc0eb01d20b1c14b801100c6032c353884d00d6213403f8037209901ae03180d10c1a01fc03583e3110607c40648fa68197004403180d103a203a403f86a705060b1c14b80e301de032c0e48459049103be03180110d4e03444f3808503a6096c12c82810bb20b1c0778045026600c4401817b0052272401b40ef96620b02075c063176903a6168806300fe0344223842101ed038e042904c81ab03540f2810281ab018c8b440b3816607cc4e6409b80c6017404d821d0572279a069c49d078a101c557407f80c601fa067c0f9241a06e2066c04f08f5032e168819b00b103063f18454816f03048d7802e81370ab407740639f320fe43ac80490136018c5ed81f1016d026e04d8063016f0074082409b9f32078c0f883fd106a393a00bc2fd0096004405b8321063e0c1c35080170136243a03ac30900ea1c7493540c988de32da05fc05d0766003406c40b39ac235a40f28c3e815740640b6401980320042041c0110fc601ca006c0830019025e07f8aa71c1102360cd87ce801b01ec00680730022025c04680c300020e4402283fd00ba09243f18257041606a4152400d8022023404b807b07fa02cc30386371f4221245f380ab001a038c5c440ab80e60ff405540b380ba023403983fd00f60a7c07d80aa816309040e4825301d2026a055c6a7188a081c02a409780e6025c2f8807a812f00b4198408d80f645e47cc805d01560234019800111121a0c04b8d1c811b3e6402480ab00ba)) (q (ReplayFast.packedGroup 5 0x240168007000a0da40558104800f011400080590012001c24c8461188a042c53e8089002a279c025802d0062028c0548029016a004400e80a720322862003c0450002279c0258009005a3f2c003800f06d20d9c48d801f11a5003e022800101b2311408589e700960024016801910a2183402f802b004200da004c0450002002400785f110ea00ca007c04500120004007800501c9003e02280090002089402580e1000a279c052835101e6004c00b836706d2003c2888551040a1c0c3c085770a8a03b403388d08013002402e400b80160172008c01b002100d6060801080670a5c05f402f819a0172015c11700b900a6008828500b9009e0ac805c80470a5c0944007800e1192010d24500b9007e8148010803b001c7ec40198bfe017200bc0071bd9005612c80108027001c6f7400f800e3712006c20b00210026000804b002200240728015011e002c12a820b08aa0d54489400b804a0ff400880551b4e20d43fb825d002d0026008804b00021a9c00580150011002e0008193009603cc05790190286138c04880928013023c187831f064227641aa892723062462002c31300950006029801d0016001414b8001001e009c004800114fa14a4002800f052e00340098499000e0bf43e2802d08c220dc0178c5f203202e400f401387e20cb424e802313720064120875502d1002600480050002002c00983f1052e34ac011842f0042009e320808d13a5008600382970a5200644b38ef110563bdc2f0809680330cb43e7849d01a637fc1e88ef68027001c1f88005052e003417e80890696012c008832917860cc44159019128614a40a785df106e00ba004c3f700033194005801300020022009c08318c9002e0098005052e003400582fd0032001c6158d4f03da358200fc00702b638ba00cc08702ca02ec1c18a8a80273194005c0050016003e14b832905c22f0c14b800d0f89002e002829700f6002600282970b922ae2002c0090eb2014c039801100120174002800b00ca09243b9820d02fa047c0dc82f700c1002e0028c5f002201cc02582fd001600b42618b5320ba02841c181768017001c02e800518d2003c0048a7d22be317c20a8859001601cc120832f05020d0a007c011001201740028c5f00e60924105800b801603f4341400580220024039804b00ba0bf43f18a7d000a000400786410932008405b400f802201cc02e87e30152028c000800904b6096419780c9004e05ac17082e9021200e4061849d016a003c32c4005800e0024008807300ba1f8c53e825b04b2012c17e8133000a1904321802d093227f44fc845f003e40643ec4005802204cc03987e304b2) (ReplayFast.packedGroup 2 0xe6014c0228001000e039400280450002002400383fd0c960394016804b001601bc0128241001a000c01a806d005e239a003c009008a00b4000804b188a02944f380150216001c1768041006e008c0138122800f011400089e70096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28502 : (runProg 6 (evenMask 217) (s28502,get4 s28502 0) p28502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h46 h76 h82 h84 h88 h94 h96 h102 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28502 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4298 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,(R Z5365 u96 96),Z1025,Z1025⟩,⟨Z1871,Z6624,Z1871,Z1871⟩,⟨Z3009,(R Z7249 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z211 1),(R Z4795 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1262,(R Z5581 u112 112),Z1262,Z1262⟩,⟨Z2217,Z6819,Z2217,Z2217⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z7587 u94 94),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4975 u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1396 20),(R Z5785 u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2530 113),Z6936,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3510,(R Z7767 u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z727 15),(R Z5120 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2792,(R (R Z7125 u94 94) u116 116),Z2792,Z2792⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,(R Z5400 u106 106),Z1074,Z1074⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6725,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u127 Z3056 127),(R Z7281 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z275,(R Z4858 u96 96),Z275,Z275⟩,⟨Z1293,(R Z5643 u112 112),Z1293,Z1293⟩,⟨(R (R Z2293 u76 76) u112 112),Z6846,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3257 127),Z7646,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5005 u76 76) u96 96) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1412 20),(R Z5864 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2551 49),(R (R Z6987 u44 44) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3589,(R Z7835 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z758,(R Z5146 u96 96),Z758,Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6210 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2841 127),(R Z7158 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4658 u106 106) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1105 88),(R Z5469 u112 112),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 Z2075 104),Z6746,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3113,(R (R Z7350 u94 94) u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z334 79),(R Z4908 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1311,Z5706,Z1311,Z1311⟩,⟨(R u46 (R u38 Z2353 38) 46),(R Z6877 u44 44),(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R u127 Z3291 127),(R Z7686 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z579,(R (R Z5041 u76 76) u106 106),Z579,Z579⟩,⟨Z1491,(R Z6010 u44 44),Z1491,Z1491⟩,⟨(R u20 Z2656 20),(R Z7022 u44 44),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5187 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,Z6298,Z1789,Z1789⟩,⟨(R u88 Z2900 88),(R Z7186 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4737 u76 76),Z139,Z139⟩,⟨Z1181,(R Z5534 u96 96),Z1181,Z1181⟩,⟨(R Z2133 u106 106),Z6769,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3163 127),(R (R Z7441 u94 94) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4944 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1369,(R (R Z5739 u96 96) u112 112),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6906 u82 82) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3417,(R (R Z7731 u94 94) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),Z5085,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,(R Z6058 u94 94),Z1509,Z1509⟩,⟨(R u113 Z2743 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩,⟨⟨Z969,Z5339,Z969,Z969⟩,⟨Z1818,(R Z6476 u44 44),Z1818,Z1818⟩,⟨(R u113 Z2956 113),(R Z7226 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4354 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1048,(R (R Z5369 u96 96) u112 112),Z1048,Z1048⟩,⟨Z1912,(R Z6684 u44 44),Z1912,Z1912⟩,⟨(R Z3015 u106 106),(R Z7255 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4819 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1273,Z5588,Z1273,Z1273⟩,⟨Z2224,Z6827,Z2224,Z2224⟩,⟨(R u63 Z3234 63),Z7622,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z455,(R (R Z4980 u76 76) u96 96),Z455,Z455⟩,⟨Z1400,(R Z5822 u106 106),Z1400,Z1400⟩,⟨(R u113 Z2535 113),Z6944,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3525,(R Z7789 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z741 15),Z5130,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6130,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2801,Z7129,Z2801,Z2801⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4534 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5412 u112 112),Z1082,Z1082⟩,⟨(R Z2001 u40 40),Z6730,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3063 127),(R (R Z7286 u44 44) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z290,(R Z4884 u106 106),Z290,Z290⟩,⟨Z1297,(R (R Z5656 u96 96) u106 106),Z1297,Z1297⟩,⟨Z2338,Z6854,Z2338,Z2338⟩,⟨(R u127 Z3263 127),Z7651,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5011 u76 76) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5872,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6992,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3602,(R (R Z7846 u44 44) u116 116),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z762 15),(R Z5153 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1712,(R Z6230 u82 82),Z1712,Z1712⟩,⟨(R u127 Z2850 127),(R Z7165 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4674,Z88,Z88⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5499 u112 112),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6751 u82 82),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z3120,(R Z7374 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4914 u76 76) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1330,(R Z5714 u96 96),Z1330,Z1330⟩,⟨(R u46 (R u38 Z2357 38) 46),(R Z6884 u82 82),(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨Z3317,(R Z7691 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5052 u76 76) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1495 u94 94),Z6030,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u20 Z2667 20),(R Z7034 u116 116),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3647⟩,⟨⟨Z889,Z5192,Z889,Z889⟩,⟨Z1798,Z6402,Z1798,Z1798⟩,⟨(R u49 Z2920 49),(R Z7192 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4749 u76 76),Z159,Z159⟩,⟨(R u88 Z1224 88),(R Z5541 u96 96),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u46 Z2142 46),Z6777,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z3175,Z7451,Z3175,Z3175⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4948 u76 76) u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1376,(R (R Z5747 u96 96) u112 112),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6911 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,Z7740,Z3434,Z3434⟩⟩,⟨⟨Z688,Z5094,Z688,Z688⟩,⟨Z1513,Z6068,Z1513,Z1513⟩,⟨Z2753,(R Z7065 u116 116),Z2753,Z2753⟩,Z3758⟩,⟨⟨(R u20 Z978 20),(R Z5348 u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1834,(R (R Z6522 u94 94) u116 116),Z1834,Z1834⟩,⟨Z2977,(R Z7230 u82 82),Z2977,Z2977⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4426 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1057,Z5374,Z1057,Z1057⟩,⟨(R Z1922 u102 102),(R Z6714 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3023 63),(R Z7263 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4838 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1285,(R Z5598 u96 96),Z1285,Z1285⟩,⟨Z2237,(R (R Z6834 u44 44) u94 94),Z2237,Z2237⟩,⟨(R u127 Z3248 127),(R Z7631 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z475,(R Z4990 u76 76),Z475,Z475⟩,⟨Z1404,(R Z5842 u106 106),Z1404,Z1404⟩,⟨(R u49 Z2542 49),Z6972,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3542,(R Z7803 u44 44),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z745 79),Z5136,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),(R Z6170 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2805 u102 102),Z7135,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4548 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1086,Z5419,Z1086,Z1086⟩,⟨(R u104 Z2007 104),Z6735,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3095 u44 44),(R Z7296 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4894 u112 112),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1301,(R Z5661 u96 96),Z1301,Z1301⟩,⟨(R Z2342 u110 110),(R Z6860 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3267 63),(R Z7662 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5019 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5966,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2610 49),Z6999,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩,⟨⟨(R u15 Z766 15),(R (R Z5174 u106 106) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6250 u94 94),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2880 u40 40),(R Z7173 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4698,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),(R Z5514 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,(R Z6755 u82 82),Z2104,Z2104⟩,⟨Z3124,(R Z7390 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z353,(R Z4919 u76 76),Z353,Z353⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5728 u96 96) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u46 Z2361 46),(R Z6896 u44 44),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3325,(R (R Z7702 u94 94) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),(R Z5056 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,Z6038,Z1501,Z1501⟩,⟨(R u49 Z2707 49),(R Z7040 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3680⟩,⟨⟨Z960,(R Z5323 u112 112),Z960,Z960⟩,⟨Z1808,(R Z6430 u44 44),Z1808,Z1808⟩,⟨(R u49 Z2932 49),(R Z7200 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4761 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 Z1232 88) u96 96),Z5550,(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2146,Z6784,Z2146,Z2146⟩,⟨(R u46 Z3196 46),(R Z7481 u44 44),(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4952 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R Z5751 u96 96),Z1387,Z1387⟩,⟨(R u49 Z2515 49),(R Z6916 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,Z7747,Z3464,Z3464⟩⟩,⟨⟨Z702,(R Z5104 u96 96),Z702,Z702⟩,⟨Z1517,(R Z6082 u44 44),Z1517,Z1517⟩,⟨Z2768,(R Z7104 u116 116),Z2768,Z2768⟩,Z3763⟩,⟨⟨(R u20 Z985 20),Z5355,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 Z1849 104),Z6562,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2989,(R Z7237 u82 82),Z2989,Z2989⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4486 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,Z5381,Z1065,Z1065⟩,⟨(R u46 (R u38 Z1932 38) 46),(R Z6720 u94 94),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u127 Z3045 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,(R (R Z4852 u96 96) u106 106),Z247,Z247⟩,⟨Z1289,(R Z5607 u96 96),Z1289,Z1289⟩,⟨Z2276,Z6840,Z2276,Z2276⟩,⟨(R u127 Z3253 127),(R Z7641 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z484,(R Z5000 u76 76),Z484,Z484⟩,⟨(R u20 Z1408 20),(R (R Z5848 u106 106) u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2547 49),Z6980,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3561,(R Z7815 u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5141 u96 96) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6190 u82 82) u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),(R Z7147 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4584,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,Z5430,Z1096,Z1096⟩,⟨Z2029,Z6739,Z2029,Z2029⟩,⟨Z3101,(R Z7338 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z309 15),(R Z4900 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1305,Z5671,Z1305,Z1305⟩,⟨(R u46 Z2349 46),Z6872,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u63 Z3271 63),(R (R Z7679 u44 44) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5037 u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,(R Z5986 u94 94),Z1464,Z1464⟩,⟨(R u113 Z2635 113),(R Z7011 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5179 u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6274 u44 44),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7178 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4718 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),(R Z5528 u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2121,(R Z6762 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3152 127),(R Z7423 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4939 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1362,(R (R (R Z5734 u96 96) u106 106) u112 112),Z1362,Z1362⟩,⟨(R u46 (R u38 Z2365 38) 46),(R Z6901 u82 82),(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨Z3394,(R (R (R Z7724 u44 44) u94 94) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z656 79),Z5078,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1505,Z6050,Z1505,Z1505⟩,⟨(R u113 Z2732 113),(R Z7044 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3697⟩,⟨⟨(R Z964 u84 84),Z5330,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1813,(R Z6450 u94 94),Z1813,Z1813⟩,⟨(R u113 Z2947 113),(R Z7219 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4134⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4767,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1236,(R Z5569 u106 106),Z1236,Z1236⟩,⟨Z2156,(R Z6807 u94 94),Z2156,Z2156⟩,⟨Z3214,(R Z7575 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z437 65),(R Z4966 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R (R Z5770 u106 106) u112 112),Z1392,Z1392⟩,⟨(R u113 Z2526 113),(R Z6929 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,(R (R Z7760 u44 44) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z5111 u112 112),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1522,Z6094,Z1522,Z1522⟩,⟨Z2781,(R Z7113 u44 44),Z2781,Z2781⟩,Z3771⟩,⟨⟨(R (R u20 Z992 20) u24 24),Z5360,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R u104 Z1857 104),Z6594,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2998,(R (R (R Z7245 u82 82) u94 94) u116 116),Z2998,Z2998⟩,(R Z4270 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4302,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R (R Z5366 u96 96) u106 106),Z1044,Z1044⟩,⟨(R u38 Z1873 38),(R Z6662 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z3012 u106 106),(R Z7251 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z213 1),Z4797,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1264,(R Z5582 u112 112),Z1264,Z1264⟩,⟨Z2218,Z6820,Z2218,Z2218⟩,⟨(R (R Z3228 u94 94) u110 110),Z7596,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4976 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,Z5787,Z1397,Z1397⟩,⟨(R u113 Z2531 113),Z6937,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,Z7768,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),Z5126,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6106,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2794,(R Z7126 u94 94),Z2794,Z2794⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4510,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R Z5402 u106 106),Z1075,Z1075⟩,⟨(R u38 Z1943 38),(R Z6726 u44 44),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3057 127),(R Z7282 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z281,(R Z4861 u106 106),Z281,Z281⟩,⟨Z1294,(R Z5649 u112 112),Z1294,Z1294⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6847,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3259 127),(R Z7647 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5008 u76 76) u96 96) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1413,(R Z5865 u112 112),Z1413,Z1413⟩,⟨(R u113 Z2572 113),(R (R Z6989 u94 94) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3591,(R Z7836 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z759 15),(R Z5147 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6214 u44 44) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2846 127),(R Z7160 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4660 u106 106) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1106 88),(R Z5484 u112 112),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z6747,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z3116,(R Z7357 u44 44),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z335 79),(R Z4909 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1317,Z5707,Z1317,Z1317⟩,⟨(R u46 Z2354 46),(R Z6881 u116 116),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u127 Z3292 127),Z7687,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z586,(R (R Z5047 u76 76) u112 112),Z586,Z586⟩,⟨Z1492,(R Z6018 u116 116),Z1492,Z1492⟩,⟨Z2664,(R Z7024 u116 116),Z2664,Z2664⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5188 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,Z6310,Z1791,Z1791⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7187 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4740 u76 76) u96 96),Z141,Z141⟩,⟨(R u88 Z1211 88),(R (R Z5535 u96 96) u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2134 u106 106),Z6771,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3164 127),(R Z7442 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4945 u76 76) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1370,(R Z5740 u96 96),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6907 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3418,(R Z7732 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z669,Z5086,Z669,Z669⟩,⟨Z1510,(R Z6060 u94 94),Z1510,Z1510⟩,⟨(R u113 Z2744 113),(R Z7051 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨(R u20 Z972 20),Z5340,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1821,(R Z6482 u116 116),Z1821,Z1821⟩,⟨(R u113 Z2958 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4162 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4374,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R Z5370 u96 96),Z1051,Z1051⟩,⟨(R Z1918 u102 102),(R Z6702 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z3016 u106 106),(R Z7256 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4822 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1274,(R Z5591 u106 106),Z1274,Z1274⟩,⟨Z2229,(R Z6829 u94 94),Z2229,Z2229⟩,⟨(R u63 Z3238 63),(R (R Z7624 u44 44) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z459,(R Z4981 u76 76),Z459,Z459⟩,⟨Z1401,(R Z5828 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2536 113),(R Z6960 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3528,(R Z7790 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z742 79),(R Z5131 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6138,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2802 u102 102),Z7131,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4538 u96 96) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1083,(R Z5413 u112 112),Z1083,Z1083⟩,⟨(R Z2002 u40 40),(R Z6731 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3071,(R (R Z7290 u82 82) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z294,(R (R Z4885 u106 106) u112 112),Z294,Z294⟩,⟨Z1298,(R Z5658 u96 96),Z1298,Z1298⟩,⟨Z2339,Z6855,Z2339,Z2339⟩,⟨Z3264,(R Z7655 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5014 u76 76) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5915,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2594,Z6993,Z2594,Z2594⟩,⟨Z3613,(R (R Z7847 u44 44) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z763 15),Z5156,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1723 38),Z6234,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u127 Z2852 127),(R Z7166 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4678 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R Z5504 u112 112),Z1129,Z1129⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6752 u82 82),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R Z3121 u116 116),(R Z7383 u44 44),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4916 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5715 u96 96),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u46 Z2358 46),Z6889,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3318,(R (R Z7692 u44 44) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5053 u76 76) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1496 u94 94),Z6032,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2668,(R Z7035 u116 116),Z2668,Z2668⟩,Z3649⟩,⟨⟨Z917,Z5315,Z917,Z917⟩,⟨Z1799,Z6410,Z1799,Z1799⟩,⟨(R u49 Z2921 49),(R Z7193 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4754,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z5544 u106 106),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R u46 Z2143 46),Z6778,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3177,(R Z7458 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4949 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1377,(R (R Z5748 u96 96) u112 112),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6912 u44 44) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3436,(R Z7743 u44 44),Z3436,Z3436⟩⟩,⟨⟨(R u46 Z689 46),(R Z5098 u112 112),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1514,Z6070,Z1514,Z1514⟩,⟨(R u38 Z2761 38),(R Z7096 u94 94),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3760⟩,⟨⟨(R u20 Z979 20),Z5350,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6538,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2978,(R (R Z7233 u44 44) u82 82),Z2978,Z2978⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4454 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1058,Z5377,Z1058,Z1058⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6715,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u63 Z3024 63),(R Z7264 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4839,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1286,(R (R Z5601 u96 96) u106 106),Z1286,Z1286⟩,⟨Z2238,(R (R Z6836 u94 94) u116 116),Z2238,Z2238⟩,⟨(R u127 Z3249 127),(R Z7633 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z478,(R (R Z4991 u76 76) u96 96),Z478,Z478⟩,⟨(R u20 Z1405 20),(R (R Z5843 u106 106) u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2544 49),Z6974,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,(R Z7805 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z747 79),Z5137,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,(R Z6174 u82 82),Z1629,Z1629⟩,⟨Z2806,Z7136,Z2806,Z2806⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4550 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,(R Z5420 u96 96),Z1093,Z1093⟩,⟨(R u104 Z2009 104),Z6736,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3096 u44 44),(R Z7304 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z298 u102 102),Z4897,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1302,(R Z5662 u96 96),Z1302,Z1302⟩,⟨(R Z2343 u110 110),Z6861,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3268 63),Z7665,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5020 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z5970,Z1447,Z1447⟩,⟨(R u113 Z2632 113),Z7000,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3617⟩,⟨⟨(R u15 Z767 15),(R Z5175 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6254,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7175 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4706,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),(R Z5521 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,(R Z6756 u82 82),Z2105,Z2105⟩,⟨(R u63 Z3128 63),(R Z7391 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4920 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,(R Z5730 u96 96),Z1341,Z1341⟩,⟨(R u46 (R u38 Z2362 38) 46),(R Z6898 u116 116),(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨Z3326,(R (R Z7707 u44 44) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),Z5074,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,Z6040,Z1502,Z1502⟩,⟨(R u49 Z2719 49),(R Z7041 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3683⟩,⟨⟨Z961,Z5327,Z961,Z961⟩,⟨Z1809,(R Z6438 u116 116),Z1809,Z1809⟩,⟨(R u113 Z2940 113),(R Z7215 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4763,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5566 u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u46 Z2153 46),(R Z6788 u44 44),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u46 Z3197 46),(R Z7486 u116 116),(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4958 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R Z5752 u96 96),Z1388,Z1388⟩,⟨(R u49 Z2518 49),Z6920,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R Z7754 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z708,Z5105,Z708,Z708⟩,⟨Z1518,(R Z6084 u44 44),Z1518,Z1518⟩,⟨(R u38 Z2769 38),Z7106,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3764⟩,⟨⟨(R u20 Z986 20),(R Z5356 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1851 104),Z6564,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2990,(R (R Z7238 u82 82) u94 94),Z2990,Z2990⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4490,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R Z5393 u112 112),Z1070,Z1070⟩,⟨(R u46 (R u38 Z1933 38) 46),Z6721,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u127 Z3049 127),(R Z7270 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4855 u96 96) u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1290,(R (R Z5634 u106 106) u112 112),Z1290,Z1290⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6842,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3254 127),(R Z7642 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z485,(R Z5001 u76 76),Z485,Z485⟩,⟨(R u20 Z1409 20),(R (R Z5849 u106 106) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2548 49),Z6981,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,(R Z7816 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z751 79),(R Z5143 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6194 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),(R Z7149 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4634 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1098 u24 24),(R Z5456 u96 96),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u104 Z2062 104),Z6742,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3107,(R Z7340 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z320 15),(R Z4905 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1306,(R (R Z5689 u106 106) u112 112),Z1306,Z1306⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6873,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u63 Z3272 63),(R Z7680 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,Z5990,Z1470,Z1470⟩,⟨(R u113 Z2636 113),(R Z7013 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5183 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1770,(R Z6282 u116 116),Z1770,Z1770⟩,⟨(R u104 Z2888 104),(R Z7180 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4720 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),Z5529,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2122,(R Z6763 u82 82),Z2122,Z2122⟩,⟨(R u127 Z3153 127),(R Z7429 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4940 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1364,(R (R Z5735 u96 96) u106 106),Z1364,Z1364⟩,⟨(R u46 (R u38 Z2366 38) 46),(R Z6902 u82 82),(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨Z3395,(R (R Z7725 u44 44) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),Z5080,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,Z6052,Z1506,Z1506⟩,⟨(R u113 Z2733 113),(R Z7045 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3699⟩,⟨⟨(R Z965 u84 84),(R Z5333 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1814,Z6454,Z1814,Z1814⟩,⟨(R u113 Z2952 113),(R (R Z7222 u44 44) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4138⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4785,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1256,(R Z5570 u106 106),Z1256,Z1256⟩,⟨Z2189,(R Z6813 u44 44),Z2189,Z2189⟩,⟨(R Z3224 u110 110),Z7577,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4968 u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5773 u106 106),Z1393,Z1393⟩,⟨(R u113 Z2527 113),Z6930,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,(R Z7761 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z5112,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1525,Z6096,Z1525,Z1525⟩,⟨Z2783,(R Z7115 u116 116),Z2783,Z2783⟩,Z3773⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z5361,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1859,(R Z6612 u44 44),Z1859,Z1859⟩,⟨Z3002,(R (R Z7246 u82 82) u94 94),Z3002,Z3002⟩,Z4282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4310,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1045,(R Z5367 u96 96),Z1045,Z1045⟩,⟨(R u38 Z1880 38),Z6670,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z3013,(R (R Z7252 u44 44) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z221 65),(R Z4815 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1265,(R Z5583 u112 112),Z1265,Z1265⟩,⟨Z2219,(R Z6824 u44 44),Z2219,Z2219⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z7600 u44 44),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4978 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,(R (R Z5819 u106 106) u112 112),Z1398,Z1398⟩,⟨(R u113 Z2532 113),Z6938,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3521,(R Z7773 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z732 15),(R Z5127 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6110,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2797,(R Z7127 u94 94),Z2797,Z2797⟩,Z3823⟩⟩,⟨⟨⟨Z35,(R Z4522 u96 96),Z35,Z35⟩,⟨Z1076,(R Z5404 u112 112),Z1076,Z1076⟩,⟨(R u46 (R u38 Z1944 38) 46),(R Z6728 u116 116),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨(R u127 Z3061 127),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z284,(R Z4864 u112 112),Z284,Z284⟩,⟨Z1295,(R Z5653 u96 96),Z1295,Z1295⟩,⟨Z2295,(R Z6851 u44 44),Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R Z7649 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5009 u76 76) u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1414 20),(R Z5869 u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2573 113),(R Z6990 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3598,(R Z7840 u116 116),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z760 15),Z5149,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6222 u82 82) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2847 127),Z7162,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4670 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,Z5486,Z1112,Z1112⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6748 u82 82),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R Z3118 u116 116),(R Z7359 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4910 u76 76) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1318,(R (R Z5710 u96 96) u106 106),Z1318,Z1318⟩,⟨(R u46 Z2355 46),(R Z6882 u116 116),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u127 Z3295 127),(R Z7688 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5050 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1493,Z6022,Z1493,Z1493⟩,⟨(R u20 Z2665 20),(R (R Z7028 u44 44) u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5189 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1796,Z6314,Z1796,Z1796⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7190 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4744 u76 76) u106 106),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u88 Z1212 88),(R (R Z5538 u96 96) u112 112),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2135,(R Z6774 u44 44),Z2135,Z2135⟩,⟨(R u127 Z3165 127),Z7444,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4946 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1371,(R (R Z5743 u96 96) u112 112),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6908 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,(R Z7736 u44 44),Z3420,Z3420⟩⟩,⟨⟨Z671,Z5087,Z671,Z671⟩,⟨Z1511,Z6062,Z1511,Z1511⟩,⟨(R u113 Z2745 113),(R Z7052 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨(R u20 Z973 20),(R Z5341 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1822,Z6490,Z1822,Z1822⟩,⟨Z2961,(R Z7228 u82 82),Z2961,Z2961⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4378 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1052,(R Z5371 u96 96),Z1052,Z1052⟩,⟨(R Z1919 u102 102),(R Z6706 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z3017 u106 106),(R (R Z7260 u44 44) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1282,Z5596,Z1282,Z1282⟩,⟨Z2235,(R Z6830 u94 94),Z2235,Z2235⟩,⟨(R u63 Z3241 63),(R Z7625 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z471,(R (R Z4984 u76 76) u106 106),Z471,Z471⟩,⟨(R u20 Z1402 20),(R Z5838 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2540 113),Z6969,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,(R Z7794 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z743 79),(R Z5134 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6158 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2803 u102 102),(R Z7132 u44 44),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4542 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1084,(R Z5414 u112 112),Z1084,Z1084⟩,⟨(R u104 Z2004 104),Z6732,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3093,(R (R Z7291 u82 82) u116 116),Z3093,Z3093⟩⟩,⟨⟨(R Z295 u102 102),(R Z4887 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1299,(R (R Z5659 u96 96) u112 112),Z1299,Z1299⟩,⟨Z2340,Z6857,Z2340,Z2340⟩,⟨(R u63 Z3265 63),(R Z7657 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z512,(R (R Z5017 u76 76) u112 112),Z512,Z512⟩,⟨(R (R Z1443 u76 76) u96 96),Z5956,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2597 49),(R Z6996 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3614,(R Z7848 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z764 15),(R Z5168 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1736,Z6242,Z1736,Z1736⟩,⟨Z2855,(R Z7170 u116 116),Z2855,Z2855⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4694 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,Z5509,Z1141,Z1141⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R Z6753 u82 82) u94 94),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R Z3122 u116 116),(R Z7385 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4917 u76 76) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5716 u96 96),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u46 (R u38 Z2359 38) 46),(R Z6890 u94 94),(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨Z3320,(R (R Z7694 u94 94) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z621 15),(R Z5054 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),(R Z6034 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2700,Z7036,Z2700,Z2700⟩,Z3651⟩,⟨⟨(R u20 Z922 20),(R Z5316 u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1800,Z6414,Z1800,Z1800⟩,⟨(R u49 Z2927 49),(R (R Z7197 u44 44) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4756,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),Z5546,(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2144,(R Z6782 u94 94),Z2144,Z2144⟩,⟨(R u46 Z3194 46),Z7459,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4950 u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1381,(R (R Z5749 u96 96) u112 112),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6914 u82 82) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,(R Z7745 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u46 Z690 46),Z5102,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1515,Z6072,Z1515,Z1515⟩,⟨Z2762,Z7098,Z2762,Z2762⟩,Z3761⟩,⟨⟨(R u20 Z980 20),(R Z5352 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z1845 104),Z6540,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2981,(R (R Z7235 u82 82) u116 116),Z2981,Z2981⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4466,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1059,(R Z5378 u112 112),Z1059,Z1059⟩,⟨(R u38 Z1930 38),Z6716,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z3025 63),(R Z7266 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,(R Z5605 u96 96),Z1287,Z1287⟩,⟨Z2240,(R Z6837 u94 94),Z2240,Z2240⟩,⟨(R u127 Z3250 127),(R (R Z7638 u44 44) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z480,(R Z4992 u76 76),Z480,Z480⟩,⟨Z1406,(R Z5846 u106 106),Z1406,Z1406⟩,⟨(R u49 Z2545 49),(R Z6977 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3557,(R (R Z7809 u44 44) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z748 79),(R Z5138 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),(R Z6182 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2814 63),(R Z7142 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4561 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1094,Z5421,Z1094,Z1094⟩,⟨(R u104 Z2010 104),(R Z6737 u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3097 u44 44),(R Z7332 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4898 u112 112),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1303,(R Z5665 u106 106),Z1303,Z1303⟩,⟨(R Z2344 u110 110),(R Z6869 u44 44),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3269 63),(R Z7673 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5029 u76 76) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z5978,Z1452,Z1452⟩,⟨(R u113 Z2633 113),(R Z7006 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩,⟨⟨(R u15 Z768 15),(R Z5176 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1761 u102 102),Z6258,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7176 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4708,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1156 88),Z5522,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,(R (R Z6759 u44 44) u82 82),Z2107,Z2107⟩,⟨(R u63 Z3140 63),(R Z7395 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4937 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,(R (R Z5732 u96 96) u106 106),Z1343,Z1343⟩,⟨(R u46 (R u38 Z2363 38) 46),Z6899,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨Z3327,(R Z7710 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),Z5076,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,Z6042,Z1503,Z1503⟩,⟨(R u113 Z2727 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩,⟨⟨Z962,Z5328,Z962,Z962⟩,⟨Z1810,Z6442,Z1810,Z1810⟩,⟨(R u113 Z2943 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4764 u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z5567 u106 106),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨(R u46 Z2154 46),(R Z6790 u116 116),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3199,(R Z7567 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4959 u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R Z5768 u106 106),Z1389,Z1389⟩,⟨(R u49 Z2524 49),(R Z6921 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R Z7756 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z718 u94 94),(R Z5108 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1519,(R Z6090 u116 116),Z1519,Z1519⟩,⟨(R u38 Z2773 38),(R Z7107 u94 94),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3765⟩,⟨⟨(R u20 Z990 20),Z5358,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1853,Z6566,Z1853,Z1853⟩,⟨Z2992,(R (R Z7242 u82 82) u94 94),Z2992,Z2992⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4494,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1071,Z5395,Z1071,Z1071⟩,⟨(R u38 Z1934 38),Z6722,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z3050 127),(R Z7271 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4856 u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1291,(R Z5636 u106 106),Z1291,Z1291⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6843 u44 44),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3255 127),Z7643,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z491,(R (R Z5002 u76 76) u96 96),Z491,Z491⟩,⟨Z1410,(R Z5851 u106 106),Z1410,Z1410⟩,⟨(R u49 Z2549 49),(R Z6982 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,Z7817,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5144 u96 96) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6198 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),Z7150,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4654 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1100 u24 24),(R (R Z5457 u96 96) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 Z2063 104),(R Z6743 u44 44),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3109,Z7341,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z328 79),(R Z4906 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1307,(R Z5692 u106 106),Z1307,Z1307⟩,⟨(R u46 Z2351 46),(R (R Z6875 u44 44) u116 116),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u63 Z3273 63),(R Z7681 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5039 u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z5994,Z1471,Z1471⟩,⟨(R Z2645 u116 116),Z7014,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5184,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1786,Z6286,Z1786,Z1786⟩,⟨(R u88 Z2889 88),(R (R Z7183 u44 44) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4733 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1165 88),Z5531,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2130 u106 106),Z6767,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3154 127),Z7432,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4941 u76 76) u96 96),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1366,(R (R Z5736 u96 96) u106 106),Z1366,Z1366⟩,⟨(R u46 Z2367 46),(R Z6904 u82 82),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3397,(R (R Z7726 u44 44) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),(R Z5081 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,Z6054,Z1507,Z1507⟩,⟨(R u113 Z2738 113),(R Z7047 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩,⟨⟨(R Z966 u84 84),Z5335,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1815,Z6470,Z1815,Z1815⟩,⟨(R u113 Z2953 113),(R (R Z7224 u82 82) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4788 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1259,(R Z5571 u106 106),Z1259,Z1259⟩,⟨(R Z2212 u44 44),Z6817,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3225 u94 94),(R (R Z7583 u44 44) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4969 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z5783 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2528 113),Z6934,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,(R Z7762 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z5114,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1526,Z6098,Z1526,Z1526⟩,⟨Z2788,Z7117,Z2788,Z2788⟩,Z3774⟩,⟨⟨(R (R u20 Z996 20) u24 24),Z5362,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u104 Z1862 104),(R Z6618 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3004,(R (R Z7247 u82 82) u94 94),Z3004,Z3004⟩,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4342 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z5368 u96 96),Z1046,Z1046⟩,⟨Z1911,(R (R Z6678 u44 44) u116 116),Z1911,Z1911⟩,⟨(R Z3014 u106 106),(R (R Z7254 u82 82) u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z225 65),Z4816,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1267,(R Z5587 u96 96),Z1267,Z1267⟩,⟨Z2223,(R Z6826 u116 116),Z2223,Z2223⟩,⟨(R u63 Z3233 63),Z7604,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4979 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1399 20),(R Z5821 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2534 113),(R Z6941 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3524,(R (R Z7788 u44 44) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z735 15),Z5128,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6118,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2800 u102 102),Z7128,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4530 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1081,(R Z5408 u112 112),Z1081,Z1081⟩,⟨Z1977,Z6729,Z1977,Z1977⟩,⟨(R u127 Z3062 127),(R (R Z7285 u44 44) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z287,Z4867,Z287,Z287⟩,⟨Z1296,(R Z5655 u96 96),Z1296,Z1296⟩,⟨(R u46 Z2300 46),(R Z6853 u116 116),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3261 127),Z7650,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5010 u76 76) u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1424,(R Z5870 u112 112),Z1424,Z1424⟩,⟨(R u113 Z2575 113),(R Z6991 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3601,(R Z7841 u116 116),Z3601,Z3601⟩⟩,⟨⟨(R u15 Z761 15),(R Z5150 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6226 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),(R (R Z7164 u44 44) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3874⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4672 u106 106),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1118 88),(R (R Z5490 u106 106) u112 112),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6749 u82 82),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z3119 u116 116),(R Z7372 u44 44),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4911 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,(R (R Z5713 u96 96) u112 112),Z1324,Z1324⟩,⟨(R u46 (R u38 Z2356 38) 46),Z6883,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7689 u94 94),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5051 u76 76) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1494 u94 94),Z6026,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u20 Z2666 20),(R Z7029 u44 44),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5191,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1797,(R Z6338 u116 116),Z1797,Z1797⟩,⟨Z2912,(R (R Z7191 u82 82) u94 94),Z2912,Z2912⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4747 u76 76) u112 112),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 Z1218 88),(R Z5539 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u46 Z2141 46),(R Z6776 u116 116),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u127 Z3166 127),(R Z7450 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4947 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1375,(R Z5744 u96 96),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6909 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,Z7739,Z3432,Z3432⟩⟩,⟨⟨Z683,Z5088,Z683,Z683⟩,⟨Z1512,Z6064,Z1512,Z1512⟩,⟨Z2750,(R Z7063 u44 44),Z2750,Z2750⟩,Z3756⟩,⟨⟨(R u20 Z974 20),Z5342,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1828,(R (R Z6514 u44 44) u94 94),Z1828,Z1828⟩,⟨Z2965,(R Z7229 u82 82),Z2965,Z2965⟩,(R Z4174 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1053,(R Z5372 u96 96),Z1053,Z1053⟩,⟨(R Z1920 u102 102),Z6713,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3018,(R (R Z7262 u82 82) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),Z4825,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1283,Z5597,Z1283,Z1283⟩,⟨Z2236,(R Z6831 u94 94),Z2236,Z2236⟩,⟨(R u63 Z3247 63),(R Z7626 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z472,(R Z4989 u76 76),Z472,Z472⟩,⟨(R u20 Z1403 20),(R (R Z5839 u106 106) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2541,(R Z6971 u94 94),Z2541,Z2541⟩,⟨Z3540,(R Z7795 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z744 79),Z5135,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),Z6162,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2804 u102 102),(R Z7134 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4546 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1085,Z5417,Z1085,Z1085⟩,⟨(R u104 Z2006 104),Z6733,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3094 u44 44),(R Z7292 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4888 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1300,(R Z5660 u96 96),Z1300,Z1300⟩,⟨Z2341,(R Z6858 u44 44),Z2341,Z2341⟩,⟨(R u63 Z3266 63),Z7658,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5018 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5962 u82 82),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2598 49),(R Z6998 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3615,(R Z7852 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z765 15),(R Z5173 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1754,Z6246,Z1754,Z1754⟩,⟨Z2859,(R Z7171 u116 116),Z2859,Z2859⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4696 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1142,(R Z5510 u96 96),Z1142,Z1142⟩,⟨Z2083,(R Z6754 u82 82),Z2083,Z2083⟩,⟨(R Z3123 u116 116),(R (R Z7389 u44 44) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z349,(R Z4918 u76 76),Z349,Z349⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5725 u96 96) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u46 Z2360 46),Z6891,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3324,(R Z7695 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),(R Z5055 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z6036 u82 82),Z1499,Z1499⟩,⟨(R u49 Z2706 49),(R Z7037 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3654⟩,⟨⟨Z934,Z5317,Z934,Z934⟩,⟨Z1801,Z6418,Z1801,Z1801⟩,⟨(R u49 Z2930 49),(R (R Z7199 u82 82) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨Z174,(R Z4757 u96 96),Z174,Z174⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5547 u112 112),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2145,Z6783,Z2145,Z2145⟩,⟨Z3195,Z7466,Z3195,Z3195⟩⟩,⟨⟨Z406,(R Z4951 u76 76),Z406,Z406⟩,⟨Z1382,(R Z5750 u96 96),Z1382,Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6915 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3439,Z7746,Z3439,Z3439⟩⟩,⟨⟨(R u46 Z691 46),Z5103,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1516,Z6080,Z1516,Z1516⟩,⟨(R u38 Z2767 38),(R Z7102 u44 44),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3762⟩,⟨⟨(R u20 Z984 20),Z5353,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1846,(R Z6558 u116 116),Z1846,Z1846⟩,⟨Z2986,(R Z7236 u82 82),Z2986,Z2986⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4470 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1064,Z5379,Z1064,Z1064⟩,⟨(R u38 Z1931 38),Z6719,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3037 63),(R (R Z7267 u44 44) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,(R Z4849 u96 96),Z244,Z244⟩,⟨Z1288,(R Z5606 u96 96),Z1288,Z1288⟩,⟨Z2241,(R Z6838 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3252 127),(R (R Z7640 u94 94) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z483,(R (R Z4995 u76 76) u106 106),Z483,Z483⟩,⟨Z1407,(R (R Z5847 u106 106) u112 112),Z1407,Z1407⟩,⟨(R u49 Z2546 49),(R Z6979 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3560,(R Z7810 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z749 79),(R Z5140 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),(R Z6186 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2815 63),Z7144,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4580,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R Z5427 u112 112),Z1095,Z1095⟩,⟨Z2016,Z6738,Z2016,Z2016⟩,⟨Z3100,Z7333,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z308 15),(R Z4899 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1304,Z5666,Z1304,Z1304⟩,⟨(R Z2345 u110 110),(R Z6871 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3270 63),(R Z7675 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5034 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1456,Z5982,Z1456,Z1456⟩,⟨(R u113 Z2634 113),Z7007,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩,⟨⟨(R u79 Z786 79),(R Z5177 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1762 u106 106),Z6270,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7177 u82 82) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4710 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),(R Z5525 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2108,(R (R Z6761 u82 82) u116 116),Z2108,Z2108⟩,⟨(R u127 Z3151 127),(R Z7396 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4938 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1355,(R (R Z5733 u96 96) u106 106),Z1355,Z1355⟩,⟨(R u46 Z2364 46),Z6900,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3392,(R (R Z7720 u94 94) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),(R Z5077 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,Z6044,Z1504,Z1504⟩,⟨(R u113 Z2731 113),(R Z7043 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3686⟩,⟨⟨Z963,(R Z5329 u96 96),Z963,Z963⟩,⟨Z1811,Z6446,Z1811,Z1811⟩,⟨(R u113 Z2946 113),(R Z7218 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4126⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4766,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5568 u106 106) u112 112),Z1235,Z1235⟩,⟨(R u46 Z2155 46),Z6791,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨Z3208,(R Z7573 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z434 65),(R Z4964 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z5769 u106 106),Z1390,Z1390⟩,⟨(R u113 Z2525 113),(R Z6927 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,Z7758,Z3489,Z3489⟩⟩,⟨⟨(R Z719 u110 110),Z5110,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1520,(R Z6092 u116 116),Z1520,Z1520⟩,⟨Z2775,Z7108,Z2775,Z2775⟩,Z3767⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R Z5359 u112 112),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R u104 Z1855 104),(R Z6590 u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2995,(R (R (R Z7243 u44 44) u82 82) u94 94),Z2995,Z2995⟩,Z4267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4498 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,(R (R Z5399 u106 106) u112 112),Z1072,Z1072⟩,⟨(R u46 (R u38 Z1941 38) 46),Z6723,(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R u127 Z3051 127),(R (R Z7278 u44 44) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4857 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1292,(R Z5637 u106 106),Z1292,Z1292⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6845 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3256 127),Z7644,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z502,(R (R Z5004 u76 76) u96 96),Z502,Z502⟩,⟨(R u20 Z1411 20),(R Z5863 u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2550 49),(R Z6984 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3575,(R (R Z7834 u44 44) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z757 79),(R Z5145 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6202 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2840 127),Z7151,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4656 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1102 u24 24),(R Z5462 u96 96),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u104 Z2066 104),(R Z6745 u116 116),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3110,(R (R Z7348 u44 44) u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z331 79),(R Z4907 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1308,(R Z5704 u112 112),Z1308,Z1308⟩,⟨(R u46 Z2352 46),(R Z6876 u44 44),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u63 Z3274 63),(R Z7685 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5040 u76 76) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,Z5998,Z1490,Z1490⟩,⟨(R u20 Z2654 20),Z7015,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5186,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1788,Z6290,Z1788,Z1788⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7185 u82 82) u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4735 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,(R Z5532 u96 96),Z1168,Z1168⟩,⟨(R Z2131 u106 106),(R Z6768 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z7439 u44 44) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4942 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1367,(R (R Z5737 u96 96) u106 106),Z1367,Z1367⟩,⟨(R u46 (R u38 Z2368 38) 46),(R Z6905 u82 82),(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨Z3399,(R (R Z7730 u94 94) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z659 79),(R Z5084 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,Z6056,Z1508,Z1508⟩,⟨(R u113 Z2739 113),(R (R Z7048 u44 44) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩,⟨⟨(R Z967 u84 84),(R Z5336 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1817,(R Z6474 u44 44),Z1817,Z1817⟩,⟨(R u113 Z2955 113),(R Z7225 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4789,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1260,(R Z5577 u112 112),Z1260,Z1260⟩,⟨(R Z2214 u44 44),(R Z6818 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R Z7585 u94 94) u116 116),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4972 u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z5784 u112 112),Z1395,Z1395⟩,⟨(R u113 Z2529 113),(R Z6935 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,(R Z7766 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z5116 u96 96),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1553,Z6100,Z1553,Z1553⟩,⟨Z2790,(R (R Z7123 u44 44) u94 94),Z2790,Z2790⟩,Z3794⟩,⟨⟨Z1023,(R Z5363 u96 96),Z1023,Z1023⟩,⟨(R Z1868 u116 116),Z6622,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3006,(R Z7248 u82 82),Z3006,Z3006⟩,Z4294⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28502 ok28502)
