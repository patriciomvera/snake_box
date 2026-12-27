import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s29496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 10469572636) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 12819185706) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 7231952430489609371686) (lf 7584211023) (lf 7584211023))) (node (node (lf 1006739467) (lf 107212853280796) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 7822203208151649861676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327135158293) (lf 1062958370959122502) (lf 64327135158293) (lf 64327135158293)) (lf 16577650871)) (node (node (lf 5570207763) (lf 16107724912) (lf 5570207763) (lf 5570207763)) (node (lf 7852236821) (lf 8855392014166615818286) (lf 7852236821) (lf 7852236821)) (node (lf 12839366271999406669852) (lf 1044909887320621064) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1007735)) (node (node (lf 85835946946058649289785356) (lf 8855446040869469945872) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094009373) (lf 123159664394326) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 127554489745446) (lf 16443547845) (lf 16443547845)) (lf 3162411))) (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 8855446047466539712540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 14966931530) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194665) (lf 1044932977064804402) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887580933094851559428) (lf 1008913530189774888) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 8855274919476792344620) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295802005) (lf 1044956072647655516) (lf 14295802005) (lf 14295802005)) (lf 1908921)) (node (node (lf 46731190542357) (lf 9663873040) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 6789149493632830849036) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1958111)) (node (node (lf 121508719730837) (lf 954857684640038936) (lf 121508719730837) (lf 121508719730837)) (node (lf 1056825) (lf 630578720997998600) (lf 1056825) (lf 1056825)) (node (lf 1908841) (lf 120958225186866) (lf 1908841) (lf 1908841)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 101166412513416) (lf 7822203205952626606120) (lf 101166412513416) (lf 101166412513416)) (node (lf 62127843385361) (lf 16376127604) (lf 62127843385361) (lf 62127843385361)) (node (lf 7718199347) (lf 882808886426894396) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907278172292) (lf 963864889196724268) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 368681) (lf 7896134299634698403884) (lf 368681) (lf 368681)) (node (lf 9076798001593970114710) (lf 101164197019656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 5838659603) (lf 7600833256674315042832) (lf 5838659603) (lf 5838659603)) (node (lf 11584825526706189451290) (lf 14227767368) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 17248821469) (lf 120956211920916) (lf 17248821469) (lf 17248821469)) (lf 3162371)) (node (node (lf 1319067) (lf 14227767320) (lf 1319067) (lf 1319067)) (node (lf 125358554259650) (lf 1004400582834143244) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742795) (lf 115461338054716) (lf 7315742795) (lf 7315742795)) (lf 3424585))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 1122313) (lf 1122313)) (node (lf 129204227498123) (lf 117659019165736) (lf 129204227498123) (lf 129204227498123)) (node (lf 133604958691475) (lf 1004418178241675324) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664576213) (lf 1044942872669454404) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 1335368) (lf 1187857) (lf 1187857)) (node (lf 133602945163411) (lf 102266258800686) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 7305739390291907379208) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141304224653533)) (node (node (lf 6107144219) (lf 102264245534736) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 1008926169741606984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 8117450179329202356244) (lf 1925283) (lf 1925283)) (lf 3375385)) (node (node (lf 2214830105) (lf 7822194192156302082076) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575395639430) (lf 801722103908155412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429734148749317144620) (lf 129755660517446) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195219)))) (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 1080949679992668188) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461643) (lf 12819300408) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 9002857875967457067046) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 878296496611885096) (lf 5033517067) (lf 5033517067)) (node (lf 130304812884109) (lf 9297942734051098345516) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135043605) (lf 990902975072010314) (lf 64327135043605) (lf 64327135043605)) (lf 2023657)) (node (node (lf 10403094675) (lf 963886881576763476) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 91268860657676) (lf 139103322218715) (lf 139103322218715)) (lf 2105595)) (node (node (lf 85837127663781805736230924) (lf 774711497837576216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021037) (lf 131956025983066) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047274535) (lf 107763548586026) (lf 7047274535) (lf 7047274535)) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 6862963506918730334248) (lf 3825541159) (lf 3825541159)) (node (lf 999912930287337614) (lf 14094426194) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991999184976) (lf 882806687403638840) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9887652997286160605188) (lf 878297596391964716) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071961176664227982) (lf 981879282807144492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002017000365523092) (lf 1062977062656868447) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389615675)) (node (node (lf 83418980732527781374738436) (lf 85771570872336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 12482838586) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 828739302619283468) (lf 794719) (lf 794719)) (lf 8658067569)) (node (node (lf 8117414157133615939732) (lf 1135001672419213336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 14966390792) (lf 614467) (lf 614467)) (node (lf 108807456308923179341512744) (lf 103366441533496) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506497))) (node (node (node (lf 4764803079) (lf 756694357259911184) (lf 4764803079) (lf 4764803079)) (node (lf 127555698237576) (lf 7822239234749645635624) (lf 127555698237576) (lf 127555698237576)) (node (lf 12396716465226540187664) (lf 1004423674323501094) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16443662515) (lf 891816085681651772) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 1135001675037114412) (lf 5301723147) (lf 5301723147)) (node (lf 925741) (lf 7896161321232462676012) (lf 925741) (lf 925741)) (node (lf 1843413) (lf 111059801817096) (lf 1843413) (lf 1843413)) (lf 68727329366077)) (node (node (lf 12282159239) (lf 8855211853688846254096) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 16107044936) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 801722102901522452) (lf 942187) (lf 942187)) (lf 3227907)) (node (node (lf 1826977) (lf 16107044888) (lf 1826977) (lf 1826977)) (node (lf 1026937276495052932) (lf 909804096918732812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 134153036005436) (lf 16846266603) (lf 16846266603)) (lf 3293515))) (node (node (node (lf 40134926082057) (lf 107213926793240) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913991695816810658) (lf 138549740404776) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361344659) (lf 1004423676336767044) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664461525) (lf 9003002007648207601732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361882121) (lf 131954482479176) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 1008901980485648430) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 8560117987306438590472) (lf 1810525) (lf 1810525)) (lf 139104664527037)) (node (node (lf 12550643867) (lf 1080943082922901520) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 1135039055815114824) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 8560181044298291658772) (lf 1876069) (lf 1876069)) (lf 3522841)) (node (node (lf 2214797329) (lf 6862972507520915324956) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 891794096455729172) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 129755928952906) (lf 139104127639725) (lf 139104127639725)) (lf 3342675)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 117658213859356) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173196812426) (lf 13154902084) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 7305739408983605051434) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 92369916067880) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 7600878308063751618604) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916693) (lf 122610311200848) (lf 14295916693) (lf 14295916693)) (lf 2105589)) (node (node (lf 14161207443) (lf 1008923977362178134) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968695318) (lf 1008906378532159542) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139103053766813) (lf 103363488743436) (lf 139103053766813) (lf 139103053766813)) (lf 2105535)) (node (node (lf 103914386186381) (lf 954855485616750616) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150198956) (lf 138554572243056) (lf 138551150198956) (lf 138551150198956)) (node (lf 15638257863) (lf 120957688315946) (lf 15638257863) (lf 15638257863)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 3825541129) (lf 7822194198753371848744) (lf 3825541129) (lf 3825541129)) (node (lf 53331750412361) (lf 14764728412) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153054011731837160) (lf 891813886658396216) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 86321394720901) (lf 94568939323436) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154485265) (lf 113261241024556) (lf 3154485265) (lf 3154485265)) (node (lf 12618104422856248672278) (lf 6789068426640514777096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980599003)) (node (node (lf 954848892909928580) (lf 92368640737296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655833) (lf 116560715481146) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 97866467393556) (lf 1843423) (lf 1843423)) (lf 1056881)) (node (node (lf 270363) (lf 12214255640) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 891787499385962504) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 12348686392) (lf 132506789404841) (lf 132506789404841)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 11274879016) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 50033483997203) (lf 846774592856358962) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 1062952873400860732) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 1080971124630487086) (lf 9731956871) (lf 9731956871)) (node (lf 7583637521) (lf 8265105209906579554348) (lf 7583637521) (lf 7583637521)) (node (lf 104576584825608357357961242) (lf 129751499767816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792886373586534460)) (node (node (lf 31337759285257) (lf 783705504831881232) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393259) (lf 963886874261880904) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 7748461254658811691028) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 1826971) (lf 92369446043676) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 1004418175020449804) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 120959433146436) (lf 16040943787) (lf 16040943787)) (lf 3490127))) (node (node (node (lf 92918464454789) (lf 13086818328) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 7896161319033439420456) (lf 1417261) (lf 1417261)) (node (lf 8929206032956583854226) (lf 108864469598278) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023667) (lf 9003056051943247773766) (lf 2023667) (lf 2023667))) (node (node (lf 88520417976457) (lf 14228414548) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825623061) (lf 117659421818926) (lf 3825623061) (lf 3825623061)) (node (lf 68725718605909) (lf 7305793433487435923464) (lf 68725718605909) (lf 68725718605909)) (lf 9445872513900345131196)) (node (node (lf 12550627467) (lf 117657408552976) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 131955220676686) (lf 8389107771) (lf 8389107771)) (node (lf 7852630117) (lf 8117513229723985657876) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 6509830161) (lf 100066027552796) (lf 6509830161) (lf 6509830161)) (node (lf 57729796874309) (lf 122605479264276) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127590573) (lf 16375513168) (lf 139104127590573) (lf 139104127590573)) (lf 3473751)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 138548935098396) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 13288333382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 6936804531906789441586) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 927833893154439208) (lf 13624500363) (lf 13624500363)) (node (lf 3154468903) (lf 9297978762848117375020) (lf 3154468903) (lf 3154468903)) (node (lf 14832804037) (lf 1044950575089516626) (lf 14832804037) (lf 14832804037)) (lf 2007225)) (node (node (lf 7748434236364146507923) (lf 1135030262339436640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 117659958689846) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053717661) (lf 9395896332) (lf 139103053717661) (lf 139103053717661)) (lf 2056383)) (node (node (lf 103914654638221) (lf 837764092583575576) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 107764958093380) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 103366038880306) (lf 16577781959) (lf 16577781959)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 9297933724652820332584) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412305) (lf 15571083368) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663525096) (lf 1062950674377605176) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 6346382602072256233604) (lf 927836092177694764) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583686697) (lf 123156845821996) (lf 7583686697) (lf 7583686697)) (node (lf 14430134423) (lf 8559955857719852957704) (lf 14430134423) (lf 14430134423)) (lf 16846250203)) (node (node (lf 116558702747780) (lf 6715389541134645952528) (lf 116558702747780) (lf 116558702747780)) (node (lf 3825541145) (lf 138550948364346) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 108861583835156) (lf 1843297) (lf 1843297)) (lf 17249050849)) (node (node (lf 221207) (lf 117653516124184) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 666609717040283660) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241449) (lf 107764756545596) (lf 15638241449) (lf 15638241449)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 954870333050617872) (lf 11208417415) (lf 11208417415)) (node (lf 96218878664843) (lf 1080956277062434856) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020456222074355730) (lf 1004418177973239864) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566549) (lf 891820483728162884) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892706443) (lf 1008913531129298998) (lf 13892706443) (lf 13892706443)) (node (lf 63225610002451) (lf 9298239971626505338924) (lf 63225610002451) (lf 63225610002451)) (node (lf 121510733373595) (lf 7305676339897124077576) (lf 121510733373595) (lf 121510733373595)) (lf 139105067180253)) (node (node (lf 10330428900450345598984) (lf 8264925050528321617936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7010609527555859234970) (lf 1135023662652096584) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 846758099175309332) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 1564815) (lf 6715389547731715719196) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 1099000914021089292) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 111063962566726) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244369))) (node (node (node (lf 92368171745412) (lf 131954482479128) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926403964941) (lf 6862972516317008347180) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045651) (lf 990900782491205702) (lf 64327672045651) (lf 64327672045651)) (lf 16577880279)) (node (node (lf 87970662170764) (lf 15033720928) (lf 87970662170764) (lf 87970662170764)) (node (lf 7852154901) (lf 138550143057966) (lf 7852154901) (lf 7852154901)) (node (lf 53332555767837) (lf 7453376393276635529224) (lf 53332555767837) (lf 53332555767837)) (lf 9445872510601273245884)) (node (node (lf 1286173) (lf 138548129792016) (lf 1286173) (lf 1286173)) (node (lf 1024061) (lf 123159530176596) (lf 1024061) (lf 1024061)) (node (lf 16443580645) (lf 101166210285606) (lf 16443580645) (lf 16443580645)) (lf 3490079)) (node (node (lf 15100813457) (lf 7896044218846057807900) (lf 15100813457) (lf 15100813457)) (node (lf 12101532530700077023240) (lf 1044916484390510612) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1135039063399415980) (lf 134155183489116) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3178845))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 927827290380369948) (lf 1400995) (lf 1400995)) (node (lf 12175328519691862294538) (lf 14966669354) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 7305739406784581795878) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 954870333855924252) (lf 1812045835) (lf 1812045835)) (node (lf 103915460059277) (lf 7895990184446622285868) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672045637) (lf 122609103142986) (lf 64327672045637) (lf 64327672045637)) (lf 16577896681)) (node (node (lf 5570256915) (lf 16912769148) (lf 5570256915) (lf 5570256915)) (node (lf 1387141674337452052) (lf 8855401021365870575662) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 12839492372788973043740) (lf 8560280116893024223240) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1007711)) (node (node (lf 85837127663781805736280084) (lf 774704900767711256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 131955757547606) (lf 8389107757) (lf 8389107757)) (node (lf 1099008067021611204) (lf 129753513033766) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3309867))) (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 9298239962830412316700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717199) (lf 1564752) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194641) (lf 1098976173398556722) (lf 7584194641) (lf 7584194641))) (node (node (lf 9887652990688889487364) (lf 1080956280485314600) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 11543314476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416725) (lf 1044956066809110620) (lf 16443416725) (lf 16443416725)) (lf 1153056760913526968)) (node (node (lf 1677893637) (lf 1080943082922508304) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651925142) (lf 8855364996966898057270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763703452) (lf 6936804511016068513804) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1958079)) (node (node (lf 121508719730829) (lf 963864884028997656) (lf 121508719730829) (lf 121508719730829)) (node (lf 1441222253529727008) (lf 666607518017028104) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 62129453998121) (lf 127555295051826) (lf 62129453998121) (lf 62129453998121)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 127555698237606) (lf 8855220874082240544808) (lf 127555698237606) (lf 127555698237606)) (node (lf 62128917192721) (lf 16375513183) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 8560172059089269456956) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523460) (lf 963877534184423468) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3020234769) (lf 8043708252224643252268) (lf 3020234769) (lf 3020234769)) (node (lf 15101255893) (lf 103363220307976) (lf 15101255893) (lf 15101255893)) (lf 68727731888189)) (node (node (lf 5838921751) (lf 7822194185559232315408) (lf 5838921751) (lf 5838921751)) (node (lf 11585104750433446281258) (lf 14362001480) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101304993) (lf 127553281785876) (lf 15101304993) (lf 15101304993)) (lf 3187075)) (node (node (lf 1319063) (lf 14362001432) (lf 1319063) (lf 1319063)) (node (lf 116561454579844) (lf 1004406080392364044) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742763) (lf 120958896275516) (lf 7315742763) (lf 7315742763)) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 92369915805720) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082649227) (lf 119858042454056) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 891820484734795844) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549861) (lf 1098986069003206724) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973581) (lf 1597512) (lf 1140973581) (lf 1140973581)) (node (lf 133603213598867) (lf 7822257252446690033710) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 7453313342881852227592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224653501)) (node (node (lf 6107389979) (lf 9664266256) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 1135026961187029064) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 8560172037099036901396) (lf 1990851) (lf 1990851)) (lf 3408153)) (node (node (lf 2214830097) (lf 7895981168451274506268) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 882786897200971796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590572) (lf 134153707094086) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227987)))) (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1134992876326420508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 14966784056) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 7305793449980110340134) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 783718705078321192) (lf 9597722763) (lf 9597722763)) (node (lf 103365704237196) (lf 6863008545114027376684) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832804051) (lf 1062960569982378058) (lf 14832804051) (lf 14832804051)) (lf 16577798329)) (node (node (lf 12013707411) (lf 1008922877850550356) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 12214403126) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 93467883945996) (lf 123709890977949) (lf 123709890977949)) (lf 2105591)) (node (node (lf 86322065875085) (lf 783718697226534936) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 138553095848026) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 108863060230186) (lf 6912794663) (lf 6912794663)) (lf 3424565))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 774711499716657192) (lf 2751782921) (lf 2751782921)) (node (lf 1071978770998050958) (lf 14093639762) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107241) (lf 7748515317645549535288) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321394720907) (lf 819749701120606252) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 1008900880974020652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 76974940848136) (lf 1761367) (lf 1761367)) (lf 8255135803)) (node (node (lf 117108525670547) (lf 6346436645261274316816) (lf 117108525670547) (lf 117108525670547)) (node (lf 466999) (lf 954865381221662778) (lf 466999) (lf 466999)) (node (lf 778331) (lf 8560117989505461846028) (lf 778331) (lf 778331)) (lf 8658067553)) (node (node (lf 8117414157133615939724) (lf 11677319192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 860288693024784392) (lf 680003) (lf 680003)) (node (lf 13282128667113555558440) (lf 107764488110136) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522881))) (node (node (node (lf 4765048839) (lf 878294295977984016) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 8855256902879259574312) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 1004406082405629994) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880275) (lf 8560181066288524214332) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 1135014320024813612) (lf 5301723143) (lf 5301723143)) (node (lf 7583670289) (lf 8265096202707324796972) (lf 7583670289) (lf 7583670289)) (node (lf 15034138836) (lf 9127460872) (lf 15034138836) (lf 15034138836)) (lf 114852675792889672658419772)) (node (node (lf 14429642887) (lf 9297933711458680799248) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 16912449608) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 6936804515414115024916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391)) (node (node (lf 1269911) (lf 16912449560) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 1004413776973873164) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 108864805060676) (lf 15906726091) (lf 15906726091)) (lf 3359055))) (node (node (node (lf 79791760605864921497911300) (lf 107214061027352) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 7822347321140702724136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056162730178) (lf 1044942872669577284) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513980628) (lf 9003056050843736145988) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5435957261) (lf 138551552344136) (lf 5435957261) (lf 5435957261)) (node (lf 1089973376418857106) (lf 1080959575597318190) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555817045) (lf 7231970428395444469768) (lf 53332555817045) (lf 53332555817045)) (lf 139104664395965)) (node (node (lf 14698127515) (lf 1134986279256653840) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 117661569302606) (lf 8389107771) (lf 8389107771)) (node (lf 7315726437) (lf 945837291111841812) (lf 7315726437) (lf 7315726437)) (lf 3375389)) (node (node (lf 270361) (lf 783712101901647900) (lf 270361) (lf 270361)) (node (lf 57729796874311) (lf 1004411578487455764) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104396091621) (lf 14764703824) (lf 139104396091621) (lf 139104396091621)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 119857237147676) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 13154115652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 7305793452179133595690) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 107213658587176) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 7822239236948668891180) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134705007206611) (lf 127556167467088) (lf 134705007206611) (lf 134705007206611)) (lf 17248985273)) (node (node (lf 12013756563) (lf 1080981571400237142) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968597014) (lf 1080963973643829302) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139103322218709) (lf 107761535320076) (lf 139103322218709) (lf 139103322218709)) (lf 2056439)) (node (node (lf 121506572230797) (lf 1080956277062172696) (lf 121506572230797) (lf 121506572230797)) (node (lf 138551150198940) (lf 8855446078252865290324) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638257831) (lf 127554758180906) (lf 15638257831) (lf 15638257831)) (lf 3506487))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 7046897705) (lf 7895981175048344272936) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434569) (lf 14967079004) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124990184) (lf 7748524324844804292664) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 95117487743109) (lf 107213927022636) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583686701) (lf 116559775957036) (lf 7583686701) (lf 7583686701)) (node (lf 12618104422856248573974) (lf 6936642379230459625480) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980598971)) (node (node (lf 116558702747794) (lf 8264898028930557345808) (lf 116558702747794) (lf 116558702747794)) (node (lf 466985) (lf 119859250413626) (lf 466985) (lf 466985)) (node (lf 1827035) (lf 101165002326036) (lf 1827035) (lf 1827035)) (lf 1056865)) (node (node (lf 270359) (lf 1080963973643681816) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 945830694914506760) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 127555697705016) (lf 15638257833) (lf 15638257833)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 107212047974416) (lf 13355786375) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 927833887450136616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222141603906) (lf 1004406082942500914) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 1098981670956695612) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 954870335600754742) (lf 11745239183) (lf 11745239183)) (node (lf 925713) (lf 9298122878036193493036) (lf 925713) (lf 925713)) (node (lf 121510733439179) (lf 134149546344456) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245805)) (node (node (lf 84626873552489231146975240) (lf 95667175669776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 981901273039798344) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 8707691946493453205524) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 1237135) (lf 7822176177757792567324) (lf 1237135) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 990868890211549196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 127556503011396) (lf 16846250187) (lf 16846250187)) (lf 3539279))) (node (node (node (lf 756683911430455428) (lf 1335320) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094009387) (lf 8855392010868080934952) (lf 4094009387) (lf 4094009387)) (node (lf 8929206034056095482002) (lf 945864786217418822) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023655) (lf 1099005860212703312) (lf 2023655) (lf 2023655))) (node (node (lf 720655664502898824) (lf 14362632278) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204083) (lf 119858445107246) (lf 7852204083) (lf 7852204083)) (node (lf 51133398294557) (lf 7453367386077380771848) (lf 51133398294557) (lf 51133398294557)) (lf 9445872513900345000124)) (node (node (lf 14698111115) (lf 119856431841296) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 138552290541646) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 9002956945263654748180) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 794657) (lf 837755297430192156) (lf 794657) (lf 794657)) (node (lf 44535120437257) (lf 945837291984273428) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135039063399416036) (lf 120960372670546) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 8265069172313467502620) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 14966898758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 846774591849726002) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7453250302387237781643) (lf 927848736896958504) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154468879) (lf 837764093523214380) (lf 3154468879) (lf 3154468879)) (node (lf 16443482325) (lf 1044950569250971730) (lf 16443482325) (lf 16443482325)) (lf 2105577)) (node (node (lf 1220629) (lf 702640708586242064) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 119858981978166) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520916) (lf 127552744914956) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2023663)) (node (node (lf 121506840682637) (lf 94562832187416) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 115461539487826) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 107764085456946) (lf 16577781927) (lf 16577781927)) (lf 3440955))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 783718698971414568) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434513) (lf 15839256684) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 9002956965054864048184) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 927848737165393964) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 385041) (lf 131952938975276) (lf 385041) (lf 385041)) (node (lf 16577650887) (lf 91268592222216) (lf 16577650887) (lf 16577650887)) (lf 16846250171)) (node (node (lf 1237015) (lf 6862963493724590800912) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 9298167921729048674362) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695200) (lf 111060607123476) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105585)) (node (node (lf 221199) (lf 123151745351704) (lf 221199) (lf 221199)) (node (lf 97926681115941660810297348) (lf 12818939916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145129) (lf 108864268189756) (lf 16175145129) (lf 16175145129)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 963877532305375248) (lf 13355901063) (lf 13355901063)) (node (lf 129204361732267) (lf 1134999473396187176) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953392339) (lf 1004411581171810364) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936101522781798484) (lf 8560181070686570725444) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222791) (lf 107214866546746) (lf 11745222791) (lf 11745222791)) (node (lf 63225878437907) (lf 100067235512366) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407855819) (lf 8560054936911655288840) (lf 138003407855819) (lf 138003407855819)) (lf 139105067180221)) (node (node (lf 10330428900450345582600) (lf 8855220860888101011472) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227824150620029098) (lf 1008923970718318664) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 7305793440084505690132) (lf 1892547) (lf 1892547)) (lf 3293453)) (node (node (lf 1826959) (lf 774704902646890524) (lf 1826959) (lf 1826959)) (node (lf 1035945575865442498) (lf 12819005460) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1941613) (lf 13288210502) (lf 1941613) (lf 1941613)) (lf 3260753))) (node (node (node (lf 92368641532038) (lf 774708756574732316) (lf 92368641532038) (lf 92368641532038)) (node (lf 4094009357) (lf 783720897994670124) (lf 4094009357) (lf 4094009357)) (node (lf 51132995624981) (lf 990900776048754758) (lf 51132995624981) (lf 51132995624981)) (lf 16577880247)) (node (node (lf 87970662170760) (lf 15033172035) (lf 87970662170760) (lf 87970662170760)) (node (lf 4094107669) (lf 7822347324439237607470) (lf 4094107669) (lf 4094107669)) (node (lf 68725987057693) (lf 891787498379329544) (lf 68725987057693) (lf 68725987057693)) (lf 1056891)) (node (node (lf 51129505521685) (lf 8855364976076177129488) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094009373) (lf 131955623329876) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 103365233573926) (lf 15638241477) (lf 15638241477)) (lf 3522847)) (node (node (lf 319523) (lf 8264979100320919928860) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 1062930883168428052) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 129757942218856) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195229))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 954848888547246108) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 12819251250) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 828753596270444582) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 963877533110681628) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884139) (lf 8264925065921484406828) (lf 130304812884139) (lf 130304812884139)) (node (lf 51132995510293) (lf 945866978798223434) (lf 51132995510293) (lf 51132995510293)) (lf 2023669)) (node (node (lf 5570453523) (lf 1008919579315667022) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966112276) (lf 8855446057362144362542) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12839492374438441811996) (lf 9003056017858387312648) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 974959)) (node (node (lf 85837127663781805736280076) (lf 10469212184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 138552827412566) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 101166478721066) (lf 1892455) (lf 1892455)) (lf 3326251))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 6420241649148895789096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 778320) (lf 131405532684431) (lf 131405532684431)) (node (lf 8657969257) (lf 846777890384609336) (lf 8657969257) (lf 8657969257))) (node (node (lf 9887652997286160605194) (lf 1080971124227833896) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1071961176664260774) (lf 954857684640268332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206549) (lf 1062970465587028060) (lf 134705007206549) (lf 134705007206549)) (lf 2056315)) (node (node (lf 5704458261) (lf 6346382602065745772560) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651826838) (lf 8855401025763917086774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232471708) (lf 7231952416195958210572) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1827007)) (node (node (lf 6936696433977169445004) (lf 1008900880973791256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 12818907144) (lf 565315) (lf 565315)) (node (lf 13282160193960349040712) (lf 129754318340146) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440961))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 127554691580040) (lf 9297942731852075089960) (lf 127554691580040) (lf 127554691580040)) (node (lf 12396716473473078771784) (lf 16376389748) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16846332147) (lf 8707746011679214305340) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 1008900885470511148) (lf 1171471) (lf 1171471)) (node (lf 7583670313) (lf 8265069181109560524844) (lf 7583670313) (lf 7583670313)) (node (lf 1761493) (lf 107761266884616) (lf 1761493) (lf 1761493)) (lf 70926889558109)) (node (node (lf 12282159251) (lf 7895981161854204739600) (lf 12282159251) (lf 12282159251)) (node (lf 11585104750433446281242) (lf 14630469704) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1153045214564941984) (lf 129752305074196) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195139)) (node (node (lf 1319055) (lf 14630469656) (lf 1319055) (lf 1319055)) (node (lf 125357547602052) (lf 891817738975625228) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 127555966140476) (lf 7181262891) (lf 7181262891)) (lf 3195211))) (node (node (node (lf 40133852274697) (lf 107213658325016) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167055019) (lf 123156577386536) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953375891) (lf 945863680263340100) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549845) (lf 8117513256112264724548) (lf 16980549845) (lf 16980549845))) (node (node (lf 1140973577) (lf 123156241842248) (lf 1140973577) (lf 1140973577)) (node (lf 837769598262853778) (lf 11677532206) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 828737103596027912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224522429)) (node (node (lf 10537361555) (lf 927820693310603280) (lf 10537361555) (lf 10537361555)) (node (lf 499771) (lf 1080987063388209224) (lf 499771) (lf 499771)) (node (lf 1990819) (lf 9002893894868871446548) (lf 1990819) (lf 1990819)) (lf 3424537)) (node (node (lf 270365) (lf 8264916049926136627228) (lf 270365) (lf 270365)) (node (lf 44535120453701) (lf 1004410478975811604) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091627) (lf 120959835799626) (lf 139104396091627) (lf 139104396091627)) (lf 3277139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 113260167282716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 12819333180) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 8560172046994641551398) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 819747502097350696) (lf 10403029131) (lf 10403029131)) (node (lf 129754989961386) (lf 819749695013699628) (lf 129754989961386) (lf 129754989961386)) (node (lf 14295916741) (lf 1062972121162809418) (lf 14295916741) (lf 14295916741)) (lf 2023609)) (node (node (lf 14161191059) (lf 1080980471888609364) (lf 14161191059) (lf 14161191059)) (node (lf 11437233557518980268054) (lf 954863182198407222) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 139103053766869) (lf 97865930522636) (lf 139103053766869) (lf 139103053766869)) (lf 2105583)) (node (node (lf 103914386186389) (lf 92363808899096) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905906333) (lf 131956428636256) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040927463) (lf 111062083518506) (lf 16040927463) (lf 16040927463)) (lf 3359031))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 94569274638376) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998018190) (lf 14966997074) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 141303419347177) (lf 8560172056890246201400) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 95117487743115) (lf 878301994438541356) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154485289) (lf 1080958476085690412) (lf 3154485289) (lf 3154485289)) (node (lf 65426781003847) (lf 6789032397843495747592) (lf 65426781003847) (lf 65426781003847)) (lf 16980599027)) (node (node (lf 117108525670533) (lf 6420223621556246741008) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655833) (lf 1008908577555415098) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 9003056020057410568204) (lf 778327) (lf 778327)) (lf 1056893)) (node (node (lf 8117414155484147122316) (lf 1080959575597105176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 1004403881100640264) (lf 1614019) (lf 1614019)) (node (lf 13282160193960214593576) (lf 108863999754296) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 774708755769425936) (lf 9597689991) (lf 9597689991)) (node (lf 32438747504683) (lf 837761894499958824) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 1004413778987139114) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 9002902924058358759484) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 107214061240366) (lf 5301985295) (lf 5301985295)) (node (lf 335889) (lf 8855392013067104190508) (lf 335889) (lf 335889)) (node (lf 1794139) (lf 120955406614536) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 14429905047) (lf 6715398548333900709904) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 954876376337989704) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 7231952420594004721684) (lf 1892581) (lf 1892581)) (lf 3293443)) (node (node (lf 1269903) (lf 6346436651858344083484) (lf 1269903) (lf 1269903)) (node (lf 47834058006599) (lf 122604942393356) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 13153992772) (lf 15906726059) (lf 15906726059)) (lf 3440975))) (node (node (node (lf 79791760605869319544422404) (lf 100066497314840) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 8265069178910537269288) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043744303020015894674) (lf 1062957271447494724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 1044943972181082182) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 13826023502) (lf 5435957257) (lf 5435957257)) (node (lf 8929061901273685835922) (lf 113261375242286) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 846751502105542664) (lf 68725987057755) (lf 68725987057755)) (lf 139104127525053)) (node (node (lf 12550627475) (lf 113259361976336) (lf 12550627475) (lf 12550627475)) (node (lf 4094124077) (lf 119860592590926) (lf 4094124077) (lf 4094124077)) (node (lf 7852597349) (lf 1044916484390387732) (lf 7852597349) (lf 7852597349)) (lf 3391773)) (node (node (lf 6509830169) (lf 95667980976156) (lf 6509830169) (lf 6509830169)) (node (lf 44535120453641) (lf 909808494965243924) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057823917) (lf 15570108496) (lf 132507057823917) (lf 132507057823917)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 123155772080156) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 14966882372) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 8560172049193664806954) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 11275624488) (lf 11476885643) (lf 11476885643)) (node (lf 129754989961356) (lf 7896026213243641315372) (lf 129754989961356) (lf 129754989961356)) (node (lf 121510330785941) (lf 129757338239056) (lf 121510330785941) (lf 121510330785941)) (lf 2007273)) (node (node (lf 14161240211) (lf 1080983770423492698) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 1135007169977581622) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890928797) (lf 108861046964236) (lf 123709890928797) (lf 123709890928797)) (lf 2056431)) (node (node (lf 88521223348365) (lf 783720896249823256) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135011022429847708) (lf 9298239993616737894484) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040911047) (lf 129753781469226) (lf 16040911047) (lf 16040911047)) (lf 3522871))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 7046766601) (lf 8264916056523206393896) (lf 7046766601) (lf 7046766601)) (node (lf 44535523123217) (lf 15570821224) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753663541484) (lf 8560181064089500958776) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95118293082253) (lf 11544059948) (lf 95118293082253) (lf 95118293082253)) (node (lf 385065) (lf 117659287601196) (lf 385065) (lf 385065)) (node (lf 14430134471) (lf 7231790284410349322248) (lf 14430134471) (lf 14430134471)) (lf 16846315739)) (node (node (lf 116558232961156) (lf 8855193839290336739344) (lf 116558232961156) (lf 116558232961156)) (node (lf 466969) (lf 123157785346106) (lf 466969) (lf 466969)) (node (lf 1827031) (lf 103364025614356) (lf 1827031) (lf 1827031)) (lf 2105597)) (node (node (lf 270351) (lf 12482723864) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 990866691188293640) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 129754720993336) (lf 16175145189) (lf 16175145189)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 954855485617012776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438002440724053245970) (lf 846777891391242296) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 8707908141265799938108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 963870386754863158) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 8855446056262632734764) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 6789149491433807593480) (lf 121510733439131) (lf 121510733439131)) (lf 139105067245789)) (node (node (lf 10330428900450345598996) (lf 7822203192758487072784) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 1008922871206674504) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 9002839851673342902292) (lf 1876131) (lf 1876131)) (lf 3211529)) (node (node (lf 1564823) (lf 8855193845887406506012) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 1044912086343999500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 129755526299716) (lf 16846250155) (lf 16846250155)) (lf 3178833))) (node (node (node (lf 79174032212100) (lf 1597464) (lf 79174032212100) (lf 79174032212100)) (node (lf 3020251149) (lf 8855446054063609479208) (lf 3020251149) (lf 3020251149)) (node (lf 1744981) (lf 945864779774967878) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 9003002015344788996178) (lf 2023639) (lf 2023639))) (node (node (lf 720655664502898824) (lf 14631329882) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094058517) (lf 123156980039726) (lf 4094058517) (lf 4094058517)) (node (lf 68725718605853) (lf 882780299124572168) (lf 68725718605853) (lf 68725718605853)) (lf 9445872513899808129212)) (node (node (lf 14698373275) (lf 123154966773776) (lf 14698373275) (lf 14698373275)) (node (lf 499757) (lf 117661971955796) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 9003001981259928535060) (lf 7852564549) (lf 7852564549)) (lf 3408159)) (node (node (lf 10805813393) (lf 102265050841116) (lf 10805813393) (lf 10805813393)) (node (lf 57729259970569) (lf 1004418175557320724) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007368016167084) (lf 134154512400466) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 8855364982673246896156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644899552838074382) (lf 13557555274) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211049) (lf 882803388868755506) (lf 7584211049) (lf 7584211049))) (node (node (lf 1155085) (lf 963877533915988008) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 102266124582956) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832803989) (lf 1062964968028889170) (lf 14832803989) (lf 14832803989)) (lf 17248886969)) (node (node (lf 1677893651) (lf 774698303697911824) (lf 1677893651) (lf 1677893651)) (node (lf 135801968418967) (lf 123157516910646) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008927827197329564) (lf 129751768203276) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2023647)) (node (node (lf 103914386137229) (lf 11543085080) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 120959097626716) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 108863597101106) (lf 15503777959) (lf 15503777959)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 95668786282536) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192777) (lf 15838576735) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679251) (lf 8707908139066776682552) (lf 7852679251) (lf 7852679251))) (node (node (lf 774698310208405636) (lf 954857689941966892) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 925743) (lf 138550008840236) (lf 925743) (lf 925743)) (node (lf 14430036119) (lf 93467615510536) (lf 14430036119) (lf 14430036119)) (lf 16846119099)) (node (node (lf 3691192343) (lf 774698305577123856) (lf 3691192343) (lf 3691192343)) (node (lf 12416630952) (lf 9298239979323086733370) (lf 12416630952) (lf 12416630952)) (node (lf 106390194929471084095471648) (lf 9932767252) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2105569)) (node (node (lf 778267) (lf 131948912115736) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 9396019212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461608) (lf 111063291478076) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 1008913528579162128) (lf 13356032135) (lf 13356032135)) (node (lf 102815948431499) (lf 113260972589096) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361361107) (lf 1004413780195098684) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549875) (lf 9002902928456405270596) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 12483584058) (lf 13892706439) (lf 13892706439)) (node (lf 102816619585683) (lf 7822239238048180518958) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 6936804508817045258248) (lf 120410684874907) (lf 120410684874907)) (lf 139105067049149)) (node (node (lf 1269787) (lf 100065222246416) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1080981565829988424) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 882786896194338836) (lf 1892515) (lf 1892515)) (lf 3326221)) (node (node (lf 8191210140627507527822) (lf 94568469331996) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 963883583311200390) (lf 9932890132) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930605) (lf 120959567364166) (lf 68727060930605) (lf 68727060930605)) (lf 3342673))) (node (node (node (lf 92368641532036) (lf 878296495806578716) (lf 92368641532036) (lf 92368641532036)) (node (lf 7315365933) (lf 95669054717996) (lf 7315365933) (lf 7315365933)) (node (lf 64327135158341) (lf 1004423676470984774) (lf 64327135158341) (lf 64327135158341)) (lf 16577781975)) (node (node (lf 87970662154376) (lf 15033983072) (lf 87970662154376) (lf 87970662154376)) (node (lf 7852236857) (lf 7896161322331974303790) (lf 7852236857) (lf 7852236857)) (node (lf 68725718556701) (lf 8560181037701221892104) (lf 68725718556701) (lf 68725718556701)) (lf 1056887)) (node (node (lf 51129237020685) (lf 8855391997673941401616) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107757) (lf 138552693194836) (lf 8389107757) (lf 8389107757)) (node (lf 16443613413) (lf 108862791794726) (lf 16443613413) (lf 16443613413)) (lf 3162407)) (node (node (lf 352291) (lf 8855274910680699322396) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 12819152934) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135039063399366828) (lf 134155988795496) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3244381))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1008892084880998428) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 14966734898) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 8560118003799113007142) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 774711505823563816) (lf 5033271307) (lf 5033271307)) (node (lf 130303739125901) (lf 8855220876281263800364) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327672045589) (lf 1004418179181199434) (lf 64327672045589) (lf 64327672045589)) (lf 16577896633)) (node (node (lf 10134659219) (lf 1080977173353726030) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460931514388) (lf 9298239972726016966702) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 123709890978005) (lf 81373255860236) (lf 123709890978005) (lf 123709890978005)) (lf 14093889000144529899614)) (node (node (lf 85837127663780156267462668) (lf 1008892084880637976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399599773) (lf 123159932829786) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047274567) (lf 103365502009386) (lf 7047274567) (lf 7047274567)) (lf 3457325))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 6715389554328785485864) (lf 1384489) (lf 1384489)) (node (lf 1071978770998051014) (lf 1826896) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584161873) (lf 7305793459875714990136) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887652997285959254020) (lf 783720904101576748) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 963864884029227052) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470204565) (lf 1099000919389798492) (lf 134704470204565) (lf 134704470204565)) (lf 8389615707)) (node (node (lf 5704491029) (lf 6862891436130552741904) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 8855446061760190873654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7305739392490930634764) (lf 1826911) (lf 1826911)) (lf 9445859000902036996286)) (node (node (lf 8117288054694580748428) (lf 1080958476085461016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 9127583752) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 134152364916786) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473729))) (node (node (node (lf 2617319431) (lf 107212047581200) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 100066832859176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12396644407632502259728) (lf 1004403883113906214) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16443662547) (lf 9002893916859104002108) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 1008913530458210348) (lf 5301739535) (lf 5301739535)) (node (lf 368657) (lf 9298086849239174463532) (lf 368657) (lf 368657)) (node (lf 1843415) (lf 108860778528776) (lf 1843415) (lf 1843415)) (lf 68727329366109)) (node (node (lf 14429642899) (lf 8264916043329066860560) (lf 14429642899) (lf 14429642899)) (node (lf 11585104750433446215706) (lf 15033172040) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 876647) (lf 134150351650836) (lf 876647) (lf 876647)) (lf 3219847)) (node (node (lf 1564833) (lf 15033171992) (lf 1564833) (lf 1564833)) (node (lf 1026937276495052932) (lf 891789698409218060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 129754989428796) (lf 16040960235) (lf 16040960235)) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 94568939094040) (lf 40134926016521) (lf 40134926016521)) (node (lf 6862972516324592599178) (lf 131952670539816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092909203) (lf 990899676537126980) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443547861) (lf 9002956971651933814852) (lf 16443547861) (lf 16443547861))) (node (node (lf 1140957193) (lf 123158389325896) (lf 1140957193) (lf 1140957193)) (node (lf 1089973376620322978) (lf 954858784151896110) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 7748461248061741924360) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139104664527069)) (node (node (lf 10537361547) (lf 954842291477479440) (lf 10537361547) (lf 10537361547)) (node (lf 4094124077) (lf 1135030259721961544) (lf 4094124077) (lf 4094124077)) (node (lf 8929278100447367282850) (lf 891794095449096212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490073)) (node (node (lf 6509830173) (lf 8855211860285916020764) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 891817739512496148) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057873069) (lf 127556905664586) (lf 132507057873069) (lf 132507057873069)) (lf 3293523)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 116558702215196) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053955576127045770) (lf 14966816828) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 8560181054193896308774) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 878301994170105896) (lf 11476770955) (lf 11476770955)) (node (lf 129753983303820) (lf 100067101294636) (lf 129753983303820) (lf 129753983303820)) (node (lf 16443416787) (lf 122609640030288) (lf 16443416787) (lf 16443416787)) (lf 17248985321)) (node (node (lf 12013723795) (lf 1135023667417153620) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968695334) (lf 963870381587365942) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510733455517) (lf 101164465455116) (lf 121510733455517) (lf 121510733455517)) (lf 2105567)) (node (node (lf 121506572230805) (lf 11274616856) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916332482716) (lf 138553498501216) (lf 103916332482716) (lf 103916332482716)) (node (lf 16577798375) (lf 11409162282) (lf 16577798375) (lf 16577798375)) (lf 3408183))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 7600833269868454576168) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 14765514844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837160) (lf 9002893914660080746552) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95118293049483) (lf 837764099630121004) (lf 95118293049483) (lf 95118293049483)) (node (lf 385069) (lf 1135001672419442732) (lf 385069) (lf 385069)) (node (lf 65426780905495) (lf 81372987424776) (lf 65426780905495) (lf 65426780905495)) (lf 16980599019)) (node (node (lf 85771907383428) (lf 756683907067609104) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655849) (lf 1135009369000837178) (lf 3825655849) (lf 3825655849)) (node (lf 778319) (lf 93468420816916) (lf 778319) (lf 778319)) (lf 8657969249)) (node (node (lf 8117414157133615890572) (lf 100060390408216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 882780300131205128) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 111063023042616) (lf 16175145191) (lf 16175145191)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 878296495001272336) (lf 10134560903) (lf 10134560903)) (node (lf 58827026554891) (lf 102265856147496) (lf 58827026554891) (lf 58827026554891)) (node (lf 50033618231379) (lf 1004418177033715754) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 1044938474622943292) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 11678277678) (lf 9731956875) (lf 9731956875)) (node (lf 925737) (lf 9298113870836938735660) (lf 925737) (lf 925737)) (node (lf 51133398278219) (lf 127552476479496) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672121417788)) (node (node (lf 963870385950048390) (lf 6862972500923845558288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399583387) (lf 1080977167783411784) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 828743700665794580) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 1564827) (lf 756690504137375772) (lf 1564827) (lf 1564827)) (node (lf 47833655336967) (lf 945832893937762316) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943819) (lf 115461874925636) (lf 16040943819) (lf 16040943819)) (lf 3457359))) (node (node (node (lf 92918464454791) (lf 107214597963800) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 8855364989270316662824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 909835982755938374) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 1098987168514834502) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724190736521) (lf 14227767331) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094107699) (lf 116559910174766) (lf 4094107699) (lf 4094107699)) (node (lf 53332555816989) (lf 8560136001704948105224) (lf 53332555816989) (lf 53332555816989)) (lf 9445872513900345131228)) (node (node (lf 14698111123) (lf 116557896908816) (lf 14698111123) (lf 14698111123)) (node (lf 4094124061) (lf 123159127523406) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 1098959680724140052) (lf 7047258181) (lf 7047258181)) (lf 3440925)) (node (node (lf 270353) (lf 7822203199355556839452) (lf 270353) (lf 270353)) (node (lf 57729259986953) (lf 1004413777510744084) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091565) (lf 15838576720) (lf 139104396091565) (lf 139104396091565)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 131951865233436) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523139655) (lf 13289119814) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 8560181056392919564330) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 13087604776) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 8264961094718503436332) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 990907373118521426) (lf 134704470319253) (lf 134704470319253)) (lf 16443580601)) (node (node (lf 14161436819) (lf 1080987068958376032) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 116560447045686) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 111060070252556) (lf 139103322218653) (lf 139103322218653)) (lf 2056415)) (node (node (lf 103914654638229) (lf 819749693805658136) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150084252) (lf 9298240000213807661152) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040911015) (lf 101167015591986) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 8855211866882985787432) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192783) (lf 15570108511) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541480) (lf 1044936275599687736) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 95118293049477) (lf 13087637548) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154452497) (lf 119858310889516) (lf 3154452497) (lf 3154452497)) (node (lf 16577650899) (lf 7305577260705321746440) (lf 16577650899) (lf 16577650899)) (lf 16846315707)) (node (node (lf 954848892909928580) (lf 6420241635954756255760) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825541145) (lf 131953878499386) (lf 3825541145) (lf 3825541145)) (node (lf 1827023) (lf 107762072190996) (lf 1827023) (lf 1827023)) (lf 17249050865)) (node (node (lf 778273) (lf 589848) (lf 778273) (lf 778273)) (node (lf 11953940565910847266882) (lf 1044909887320743944) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132506789388457) (lf 134152767569976) (lf 132506789388457) (lf 132506789388457)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 927848735286345744) (lf 13355835527) (lf 13355835527)) (node (lf 102816082665643) (lf 1008898681950765096) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020455122562727954) (lf 1004411580903374904) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 9003056046445689634876) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 963877534855512118) (lf 11745222795) (lf 11745222795)) (node (lf 3959873587) (lf 9298167914032467279916) (lf 3959873587) (lf 3959873587)) (node (lf 138003542139083) (lf 7231889363602151653384) (lf 138003542139083) (lf 138003542139083)) (lf 139105067245757)) (node (node (lf 10330428896601853558792) (lf 7895990169053459496976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260044443) (lf 1080980466318344264) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 7231970434992514236436) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 1826967) (lf 6420241642551826022428) (lf 1826967) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 1062926485121916940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 134153572876356) (lf 15772246187) (lf 15772246187)) (lf 3211601))) (node (node (node (lf 756683911430455428) (lf 123156241842200) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315234859) (lf 6715398563727063498796) (lf 7315234859) (lf 7315234859)) (node (lf 51132995625029) (lf 1004418178912763974) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023607) (lf 9003074085033454960744) (lf 2023607) (lf 2023607))) (node (node (lf 79724123619464) (lf 15033172003) (lf 79724123619464) (lf 79724123619464)) (node (lf 7852236851) (lf 131953073193006) (lf 7852236851) (lf 7852236851)) (node (lf 68725987057749) (lf 8560172030501967134728) (lf 68725987057749) (lf 68725987057749)) (lf 9335178535360133824700)) (node (node (lf 8043618171440365453450) (lf 131951059927056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 499741) (lf 119860995244116) (lf 499741) (lf 499741)) (node (lf 15906709733) (lf 93469628776486) (lf 15906709733) (lf 15906709733)) (lf 3440927)) (node (node (lf 15100813469) (lf 7600896313666168111132) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874249) (lf 990873288258060308) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080994218402152620) (lf 127558113624156) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447522) (lf 8855392004271011168284) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 13556768842) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 891810588123512882) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957921293) (lf 1008898686447255592) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 7822257251347178405932) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416773) (lf 1062972121699680338) (lf 16443416773) (lf 16443416773)) (lf 2105529)) (node (node (lf 1946361877) (lf 783705503086870544) (lf 1946361877) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 131953610063926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9298167940976811344028) (lf 134149814779916) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2023615)) (node (node (lf 121506572181645) (lf 927836086473162776) (lf 121506572181645) (lf 121506572181645)) (node (lf 499769) (lf 127556167467103) (lf 499769) (lf 499769)) (node (lf 9076870068535266164902) (lf 11946033202) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 7600842277067709333544) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750363153) (lf 15839518828) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 7305793462074738245692) (lf 7852679219) (lf 7852679219))) (node (node (lf 774704907479523466) (lf 954870334929666092) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583686673) (lf 7822347323339725979692) (lf 7583686673) (lf 7583686673)) (node (lf 135804116164807) (lf 97865662087176) (lf 135804116164807) (lf 135804116164807)) (lf 9298289549712696230074)) (node (node (lf 5838675991) (lf 94567664025616) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 13825065032) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450596896) (lf 115458653700116) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 17248952545)) (node (node (lf 10551960966120767406094) (lf 13825064984) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 125908377182341) (lf 14966423564) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 12617121852) (lf 1925227) (lf 1925227)) (lf 3227975))) (node (node (node (lf 7305658333200028598407) (lf 1080953530431176720) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 116559507521576) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410819158163) (lf 122608163618876) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 945863679390908484) (lf 16443662549) (lf 16443662549))) (node (node (lf 13892968591) (lf 589859) (lf 13892968591) (lf 13892968591)) (node (lf 133603213631667) (lf 8855256906177794457646) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 7231952413996934955016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304224719085)) (node (node (lf 3959660571) (lf 8855256889685120040976) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 1135024762163740744) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 7748515297854340235284) (lf 1990891) (lf 1990891)) (lf 3326229)) (node (node (lf 1318945) (lf 7600833263271384809500) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 14966489108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016824881924623630630956) (lf 127556637229126) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162451))) (node (node (node (lf 1138699) (lf 837759151358033948) (lf 1138699) (lf 1138699)) (node (lf 7315234829) (lf 7600842279266732589100) (lf 7315234829) (lf 7315234829)) (node (lf 46734814781461) (lf 1044943972181205062) (lf 46734814781461) (lf 46734814781461)) (lf 16577781943)) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (node (lf 7852204053) (lf 8265096203806836424750) (lf 7852204053) (lf 7852204053)) (node (lf 12839492374438441861204) (lf 8560199052099731406856) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1056863)) (node (node (lf 51131384569877) (lf 8855401004873196158992) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 119861129461846) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 11140726822) (lf 15906676933) (lf 15906676933)) (lf 3326247)) (node (node (lf 417827) (lf 9297996768450533867548) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 14966636582) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 134156257230956) (lf 1957999) (lf 1957999)) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p29496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109e29b8426885b14dc216432187360c82192c39b06490c9e1cd832688d70ecc235436187320d821adc39906b50d661cc835884470804111421f8402087a112c201044909b6101826c85cb081417242e9840a0ba2239c3b308e511b61d9846c843b080410e43e1875e0f82260c53509810c7e1cd831e86470e6c19142ed840a0bb2173c20505cd0bae10282ea84df080c13743e3875e0f8a1efc3af07bd0f6e1d783da87bb0ebc1ee440f8762103a208c3b1082111c61d9847089cf14cc27344e38a66138a270c53309c1139629984e49d230ec474845458a6215127c1c3af1f053d761d98f5c9e87080c7a141af840a06ba768c39b1da11f2602087c8894f010c2534f9d8c1618da7cdc0fb00aa08827ccc1551f2f201c3b2c8310ec93e5608681368eeb1dd40df4f93806e0eea3c8c8310f213e4602a81dc9f1f182c3184f8d82d206927c5c7b710593e2624e81329f0f166c2c986a2879315fc1e44f858bca17ac2b34f8380ba16741f14f81840a1acc35682ec9eff036c06b802887770e941dd4f7d8ab6007c1104f7b8a521ccc29d446f876611ba7bcc39d01a63b027bbc1e506d2057c0c14e65890239927bac173019e07727b9c1630d56113c2684dd18d660d6a6a0cd411b9e34dc23d8dd08a7f14a429f43c7807a0f1a7b8c6070c0a159a73ac52903ce13e429d4e699aea39a423f8e7488df194c2374f6f82ce02bc0d24f6d8e6e17bc378446f822e11ba7b5c3b10bae159a1aec39906b91e163cf87849ed304342384f67802e007c0394f659eb63d7a7b1c01b00e53d86176802904c605c41af4f5f80a2088a7aec5330a6a11aa7adc59b0b2e1c9a7acc25706b53d5e1d9810d08dd3d56359835c9a833d5469f84771a813d56242847f1be53bae39b8eea9ea70ecc2374757903a20043ab4f51807601e27a7c325029201e27a6c3af0b220f7a7a5c2010b26087a7a4c54b041a1d4440a435f87320d7a7a3c3990d660d7a7a2c16903553d0e2eb809904d93d060fa80b501f10aa61ce82a89e7f15bc2d54f3d854a3cee309860f0acd09560fe808504a91e0613c87809e730fd42b783ba9e6f03ac0768cac9e6b2e245c884ed17193cce1cc86450c920d82798c0351e553cbe1cc86450c920d6a796c1fd01120952795c57307791e062b985c3074a07f4042803504aa1e041de47b790021eda3afc79f0ebd3a762ce8e9c9e53049c0c14f278aee164c77f442b8a6203542154f2581a603e2791c72d07451be605a80af0df201540144f21874a15cc1dc4f1f81d225d278ec5771ba93c6e77f87350e4d3c661d785370a6a0f8a78bc1f901853c56345869d0e4d094e044825281fb2ae42ee8b8e81ef03f40e280f69e27035407a4f118ace19742f94f0f822e11ca3aac7550f613c3601883b89e170ebc02b80df07c53c2618a8e9c9e0f00a475082e106453c16048840c9e0714d42fe802902ca0772221c443086e25b2780c8050edb20e43b64eff8d5e1ab42b340c381a603ea05fc0bf0022030a110c20104413bf6048840e9d3b080474e4efb8d62144437a4eb98a6e037c75c4ef98122104277bc6b508ba138a77ac0d301ed3bce3d4880b901a202a778c03f1d6a00a2777c6ab02c60d12776c3990d763bae30287269dd314cc1cc86bd0e4d0f1602183c49dcf199437941af8ca6045c17441ad835a07040d74755906a1d52772c60b0c693b8e35987269dc31cdc3774edf84e2030276ec7eb107e1d8276dc5530a9e104276cc6c70bc53b5e01680e901453b562e085e09da70d3c0ee4ecf8f66208641788208333066407880b88f033b3c3c04ed18d02053419147c38f863b3e41987ae9d9b15d401b848907793b2e316862b0e4d3b26341868f0e4d3b1e0be80a89d8b182431a4ec3838a070c154871b06493b0630582a882731ac427141338272004c099407d995609fc668407b80fa003c03d4ebf8d123af634d87269d770ec475d46399d6a04ba319c6330e1a18e275dc5d70132103a75ac109020e07723beceb50ef93ae630a842a854f0e741534e818a6e185421746f98316065405781dd020e3a0237bc6f70e121be2740c201017600a40c581951d013ade02d80289d2b081474a477f8a6e10aa3a8c7510efd1eee41987c28e871d0c3dd4005800a00042c4820a9d6b20cc40b44a7875a129a3f2c5c30b8236323a5c74b0fc9001e00380011033161c1ea47478e8e20623dec7470f793ace1d684a107853ac63e3882f0fc51d3e3a787829d5f15e42bd8dd6894f160425347c9875a15ec1e244a7894e0f1a151c39d05451d3e3a787c89d5b1284755c3ad078d3aa6689857b1a353a9e419877c9d4b0eb41e24ea3821a124409b45fd828e052c01445f98bfa153c2fc4ea1829205140144e9f8c6a15dc31b4e9d80ba088a74dc10b05d13a66037807100513a5e6ff827f1a3d38f631386231c793a56085864905d13a4e0e181cb03553a460b3816b08213a360e281cd03553a2e100855905be08926cbcd971d1a3a2a747cdb11b7e0bbc6cf4e8d9d1a37226cbcd9705fa0bbc6d34e8d85e63662745cda91b2f36dc17b8d96929f0af4169894e9cab188c3138e549d0b3a147438e89968e110c4b14e87887a10cc5b74e85971a25dc21f8b489d070154740c05903b939fe02083c89cfb00fc09b4e7b9cf639f40168d069cfb32bc73dc02f006632aa73cc1f30745) (ReplayFast.packedGroup 6 0x1e643d15091811e423e2e6826aa11b09ac049808f01f1407e1c5901ea11705a47aa505d82c213cc794502ba0ba06120f1c1692055039606d82190551038e0af81e301ca060407180e70ee61d940a940e58ede1dac3b2874d01ca054a83dd07b02de0b92106c0470419422638a84e2a10f0a142fc50678c2a419a842c06502b141ee0d7907b05cd420e2ea826ca1031a9c36747678ece1e4a83fc155068a1e643b14fcd9f9a062283ed05d030541ee32884e2a0f300ec03a5077828a0c7a83acf3900e941ce3e78808a0e3059409581a6a0df0b5c777506d82160b92835c53b1e7a1b327a7c72b1e9d41a61d983b109c1419e06f82a8a0cb19bc18850639d723d0c7ba4ffd803604ba7d4c659024e35d23e9cfa903011f367fe87cc8eef1ddc3e95061839a1dfa82fc70b0e1a414a82ec7710f39416e3b28772a0b309641535057840e092c1525055839a1392828c20f054a0a8c38d9050a0a7083c154905183a60c927bac0df1ee9413e3ae87b8a09b00343c1504b8b5641263a387b0a08f0a1c772500b83ee402a822c0410791410e75a8134a0330e6480c504180763ce4014503f9e7a14ea81ec1cd01f540ee01e83c2a07317bc31a503782d6142c0d55035821604d2819c7710f513eee39c8fbaa0631c547e8502f84320b74014502d82ca059c74c502b84ae3d1a814c0ab204f02c4781500d82be4032812c16502ce00a2811c16d03b940361b9900ca04304f40ac501f82d23d1a80ec165025606a27cbc53f1f2e056a80dc6790e4d406635b835d0c9b1934393501182d2404280bc05300e9405635d835ea027095c7e881cd1e8d0fe640387c107f114f627d872b0a79404612b8fd10e2a0d7a807c15f201b1aa41a3500b8e7e1512804c5cd04d1401e0f987330a7d4016367900390561e8a800c20f064a074c7604fff849a0d1a3e8c7d110293ff63f784b29f6703140dd8fb29ff707c40328ff98a7e3e5c0ac4ff780820f0a7fac2a30552183c1364ff380c203ea2ecc25b0bb13fc603880b301ed3fbe1d18fa702b13fb675083249fd7033420d4fe98d7a139a7f3c6331fcb0a2407b4fe38bda159a7f0c0b3015a00a27e7cfcf09813f7e1e6866f1fbb050c2594fdb8aa20ba27ecc03f01753f5635b8fd49faf034407d4fd582da0b8c1b04fd381a63f4612b82a69f9f06bc1b04fcd8ede1d940aa4fcb83f23f2606a80fa9f8f058c35583469f8b09bc1474fc381a63d027e0c05104413d3e7a7853c9f7f164c1104fbd8afe0f027ddc1f70a2e15127dcc60108313ede2ce83e09077073407a479f8f3e20ea7dac12103053ece1a3824b054d3ec63d4880b0a7d1e9e06982a68f0f1e1c3d34faf81a63e827d6c09101813eae30083cd08353ea63b687629f4f1d9c3d44fa5879a0fe27d1c0d304ae3e8630582a69eeb18541534f738b263d7a7b2c57b07813d863a587b49eb31a9c268470790561c1a7a7c6cf1e7b20ac402477b8f0a1dea79cc04d009e07723bcc00d0ef13cae304842c80e700640394f278c1218ba788ccaf0902334a786c0d705453c1e30582a49dd71e5c1a24ee7822e194c1754ed98eca0562763c09d01ed3b0e1028f608df300fc37c484587363c1a421c57d1e2121061cd8f4e907f0e7479e483d84023d9241cc0331d8d15c62b88ed8906f14cc7ba48358a563dca419c0311e7120c63578eea905f0e747ac482984023c9a40cc3a51e5520361d28f0c84a717141294801838e3b0a3fbc3a71031066601c81988f5b1cd4773425183fa094229ec5290a790f461d383d087af0e9c1eb420d83f60832105c1fb041510061d4840087730e941dc43b7874a0eda1dec3a5077911561d5845487a70e9c1e943d5874e0f52229c3ab08a511661d58458883314bc20c47778f5a1dda3d5c7ad0f551e563d687948ed31eb43b441bf901a06fa3b8c80d0ee11f4640687d08f3f20343fb4767901a1d9a3aec79f0eb91d663cf8758801b2004006475b90021d6a3f3c8010fcd209e41488268f9f20a43e7478790521e1a3c5c8310f151fbe41887ee8f8320c43e0482b907220da3fac8390fe91e6641c87988f1320e43c44811907e20423a6c83f0e991fae41f87ea8f9720fc3e54797907e1e5a3c6c83f0f192096412882a8fff20943ff47fd905e1ff23ecc82f0fb11f1e41787c68faf20d43eb454b9066152a3a0c8330e811f7e41987de8e0f21043834815908a1c1a409c8430e0d204641e87068a9720442a5477b902a152a3bcc8130a9506fe3bc81be8eef1dec0df47738eee06fa3a6c773037d00363a6800c8e931d2400647458e8a00323a0c7410019134629584d0896314b425844b38a5a12ca20ec52f0839106e297841a87ff0ea41ff44038752100a1fec3a907f9115e1d584568a7714a429d43c9875a0f227bdc1f31ef537461cc8dd0878f0eb41e341398a6604e27afc2011ebd39fe1d68e7e9ed7080c7b54f5587323d527b4c3b31ed13c762bd8f1c9e1316747844f2d8b8a3cb2782c3b11e093c3e3298f0e9df30ec477c4ecd874a3b3277ec3b11df90f161d683c49def14cc77b4ec1873a3b027cfc0411d493ab62bd8eac9d67010c75942a5873a0a92155c39d055510be29b842e84cf080c133426b840609aa134c20304d1137e29984de87870eb41e143c1875a0f02209c3b1082510361d8840c88170ec42054e9b840a3a6a214c5370851)) (q (ReplayFast.packedGroup 6 0x2b6e6028bbb00da0e641ce828318020a6456d8ae090470be4620425190460e6412890f10722300436086e9187615cc2e182770bc509463c1806d04e20a241418c3b1802170c14c825115b701b41418c0105320e6c1ce82d715b52b768948c2908ea0e6456e8c2f03460e4c3758c4109122f6c0868e7ca25311f4883c699188120b65dd8399105a441c894912b185211fc5ed819d072544ae894910707322b741c981a3185d44a68948c04a20f3014883912985de3032883cc05220e30a456e8c2f0dd60bcc6204add890a2f6c01f8adca20f11f423b8c410dd630ba56ec19d1d4520b66028bbb105a2f6c036830b07320e6c1ce82ef05e63034620819d07260e3c1418c010532199456e482d85e2301231dd1291776441c6148c1107320e6c83682e717b618ec3248c41225644b41c9839103460a244168c2f0d8e30ea896cc41185230445ed86c1105b11fc896882d0cb544b63db8ecca25731045ed8301181944a68948575182144a61cc839b21fa3102892c013004202ea88dc399072202d41c945718b8615c2796c4cf08052e962c38ba497fb01ac3ab85a8974b0fac31385a885db161c2d4421d87320e74891406d97fa0bb4036821c8eab0674060406d80da1a54620406d9e5a0e6c1ce8f4b044e08f488d9125182215d460b8ba517b60fa40188151091201b43aa83baa24b30441cd839d0b26089400d8019008a003c7a58227047608f488d91250aea2e94894912701c244ac0738bbaa257195c1cc839b0176067484a512987d2305a893c03107761d54035512588ea04d2891c295051617341374f2d87360e747a5823b18111dee2e2877b1e59412e2ab85fa9f1700c43ac87b907710876176821d186a15bc608421d85da08745fe4c998576289263cc5570be52f9e2e58efc843b2f9c10e4c7387360cf2036c04900d92f9e6088be7223630d460b8c0507ce32646048c73174a00c48258c410c7e0be417b8bdb181a31e436086ed185e120c7c583ba98f30e641c9839102f206840ce8271050a30bc5dd8c01090631e41dd504ba236305c5f38c05186a0f9c64c86991811125e323810d092e3d4a64cc39905e60bc41778c4117b630343748393072205e40ce8271050a2eec6008035077231e682790fa98e708e4871421d843a30145f3c39907360e745e2c2e705ca156400d8224843b087461a42db811e09ba16cc0850145087610e911b0e461c441ce8c11174a305c61d83e721c6161c11386310c4216a440d882105b230742e08af7055e178216ccbc51802170c13b85e0843b446c1cc839b073a2f9c113821d043e304460b8c3b008a00642ab858500620fd41378c0105b2307420784150fee1d0c3d7880c85b3170c1d281ff07320e6c04483b90f5e152c3a082db05b22c225f3d11b182e30445f383ef10192f9e2c383ef20952f161cc839d1653175c04c826e87431d1c31085a885db2ff41d08581073a0e6c2a682250732154400d82ed001e0f0c6208c0509420be45ed43a187423a9401e8ba4902b1714200479392a60af44bb43a197ce14b45fe911b07321c8c0ec81c7039e0e6c1ce83c51f3e3a941e0800f0022123424c911d044a069c2ab8593082210bc60e8bc519322ca45728b0b168a280459f866f0286058c35581e50c061ef43c98815074240aa5e2c1c7039e069c63c8c73178a32862678a1299330f341f78b6d1932133c6504be797ce0f02890c41712d92f9e0308bfd223607540ec81c70e3e123426089c31f3e2d0c03280f312e12f165e28be702fa31e23dec52f019a06fa3a2c7bd0e89447e24c8544a23b1c640e7848d0932138a88dc39b073a44662ce805d0449445e2e58ef8a22b006405d43d18b0e0f42889c4d31df1444625a910f80a60f82886c0890b8a100a885c5810781442624c83c8a20f0e641cd81170ca60bb2882c5cb0be5440e2bd90e89d5b010c75651018d8217ca878c399073a43c287fc399073a402287ec64905cd43ee04280a6a1f3008409a50f7807643b287ac19f1cf943ce32386e70cd543c604782669e7f0f9c2c38f3e9eaf12d47ab50ef892e43b60868134a1d7160424f83c6a1d300f475250e78dd20e42872c33d0d45438e1cd839d00a20872870c3791e4520463548810a1bf0dac0a1866f05ae0cac1888f230f1a1e8286ec55907be436286dc20304020a9286cc4670981435e39d85bb0c611936328864ca1ab1aa4367505980523dfc82c50d38b023e7a868c73f219f07e42a250cd854e0aa412d82130acd432e385871b0c613ade0ee81111d6d43260ba86bd09c541ae395906aa18f033c0688028a18b057c3548344a1870e247a350c183e210fc29f502b8cde050c189418589f606123cdc7910f35403e0af83732056403a85fccc1046a36ca778c08f04063bc285ec08f0181287621e8431143942ee21b8a08a17309fc68d50b784fe343a07ec0fd171942d60a684c09e9f1a9c7a750b383da05620b2c13d027e2a5208ac1650349044608a811103b942c601e8078a15f272c27d8984a15b06ac7a2816704d942ae09e813f163142a6008801900f13fe60f68ff8a14f003c00c80c0a14b16dc31950a383d60de43968335074542861cc816903b9427e2858544a13b05a41af509b8e121adc35d8e9f0acd40860329020a133185406f842c9f173e2c32d50658286419284bc1971d6942568368d96a127) (ReplayFast.packedGroup 6 0xe9424185711d9e3cc2896c4a11dc543ce0108136997f14c42998cbe9e27042c09740a1814234b65ef8ca7893a42d2624c41721e52ffe1fa880c8fcf1624023822f041512960d085310a66129478947778b9a09b2362c495199915262c485870a032ffc7c18c1a88330f9c1dd40a197be028425090b48143312460a80a1184230e42b7904d185a00d423b87e70f860ef2050c0a10283413461641038eee1062050cc212252028462240ff8ec21fac25940a18a92312460a8477006a30e42b783bd0f5e1f7c26784570206114c0a080ff0f76021c1ff87b50ffe20943dc875d0a4e329c01d865b0d8a04bc0bc80a10a0210e406381f10a7e1d344014ca79892305461c84cf0a662ea41fa8b449923014403c4c698a6a14cc6964c49a25242d461c8ca7225a1284634856d08ea0ef43d8874718d2312464885310a6e0fc42d28b3f086e2d1a896c035094231a263ec0430791312629a85370b12161c6248f8318f944a689490b4a25714c429984f309f22e1a894c4a317bd441e2678640a1f71924827c10b05d5206613c90fb209e2062880c4cf0a662d12879c04b0b160f5285dc475216b14c429a84ca880717043f1874b0f8e1ed42018003103141362488ccca09714d429b8c08a093153482550038afe3e7a7a4c6e709363d227edc49907813ede24683c68ae309e42b84f5d8a6a14cc29b840d081600842af84729e9314c4299851a9e5b14cc29b80990bae104a789c6eb0a3d3c4632482ea9e1f1bac2904ee38a6614dc206840b0022153c75540cb886e2722064c0c901961d02365d0030d953b5e29a853319913a4627789c49cef010c6ecc4a1026935f627689ca9a7714d42998b7f09da2e12366d0030d9934b60868472999b14d42998ccc9a0b191c7ae4ccd821a11b2664c3b31e1d32fe37681a10a3d32be3d887470f721d642c380490b520b2c0354c418a6614dc614c5cb0815302602983dc8da31cac3684bdb8d7a05d41af4a1d8402090a501c05d1f6d23be50e90bb1405237e39b8ee2907741242d445c5838220ea006c041007a010c0098011089a237c23a8bdb0c7a0034657810104aa0c046618499199a05f42e282eb0ca223bc664840f08221334271845703823a443f187fd19963c4c4948a01087e1402477c03d008632bc24c863d08ea00ac1fd88ee8b8b33342268349219232f42088cc9099e171422b8eb10fcd1e0e18a8e8b05d116fe025820a89571864880400d807a010c0068101195d003646f8bdb007a00342df863d19921e0c3f187c709561f9e0438f2c8f0711d401e8457099e12aa006c00f002600ac021803d08ea0032255c499199900360068255997e0be4657400d8bae172c2af85570c7a0eac17582e9067e32bc6688cbd02020bfc0fe808504aa33043c183150fce003465d8455009612ac1f08cc697b700f466948ef8202332c6648ccd010e05f426784570fd21f8c3ae87c70ffa02841ff84390a01237e00583c0903f1ac426f4785899e2dda2d6c5cd050a17ea22cc5cd0bed0efe33e8566876b172c207420d8bae1042005c041007a010c1da85810afe0efc2bd820d1e22003c008802b001611642d64779871a0a522d6c4811a3d116600780110056002c24084591be20fdc07480f712c5116673b84590b591d4634f87268b5b34b468280e701ee18cc4bb44598c4639ca005c00b1a8508de228873b0e4d002e65785690a9a341c11b8d451a8e153c69d8411081e133411a827f0c7a15342d68415102e20743a187df0eb635f469c83e1095634f422c800b1dad16b62b485ad1a791d1628d816b0a4917860b584e688a319d426542379a8a08dc3dd881f04fe178469e42378b82021c1d5823708061054227845107be34e42c383ef00920f5c46f87448b5b0fdc30f85ac8bc3170430f85e0841b2f6c1068caf181234f21e7c6c709fd08362a8854f0ad2153401580130022003c0808c290c7a08346688cab0602330c1e787e90f0a0be465f82eb067e0d2412a8cbc879f0eac22a8457095613341f08411198e33242c380870b822d0447783cf0ef108362a885691882083417c87509afb161c1f7804907a91d466048d9e846f021c2e08400841b083431e81010aa2153c2b4854d06023f6c175822f046e3d241d58d7d0f061f9c22a8457095613341f084110ea135f68268315217d08362a685690c7a04042a8854f07560c0417f82e905d608343f4845508ae12ac26683e108223d243a8c33f1b5a36ec6f08dd9062a0d246be8d8b11de162413c877a841b0cfc18487850ea2083482683151b6a36a412a83491b09413619f8d8304aa35ec1a48d7684ab170c13c82549e930fbc5a04c418c7a0eac6208c2e9d530c54111420d8b120832620c30105fe0ba41758d1d1a22343c18483150692342468581fb0b1208bc02385c31e9130be17c8d0c9853334c6f88c0987ee2d02602c31505d12f6e6a18dfd0056004c6fd85511d5204041d58ccf05f20c0417f8da31b8a36cc17482eb062a0cfc1a48d811b2607ec02385c304f20214826825497771a0485a4ae18042030256ec4d31ed12b6e010826e8c8304143208456905b15f433548238afa43ca128c63b182220b41288c0d1812301417b910684a318ec6028c11105a30245dd839915b60e441c7819d03462f6c1288c3b0dd2208a128c03715ba1c6438885db0ae61bbc1de87b704a1))) (q (q (ReplayFast.packedGroup 6 0x36ca054c0a90af2371413e8eaf1575436609289e09d5f02a42bc86231bd92b66169893e81531c5438686f1232a09f486c80a915b21b246fe8eaf047e334c55683f31be102a68ca919d0d9209f438a870d0de22af2052c0a9000602928cec6231be1436613e90d904fa462a8cac54f0ad237142bd8db9232a09dc8668d87011e09ac14f8d7b2336089c11f8cc3008e0b1c8c98f8b80623e2a8cdc2c923330b04533519780a63d328cac57b1b72463411f8cc323222ab48c9c3f31b7d46463118dbea31f0b4c167892a9f173e2c035518d9576462e1678a2c90132a846e3918b101236d417e8dfea31715e46fd517987d237828bbc3f31bdd209e06982a290132a843508dfa8c53202441386289543153c2d08aa122ee18848bc827d04ee43346d48d87011e08cc135829f0486299a8bbcaa11b8e45861cf8db4969f0a7c30b4aa18b42153c3918aa1169e18848bc827d04ee43346c3808f04d6185414f8ebb048a36f48b08dbf1e9236ea8a6c0d3226b07d407d4b4f954216842a78723226a45342c08dc7219a09cc6ca808f04d6185414f8ebb048a37a48b08def22d237843138b4ea29b44d455085a10aa6153c38a87211b8e43342c182730082365489d808f229a02f4060824501de3a6407881692142043c1ae5135a26a16046ea8def0c4e45da8c4c08f0179461e3138deea26b44d46e35185803201d28a6c715008245348c051358e2a1c343789134a307043c174518186be42740b880c0a26b0de455e4aa1954218848bd4aa1954237bc3138a669543371c38a870d045a08d46c18ea91b2a09cc55047e780620fd402387e7226a01aa8bfc039017945f60fa81a4a2f7299c1608abaa2f3188455d517787e22ab28bac05307bd00162c483f10b52205c40e8ea70f6e00141dc4aa19542198c378517390760ee286cc37915b14336866827d04f63472866cd1104fe371a754c54f0a9a4362550c54f0a9a33440288ea9219a0b3c550517181a645be0fa80f2a29b0a7c8984aa195b20dac55050e38d922b6286cc29f0442006413550cd8e2a0d6c1ae829f012a09aa3bdc29f04d11be610086f887530ea43bd5059a1b6416285ccf3b21993e5e0f68f96a1371c5484d502f840a40ba422c5631089140e23b85029e9f13b47a75021a17237ea0c2c1e703093fee0f490209f5313f47d4443f887e3fea41ed0e3107940462c6914c98b315bc62c48df8732237a7d5c3872021208e2198faa8927124c4114cfd829233f2862c67921b1427e1b990c49eaf12447ab41e38712078a81bc1f7213d3cc60fb90368a7b079c29e43a5874a3cc2419c3a51065094e0fe82529cf31ccc73c5091850e4242795c0d51e5545b60e081cd01f145ae07580ed195545a61f583f11b95221e15782b5110d459e1c8839702d20d828b2c015002e3dc25ffc56f17fd3eb60208faca17f42fc1198ccea2c7297421c8a64a2c315542a9854d0072014c06080bd07c603c40778f02826f3ad409b515f89d63dea8aec03b0269456e2c6858f0e4d455e2879156a2b3023c04582a6a2af116c8aac16b09c5454e01e8074a2a31c6c38a86551ee1453e02d83dca1bb006c0a390dca29b171c2bb85669cc316541ef4e5b80ae077272cce5912ea10d45b74e59887e10c44b64d019a0210fc21e89769a0325d42208b8c99fb08541924cf780c208c485f4cf583ea03440ee4cf199e233d472d83ef1a0133d66788cfd19ea0fac67b4cf199e2396c72c8d0099e333f46784e599cb60fdc72c4d019a02398272dc3f31cb539ce1f383f11bb539c673883e707ca39ca738ce7107e239ba105c589041539b66cf8df105f234f272dc3f507d239b2680c3f707da396a67eccfd1a020f9c67d4cfd87e20f9467e4e0f87ea0fa4707514b8c9a0baa8a4c53701aa07728a3c1eb02a9451610083af0b3a3bfa48dc1e503de07ac48d4503899e441c28191438ffa1f8a8a0c637048a181c112513f8c1a159a26cc09709b2104289dc08f04d944a638687150ddd44060fc80f8a177079c0c14f9385920b4c4a34f49882e2dc2787c2f9180d31661f38f928ebf14d429983a189de2dfa0a0c5351421021689d8c15010a3164894812985f6303a042d129227e31641d081410a020f9c2b785a1177e021401990bb02020eec3dc875f1e1e0cdc0944f0f8a6214cc0bc8f0f177e05f46194c598d32302a1d0c0a11859050628080a10742050485d803718b20f9c2b783bb0f621d1c1198ba5191d31661d080a10d3231620a0c14117bd0e861d08c3f0a020f9c8808f491865440629991172202308289fc0370a020f9c2b790bb07761ec43a385490b550e8634c83a10466302a1d0c50107ce15bc2a490bb209a2f7c01b83bb07421ec289ec257218544ee24f90b48a0314d429b8500a2730f740078eaa9f0729d42188a6e98af14d429b83da988f14d429b8c571f06311a89bc2391ebd44d67538752a267157c2a885fa8a9314d429b8548a263023c135478588ee1e12897c31505cd44b624e851c969f105c5a750fb834204ca826c4a32169329e17483608c830cd42f1c1550ae33e9c1d140a1891e3412042c0a1188202145ef40a789263412042cc3f014230e47968c03194e30cc042912d182902162e18279010a15ac1d280350ae231148268c2d08ee3cc43c087af0f721ecc19f87df0eba208487d80a70bc6301c27a86408ae3) (ReplayFast.packedGroup 6 0x28da0d8c6a12391062608f8152830f061c0d8818882b7056c0d98156830706e40c142b794560b2c49742ad855a0ae451b8949056e2a1a168cf0b231e28dc166894881730f7c06d82a2815347dc02e86151cc1012e16883e3017202a4025919923de01bc2dc82b30a9e153438d8243053e1dec30b82250692035419181c301f102e68cc85b907c602e48cc806f05a2012c2a7854d0e1a1c6c121918723ce3aa489891d923da0fc490085810d453aa61218615041e0a7c1ef91ed1c7241d41f58e3d96260cc44de40b9815202e41f14e399b6a09dc6c24e0782da3a626f3c039240a00e48c482a29bc704f40cc4d83846608a46c043e380960b441f18241049215ec2a791e722d6360c8ff8cba9b07089c2b4854d0c2a084414f83df23d2480483a83f31d5d347671e8e390c4238da65dc2c91da5292e5258ce9045a3352525c2350456381a1f1c2d100960f8c525871b0af647f48fc86150a9a46f48bc91fd23f2185478590e32376360c31191f2949715ec8fe8d1d1bc60b2465d832b1495378e6d58cc107e636c26c1c2bf2376188c7c18cbb846208a465d4d1d8a9e3aa48f38e9d24020f9483a43e381520b440258f0b07c647e2669cdfb19a20fd46ea43e38e1a1c6c3518663229a0e5a159ccd31a39012e350804a833307ac7f7404ba36e42fc0cc854d00de0b441f19021240615a411382390566461c02583eb1b060f7c30a8d9d855e2bda025c58923b216a41578615102e39847538d830096082a5b4c49907850f8e05491b70332461c07780f1217e01c4037823900c20b442a7854d0e460f8c30b91d9226247948f683eb20ea478c8ed43e38aa6153c2a687230e421854158882707c6077489d808f1de204ec1a4832916d2153c34c8efd1cda34e41f58f491bcd34e66f18d3905f236725b4c363137a07ac0ac87650f4a3c8c8cf8b68a40348046ea50759b1609dc6f04fa985923ea20ccd1b7217e02a416882390a9a41d205cd185007202e40cc5075a30e3b4c7d4861520ea408490183eb22ea360a83ac2b10333461439187210072066483a5209809e1302903c27f1a2547364c6811f139d360e68a827f1bc10ace6c1827f1a110ab615682cb05660b144964f0b85923c2a85fd207015246dc16891f901a618541948363217e03c401c8c91239942fe8fc80d3230e03e40ef81f9058242fa903c07b236d481606b80bca40737bc13f8d18a3ff15ec2a780f7226247a48f291d923fe0fcc900c2771b11476616491d8a36f1a848db51ff9e3a45dc66851f9859247e28fec2c9058229628dbd1ef05a202a48db9198a3b30abc57551b78a9e091407b91870a9a1c548db86172262035407d81c103ea1a642c191bf00ba089418a91d8a36f46dc5a451fb82ea0d828f8c041239d46668f8919905a147b68f68dfaa3f30b041578a42a3ef017411051f5997608b466750bf9f0642fa8f9c54f21c6479c1608f839f0629628f8c2c905a147be8e182d0a2d703b48b5829f23d134766ca82751a3947b613b8d92a3d702f48dac0d7236945ae8b580ed226247a666882771979334e13f82771a15095612a8cd2a3cf37bc8f2827f053e44c468c51e59bde09dc6c751c385920b1c4bb51bb9996470c6e651b78c2a0914108829f1cc22c968db82771b26363c1fb8cbc858704fc09e8b24856307348dd82a2855b0ac449a82ad12b50ac615882c31485478e02d84bd07c10d2e1a582eaa3c3296416189689f530b1c4b44b9794422e4c7d48b96a3ab0abc5824ed3858e0abc4ad43e39da60f8a85fcfb114e93c2e16382c112690f8e30a87230e420f8c785801923a93b4e30a87230e4212f4730801901b63b4a168c2d1157533de67b90bea3bf07ac2188fb0a3bb01440278326a3b7473c8a451d986c20e3a8dfc0f701f610a40fa8fac85a3461c2dc918a857f36ac8df8cc08173064405c42b9857e0ae41688936a3af04f47fc51799e3a45e466851d580b63b4e7fa8ed30545473603c87230e42006479c91cd104d472634c8582857f24ac15f8a24a30f47248c351d389323fda8d8c1eb07463ec43d291b30eca1e440aa82f9024a46c28e8c05d07bd473e0468191018147361a78ff4a30f461c6fd51c98c4647228dbcdfb236e33428e5c2d3127947263108deca30b00448c251c794560b4449e51c5857a26528e1c3e91bb5470615e8a7ca37f0fa46d651b9945e46e451551bd9e9a0f6c25e82190649438e0fc854f0a9a3c5c87151bb869e02547fa51b9879a28ca8dbc3ef1bc13b660f583a31f621e948d98ed8a36b023c15151b3827e04f454a84c7152d46c68d884c9098e2a4c8328ac8a3632a5c5659065098a2b428d7c1f503f227928d6cf990a7d46ae33791a9879a12ca8d3c2d31239469629f81251f31468e15e82cf144946860f98fb0a33f0e2c060519d85a6250a8c8c1d301e5438e07d80d50c2d3bce7bd8ef31cf13ec63998fb11cf13f363ab806a9f170af453d4eaf80923e2a550c11f03c23f32404c2bd05a624da364c2d3129502a6550880901521b2413e8dc51b523abc2dc827d04ee361c2a790cd011e09ac14f8d7b0452299a757c27d23211b263868aa1101202a438a86c91d5e0e7c6d985790de2438c6db4eaf9b8a3abc2dc8a369d5f0ccc6d446c98e1a02a438a91911d5e15e437886c91579465610783248d9315e4364839f1b6d3abe8c880a9073e)) (q (ReplayFast.packedGroup 6 0x2b5c2188ac68ecf1d9c1884afb89ce072c2604a8594fe10c45424799a3620abc3cc42c382860b0a3ccd23f009646c430587990b6e2b9e15792448f3346c4157804b242248f4319857f0afa43448d886090c161534386871b0f32089c26486a3098e0cec19483db2282018411c838315f62bf487d8d47024a2b9a57ece4d1cae391c70483e30efa3cfa57dc3830cb22b9e57e872d027e06623ccc6330afe15f4304860b0a9a1324263923907b6398c319857f0a9a18241ed860b0f32468c32c8afd15f62b9c8b483cd1bbd1e6632c8a408e0f1c1c84047758f321dd2921c9b7086226fa91ed1b10096182c386871b0b6a18cc2be86a3065248f41579248a28303dc8a092432497003c00c81f501814926304860b15da0df48df8ae4a48f1aa41a15245858228f2731ce5d1cc5490e07d80d122814906528843114b948fe025860b135548f61578af493170b04157898a85870f3433782c2a477122c273523985820abc51d51b1809646c4912899d0c1216dc319857f0afa14e42a6870d0e3613243518329067646cc91bc72d246a47440308379033148d655281251f4f3e9c85151b1a3622672919c3791de546c60258609246616dc319921d0afe15f42a6870d0e361a8c5518329067647448ba8e630e5a0de48d85233809618242da921d145a468e319860b0a9a48647e091a2a463203c3d590a2a45f0ad4542522da44e28aa706ce0f1c1948ae3958ff8a43b2a8c90e8ab89ce338dc71883e71c51398e2be8e711cc548a64cf89a51cd70de48df4e5d9ce239ac1f58e5ca44f0ad453d52258096182c9108a2ca43348646f65223823644c40d25221856a29f290fc989056a265290ec4311561486e517843114553e6e7e08f9aa43308b46bf4d81846a08ac6c051d199e24744122521780a201d2731c57d0afe398a908d2110096182c49f9215855e254a909c33521c54846163804b0c16483e15d8a7ca41b0aec53f520b85762a22900c2bb1329475615d8a84a0d70d241344c9988722ac249bc6a920d524ae64c892b05820ad449b492b993224ac157892c99330b341638c98a38f053419351a38aee47fa8b1c4e70916149281fc53922c51b4681f86d0a2f7050c258516ba36a3fd286cc11f21b1061e27481869e03083c1214ec39e0214ea6d1c23512f532ee736862712f7350c4bd8dfc9647343c13a8d84934f09d468942b7a38e0b1415b497b85f2368a4a4c3e51ba51f3609e907489670b044d3404b809612cc8bd42c38f9a106a025c04b09662722025cec309662524030804b0aee15f4386871b058e07ac351833b065208e459184c7058605643b087eb197618548b5896912f6257c8d5897ea2d701c48e285f899773b0c4a4804b0a9e153430b8cbb00e245aa591c5770afa1c6c38686a306520cec03091d50c2a2c8c5b2920116252c8e1948b23027a482a593c6fd23512c8e5938b230862468a905c32903d605643b287a506ea0ca4902ce791719475615791d515be48061ba813d1da53b667398dec9d8712cc55d48099dba05623f8c4fb06fe3bca3e7c5190de512ce164918b1292018402585770afa1c3438d8ed909661f3c30a82c905a6162c351833b098e0ca41a58945239606d48d347cf99762022259ced91292012c2a7854d00e245ac30b85f90e1a07e4038806f0afa154c2a887150a8a3c947dd91c50dda030411c820f00423b0c6cb41b5827a0f3433784b30fe21fcc3e78769104606d40ac51c583f23c947dd91b5018103fe1e6866f01fe055a8b5c1f90e46035407c8fef01823eec2fc4ed985922524030804b0aee15f476c88090c2a1c3438d8e850e623e4c351833b06520d2c8eb91a69db30af476c9029a17e2a14555861508662b1276cc04b0afa15dc4a480610e6201bc39187150e1a1c6c351833b06524714069916b134a3b641bc857106c62b5c8d789e50de603e428c9029099545ae2a6861522ea1cc42bf85db0bfe07cc3148e7322d547be7388e629ce739cc6e651c58e6201848e28eaf1db23e5c1808df0929325248f7917aa3ff37b411a8ccaa3df2524164918aa3472c9c871c375234125268d18949009615dc12282110c2a15fc73091ff009625242bb8249048a083c8f782110c2a39848d183290afe438a3e9c11f0fa5438e8718cf1229a26f45898b65141204f41ba811f1cf23e9e7d39146a3ff33c47d451f38e5e14fa8f7c2c923451f4e0f087d302a947b628484e4a347468c55150298aaa154c8144a8b86ca2a2a4ecc37713b1476e1bb91a0a347012c4a485770afe09141088a878c2a39846784949836625243bdccbb0ef506ce0d991f923460ad454349499292476a8f3cccb1b9a0fd46f651dba3b23e2e7c58aac9293012c2bb82450492153c2a686171292017419d8224a39316e412251bf886246828dec331162546de75a814ea33f0d4c0ee46298e5e18a429f50bf886e42fa8ccc4371561416e82d8154a31f1ccc7fc457183d6047c1bb857102b545e608981dc9fdf03547f7516b93360ca4030833b23ae2a3285fd1c10c2a2ac283ac72f087a3fe27f7c08d012245248f184289da71ccc0cc404b8aaa012a757c2bd1509252606a91bf19e11dee3bd894905762a1a754c14d064928de24e90fa8ef70b2456c45bf803601d22c5c2d312810f8e2c585be86970b4c49c42cb82260d2a15cc1e506fe3c8a0d9d1f92346) (ReplayFast.packedGroup 6 0x22c42b348c18376487c29c87f30c0e18140dd804b0e3628a449d88c1066241f2460c1bb0fe648b43048a851932230415a81ed144e1ccc09e91a492772a6491e84cb12763aa2514d0730fe618240dd8c99150a0ca40f687f30c0e18140dd86a1145248647e091fe945314e45448fdf1f6207d451c8365211a407c51448c1944a01a409287331f2d22a646188c11ee1229e45488a71ee141ce0dd892a950710c41e68a830a7d3fae2c685bc950741cc7f54945928a0aec5414a85950a486a89ac0f71f3e33c2519ca33056a2a0a161c0cd08620b0a86cce6d04aa0fb469c494192821da44a2434b83ca0d2a85fc6e70bf5397672e91eea13f03dc8228cf0a0fb29dc15a8a26911322242b38887114d222645482b5111140a62318654927329dc15d893883e307c421c853e93af0ad44eb4a89939a289427c837715113f7e27b92329f2707dc2a24f2983763bde907893e9cdf15642af86168307047c1bb81e103060e8a426c6070c0a06ec025884d1cde0aec4534e6f8c0e18140dd804b109a3dc415d88a8993345045184a8195020aec4a1494ba416252a56bc12103d60dfc27e8f2303071e943d487650ee2060a565c50d1ded2b16846901e8fe71fcc55d4a9986460c840a4822093cb17ec31949e382e209aa462c72b023e23124ecc1d301f524ee8fb8bba915b182490e48ab915a22ac7b848cb83a603e2463c7150e360b7c4638326919323244658566923b480448e492582be0dbc79448c783960d82462c4fb100922fe01f812e916f171c2fa487d8402081419048698ba244c2402c1e10a76201c40287650eda060e0c1815486e7427c1b9815f20f91fce0dd91c08fdf171c2fb46c98c2244fa0ddc1bb2421162e0a6858b177506ee0dd84c90d9226723cacaaf151a04f43ca46c9a31606ec56c91b10c16183c309804b0e2a1c3436485f70fe6145c377865d0fdd1fce305860f0bee131c0fc91b101a61c8c38a87210e1a1fcc32e86f11e2e03e40378071239e03048e281dd0042083c0a747f38c1e184c3f746c9a31606ec29c8abd0d922aca3f7c8b70acd1b260f5812521460cd43d2876502b6055403086c92365178e19a85e28f2b0cd491a445d88ba45523b4c1432351178e0f58ad68b17194c19341bba316012c64c81bb1f26269439886130c1e48bc30a8ac50b162b441ed83cd0bc601843b48a97066206d23b4c33b066a36b22f1c13f03d6185456286c9152e0cc433791a90fe61e543d5876920ca0e8c17a91468b171cc446388c50c2a1c6c8cc84c521ba2a5c09e83310b1601840388e9903320d8c09a857113ca46bc45f458b959607ac069913513ca04842f1434b86ee0e8a0ddc1bb23620a5c64c90292316183c309861500961c6c1a581f323e6201c3f7858b10fa01c4434899f10ce3f7c4d184c521ba3a6409a832b104646844c1836303ea22fe0558167034921f62c580d3226a260c411c32b23b5162e0f991f3100e1f0430786130c2a1c3438d88670b16208c030899f132e268c107833b1f4a0c842d092249047265c364c20f067609022c5d199132d0d2e0dd91b101a61cbc14b8c992052462c30786130c2a012c0f691f3100e1d943f7834b027a162c1988ff9228e018489a86c9100743644f1865f109d1b260699135098a43622c5c13d1172159c7ef88c3066213147fc9147117e0184090913510f90d2e0f691f3101e1eac8d880d30e5e0d2c79d858b0f9e1b2489a47cf866a27648d046c980c20cd48d08a991f2d162e069860f0e36083c19d8827064a2004190813b05be44ec0798061066a3fe21a5c3b3075e22b45dd820f0676230c09f83350482018483a41bba34e18541698c99052e40a40f991f30e36184c8c5804b0c1e42fc40187970f9606ec1a5880f0f56162c3978331027a477c8d6836305a61c5438690e1024a0ddc364919d0f9e24920ddc58b041e0cec8cc832120a20f6c4a282d50c920b7c12583cd104639bc49d8e3103760bf41a05199841e0cec7544c9999322aaa56bc11f0bc70ddc2f1444d8cde04f438a871b0ec21d943c687eb0f4a0c4425890a305aa113456b865d0ca9326664c899a95330d8c08d89d91516049485181f502d206a45498519153142fe169884c9933326491f86150096472c8cc90bea47f0cc454650bfa36207b48f9880f0f561cbc3078613151a04f48d688b32342159c1b187150e1a428c08f8125155e276c55287cf8cba1f3a64cd18b0c1e184c025871b041e0cec1908205116642fc19a856705be326454d49e3a3b6278a91ec2050766194c2b348bb85ca1952433c86710d2159a45cc8b91176159a917c8c5118e159a45ec8bd117e159a913c1930181368e6d18254a44b1924351518ba31648463058abaa3ab00e403c484f8cde050c38a871b0fde1e444274f9985be0d7273ac1ed02423e6473a51a5866a46928d8c2030402209a427c4b120ca113416a8654909b213c4268566a347012c2fb4a45855e29128a0c2b51501398e9178a3494f729ec15d893c928f47544a34e57801e0892542c539244e0ad45424c9986ca4682522c2c712a11e6664c893e8097012c3cc85eb214a2912726d0a11c8f024c1354a45948a0abc9124a89856a3bcc51a4a458096182c922860b14f91e66025860b0f3229141578af8948b1e6455e4a3994720abc1608a4494732a2415a8a389c132d2c2188b7295fb)))) (q (q (q (ReplayFast.packedGroup 6 0x17ca560c5f10acd26061698980957f29fc01449a58e461c844d28f9104492abe89288be95530b6c553c393051911c608b8470954b39644b1495f807201d24a6c94d12bd2a5e0e08544935b148c2a2485f857a217a4c0c2bb15bd253615e894c92ff0aec57b495985a62a5a491c92312d1255e4c0897f12ad25464a8895893030aec4c0495185a625424c0c2d3160525664ac898092ff0af44bf495185762c12491c2bd12a1247e49182d3057a247a491c923057626b24acc2bd12b12a7e0079114952f0aec5754a958eda0c9a47ec1ab093a0692465c8fd119623b2549c7150e362bea548d243138d16de2db85ed0c652a361f38d3895171bb42a24a8589d23bca540c57d0be529fe3918721021e45e253dc0d51e8129e60b88e06947307e4519c0d501f128be39883a294530c8c11c8326944f02544cf4a2585ae2c724ffc20502263a624fdc55d0ac2185a186c13d0619279672886211c9d27866ff89df9a8a0be46d249d98c920ba24ebc0d5085126a638a828306ba267a4d2c0591099268e21e89a1857a2bd24cfc5d104dd266e0fa80b501e526662ca83da932f070c8c8498384ba0e4a4a5c13f027a2c3a422ccfd1089251e102856705c23f824a2c36506ee0de44ff49418386276249dc36516760e144fd48b991722d9249ccb49057a2b9248ec7970681232e21888e2919319a4894418183ca0ddc1a590330301118638a871b0ac61954230802891830ddc1b289fc909b1c8c38a87210e1a213245dc5cf081d22e615e8ae8915b023404581dc915740fc49842b7856e478202bc05707bd22a60469226914f1744135488985ae4192433c09503b921367ad82249027070481e4805804e00947ea8f70900718142fd47f39b7e09cc6c747cf83ea45b40d347998936122c8a847958a2a43423b7c51721a11db60e188ca8ed3118c45d47639a5e09dc6a2418589f63b0c0c246c38032036c7fa45ff80961fba22ec43116e1113613b8d86837742dc6da41658a1e11720abc4f9100903fe3f981570b76181c304860500961c3438d80ff1e5213240b289a5245e2aac0f5865f098a1a8c1ed8ad1066a0cec09f8a97089a0564030913482cb012c3f9815701fe16ec30386090c0a06ec38685ff0e36059435184c50cbe199445488671172229c49d88c903da1cac54141658fe6055c07f81bb0c1217fc19d84c502ca26544cf899713360b0c4d141658bfe06ec3f9860902ae03fc025832906761d8c262865f0e6607cc264871502ca1da43b686c3115a3ec429f91ad06c6201c40185190f591b0e39981f30a5217fc3b7866f109e204c3d288071cf23dec29f86c315f91dbe5608e6b15a51db65488a7715062a523b4c65f0e2a2a34553884f0f4a201c73c90a31ef60d8c55784e90f591d8e30386090c0a17fc45c88a7127622ac16184c5115103fe02587f302ae16ec302870d0e361e643e780ff0d461d8c32e89e48ec7181c302922f21a242fc31940ff933a18242dd8329067603fc426860707b61da40b2888921a21a6431981eb0ede427c03083c702b248dc3b087630fd61db454787951f76142446089df117a2b0a460d1ab15691e5656991ab158d1dbe0f58795151a2a9c7dd8509109e276c554876f117b0ddc82e488982ca2a5c56881eb024a11340aa476982ca2afc5528ac9152607ac3378633213e1da40308808909b131c55c40ff86760ca42dd86070c12181445e886722ca48bc45c893b11563aac092813d23a2131c03080ff11511f3e3cc81bb0fe6055c2dd86090e1a1c6c48e8a81109a251c0928a7b098e25143e7813f0d4619744a583351f4d1f3e4a28329067605940f5893902aa19bc3b087eb235248344a04799809606ec3f981570b76181c30486050e1a1c6c29c879911821a8c26589830f9e219c4cb899b0cba26a419592288f9f18143048607118214e42dd84cb1306222419a87ce93071c6c67e8ed1029a398491e84c0911314e438d870d09961a8c4d088bd0c923b4419a888891830ca419d86090c0a2224460899f132e266c8df843110463f7c1b28983135226640fa8ac491830ca419d86090c0a22243e7c5390c12487439981ed0c0a3ec429f88070eca1f3c09291468f9f0d8c38a8721027604f454587cf03ea393484e488993422afc5528a9303da10c43998fb1104604f41b1836506f227848d68a9f159e07d480f816924451e660dd87f302ae16ec386871b123a2a040f6884d0f321a8c32e894b0e5613dc918853a8f33055c0dd833b0f3204f449c4799824a0ca40f687f30c121e6439991ac909b21343f94157837623040ab84c91cc5055e0dd921f118241cc3f986070c1218140dd871b02ae48b473181f9098e3e6c8468a3307b6275c512833900d22222512ca25144e46e41988e03053238424ebc1f9064a074c0a4910123aa03ea0abc8c120e61fcc30386090376012c1948c99245a398c26386a10d3228cc1ed913500c20f1c72e815713ae222615a813f14fe222453b49d7827e28bc513888983d619bc0ac8edd0ed1055e02587f320e606ec4608e630d4248b43038609098e0f6c89a8061146604fc0fc8605211a3e6c86884e911120ca44638a2d024a19640ab8a390ec63eec3b689d7056a3ddc53c48c18376230490f87f30c1206ec2ff81ed150a48b42628a33145201a419a8a89827e463a514ca25145e1ccc541493b9166) (ReplayFast.packedGroup 6 0x1ff43ee48ad8002014c02286c70a5e14b4241848908fa22b43d7874307a63062456cf2118622f7461580351f2a2ef2000c00120f21f723fec49515b91f76363852f0a522f7476687b10fae188c22243cf8a5614a41e743bd88fa1f72000c0e10aa214bc2968529077a122423e86c7088e1f543eb87430f623c8400083d318322f747ab8c2a877b03842b483bc8fbb0eec7b084538a5614b431e84528d8f1f7461b43bd8a5e14a422387b3076d0e962aa85530ad2153429585270a5a0e9460983f307e20f945db8b9f18fe45d48f18053221e12d464d847d0c7a114c3a587b50d8e03541de8ecd005600d45fc8bd5115a1ff2363c07500560ef21d2c3a5182513fe295852d0c7a11e427f914308a513fe29585290d8e11e427f48ad915a03c44af43a587e60f943ee8ba7074a3062201c483091231ec7ca8be8874b15348cb910f096a30ac02985550aa615a429585270a5a11f431e84530e96100c3da83bd1d9a0e940158bdd177a094460f8091084201d43fec02901e23ad23eec5771879022e04580910efd0ff6297852b0b820ff23acc06b0eb21f721e8c52f0a5a0f423f1c08707fd1f865a48b3f168e1cfc79344ab8a5e14ac29487e10fc61f5c3fe8445095613fa907c4a118f9483600d821505c92a965528b4708722cfa905c65d0cc61b22336c39b0cee1c9a189c66d0e360c4c10382a89fc7179c7f152098c1644d2823c73f1f5e290c8238ee51d3e3c5c8ac908d0b9a17ea106c0990419480630586370c6a16448e28f751d72173404c84110a6a182c1ce8e9f1ed61934321864f0cf21ad432a508380ba420a8fbc5b50b5e159a759c6750d453a0e0258e9e9c2b3a0c1124e13a0063acc0d34cd79c2638541f78cd6a10716741ef4d9b86a2420a69bcd3705f2366a8e5c60b1d82472c15251f58c9a0b9a8f7c01901ae088c760464f8c9e192c39351ed8cf21c9c32784c09be7120c23e8df2a3c315fc75251db876a3aec8e8c0d7054d472e06b826ca38b3d342c8805700ba3b028dec9b712c6018c52847b38fb21eca321c6450c861c9a8dcc6b306c146ce095812d1efd46be39d8ee4a08f3ebc39f9047148546ae33986710acd469e30591a58bde435a560c5e91581467639d8f850ce2197435151998c12436e39f8636a10b07a48424d6d949e0b3c59b4d078e6a1bba617cc2f1a0d359e0fa917d0dda069a234c46909cd2b1619a85709487034c880492d925a290c15d893492ab2b144aa49598b321c9a491c959124524b616982bd12592b3650182a90c2a2662556d0db00523dfc02882a892fb359c6b649438c8e11aa459c8b305a60b1c566493d9f5224f41698aac916725f41648942916322c44598028a323156402b46cd86f21cb436690a28817174c205518b8b9217d28b2c66522ab146437b51418e2a1c2431a513f8b6a16bc77f4085810a30e289ac5bb222b1cec31b51098b2216f25fec0490c4215ac11a858707de2ff23a2c74522fa149286ec57f0be5359e6ae83e71acd288e1b58a229ce30a7c5714e359ce2381c71683e51c692d3e2e88b4e9f2b067c7ca4cef8e7233ba862c6b123d9162e340858aa17f19e486e41658d6a0592754c6811d5142ee2ce91f6828f051c862508b8716422a657c3ef195d3ade1d78eb6820714bc08150b780a64822846c039211902a62cb80a8a13f00e43b64f918c563e42846cfbb018141f616782bd147941ce009801b00f140fe2c6857b0b792ac65588ab9086e2aea81ec9d106d2293a48ac913122a113c4864fb18b9e102a22ecfb11d0e11727fac015003a01e27dac0531cc12bae2bb85f6947728ec16782b515d53ec67438b8c9f4f0ad457b4f83807a4422725c3e507e2392a71dc57f21d137d62ca841f22e92b8e0288e3a93df2b8c1b489ee9a7f34fc6fa8d469a7f11f42448d3e99fb33f47c14b01856a0b3c580421f8b2e087a5a7c597169d36064c78331148d33f6532843714b903d606980f4902b33f45a44089811220526aac20305191f9e14c87e69aa336048fa4a4194820af453945758aea37f26a6cd4d1aaa11f46a84e3b8b2e08823f3c22f0fcd38be717848908fe38ea717ce2f090238aa6fac47f1be93e5601f84951f292b860098ae09b9f373c69b84811bad28fe1578a3e9f2316342bb85bc9e53250440980fb2292015a51dca3b057a296277dc8f9087a23fa76ec339136d3b0e71b8e05045e3392735c60d1df2275a731ce2919ca0fd471b4cef8a261512676ce6319de33ac1f88cec9cc7398c1fb83f51c81398e72183f31c9d394614f88a6957f081455f44718ca611c2726ca911c9a0b248de4e4d95223a1c1988b1e9c230acc07f4a9b89de2dda4edc9db06f60da454d49db93b60d9c4f94e079ce20fc41f58e269b4b2dec27c8a1688db04442364d7183e607ac4dd487783e607ac43b4d619ae211f46b04d2f82c213bc85d4cfd886e2cfa4f1cdd113c63d5264cc259015a0a3a4c3c1f303d607944c34b3b84ae05a41c3835e961f1cc40cc4b07871a3bea513c7230e4217441378a2701260772563c2d3158d2c1628686ee9607139c28d4afd85762bd257dc38905292b4e2f7829495a334a40738ce49303080c14544fd89fa3ed24a6c9811299249e1bb8365124d2b3e16d828c817700e405d4ac98bde18ca562c2d315892b1e15d8b06958b0aec580495592fa0af44aa4ac38b8e)) (q (ReplayFast.packedGroup 6 0xe9425d83af0ad213fc304871509d20f4422580010e0606f40db8529088e285459a86c90caa0b54492836f1dd61daa255c4ab07a11ae621384290e2a41522b4c4df09c21c5483044ff82ea3fa2232c52f0a52112c5b743d188ca131422583d088c7118c36444658a5a14a45c0844b800614b426384c908ca112c2558b748897112c2968b84895719646214465898e1192225c7390895119629584538a5a2dfa225c509152e43121dfc4270efe12d41ec81cd01ba139a1d2ca93084d037635a86b90acd002e304877e8007112c263844b074a000c621852901ba328c0058c6b090613145bc400b81ba000c000874b074a000c06e8ca30002310c294800b193612345bc8eab090e010c5fc400b8a5e14a41d2800301ba328c5b7852b170e101447c8b9f08960ec40008c430a4e13fc23c8ca916f2114c1df84a10fd212ac13889c700162fe43ae806510710376000852901ba440c3e4800b168e271c03280f712e9037600083b1089614a41d28c43182603743df852f0a522dbc2958b87080e23e422583a5076200046218527096a119426e845b08c62de43648569090610b45fb8b9d17a6071406a8f1f20822ed206ec52f0a522dbc2958b8711f21f0c25a846508b6118c5bc80dd0ad2120c01f8bf68f8714a43dfc4c516f211f42418c96889714a4296844b17011d2e7cf8bd48897112c363c52d09922dd2225c6c7074a0ec40018001188614ac293852d08ea112c4798b7f1686101439e86890a8a433c0e3897108822e0c30491f70d6a1c9a363c52f0a5a2daa2b4c489090e319a283cc7f07ca31aa269c0d50859112e6518483090e31ac5fc80431d550e961d2852b0a5a130c2258b7e898714b42948b8088970e9462185070a1214b45ba865917090e961d28044888b025c20843fd8e36107c26043a5898e0e921e7c3f3176d0e9626283a5080e310c0008003079e0ff426b84d307a2122423e8bf3193614a447c8b9b0a4e11145a3803b07e62eca201cd01168d0ff626383fc87ff004487943fd874a0ffc62180010006134c1fe8fdb18ca12045f18b9918d6135c1e783b10a4e14a4203844707a6111401d8baf168e0fb42018c62888f3bec472444587620f4c2fe84c10807107c75e43ff87fa11d426b800107820e945cc85270c1208da1fec4c7098a0f421e9c58f0cf2159a1e8c52916f10f3e0228405074b14bc29484c716dd01162958529098e2e1a006ce591549000e1d28045074a30c4001861f188600042978529001a0fdc22287db0ffe0f3c23a84871d56010c5ee400d8002310c0068475090e0f1c75580431745003662180030c3e00342978529079e1fec3eb844b01c22e9c1dbc03d202d0e966218003074a304a006c0030c3e0edc2978529088a1f543a1800d18310ede1db8c4300060e9400083eb07ee318c63d8bb109fe2b741e343b79886000c1d28001076e0fac1fb8c63176212641e343b79832000c30f852f0a520f443df87d908890e9630f85db0ada16841f8856907fa1f543eb87430f62003476683b71e422034241847d006a0f4c3f083b708fa120c4068529074a0ffc64b844717650ffe25a87e30a5614b42698b7e874b11f42018c74801b0fac1e84003801a000c1d28c3c81bb1b24213842d0122037401443bd8b96159a1d2c3a508ea3ef21d2c52916821f1c2618b46808b00047ed4003801a310c2b6852b0a5a304c00183ff006a01141de83b9191632743d783a50e8632941e884d3190212d45bf43ff801a304c0018c430ada1d2c5eb8c9d074a32942458b4109123e545fd43a58ada120c36383b68007310c0018c1f0b960e9401a856d0a5e14a45de8627088a1f5c3d883b70fc611f48898c2a874b310c2b6852f0a520e92001c56d0a5e14a400183a58f860ee2001c52f0a5614a400183ff074a1f123e1c3a50f61011601a80450f860ee21e9cbcf07a62f1c5d0855922211f865e48c89190a3e545f643bf8bee17ec30487370d621c9c33c83be8fbb155c2fb400d87e200041fb8c1300173a947cf90e907822e8400688ac8003310c000857f0fba30f43f0857b0aa21ff464d800b09fe2da465147fd891a0f0c81d8013176e3d4c1f684b518fd1f861fb83eb0a9a1f843fe4add891a31d2456c48d17651ff65d38c19222230aa3f0c00b07862da42468c3109fe30aa1fec52f0a520ff422287d70f891f7600087dd0afe15ec61e861f0a5e14a43f047dd800215ec2bf8ca90c66188c5a44447968e2d246fa85410c5d00060008c12874b1f5c31384448003310c000844707491b1e3d787b10e861f5c1e88569193a1f7464045698a5e14a430f8444874b0e942b487e30f5e1d0c1e886c68fc70edc2418c308d8f30642b483a50fba37cc3638c2a8fbb12d43e3c52d1685111e0008c43074a15442b48447006a0ef41dc87af0e861eec1e880451856306460f84d3096a122c235444798860e942b484470e9711f4363c4530e961ed41db444798860e940008bbd0aa2153c2b4852f0a5630ac8898c1f0916111c60c83d10f7e1d0c3e387af07fe000c1dc44478a5a3d5c25a8bdd09122dd2022c52f0a561f8a000cc43074a00040228ba70f621f5c297852901da111a1e9cbcf17723d5c5e340458ad220345d3400198860e9436385510ad214bc2968001008a014c45683b70f5e1ed43a187bb0fbe1ffc1e983fd08a60f3c63a8c6f18f6) (ReplayFast.packedGroup 6 0x475403c803b007a12d42628751147241cc100839d03ea06c476887451e2221cc1198d4305fe37f2439c7bf172a2e4a3a2c73510e63aca0d8c421187a420c7ba80a908c601ec3bf85d7075e412c2ce8e9d1832280c0a6805323aa01e401d803d096a13143a8906303ea28e4100839d06523c2434c87451e362ed40d8474587261d1450f47519eea0e747e98265172e077418c83570ea217825cbca3903ea318c2f083290d321a7c3938ee90d66147c50fcb971a82287a631c20105be0d542b387270e6a310e34885f90b052e563df8a1f972a1fc450f47b38f66112261ec42100a630de8338e610552034c03d4c319b8a08b46bd4421884201ea5eacbd5126130ae1c38f8c983f27443f88a6898331664340910e98271b6c8244a53886e294a5fdc36b21a92fe62638c0897ef1cd4351866509952fce85483b497db166433a910e97d317541a8826e9687360c5a14be380a642c25c2cb851a1110868258053075e191439d8bdd0c6e3a7c31a8591232e443c06a800b0b9647548548ff501f2071c210841097bb18247da48a39a6e375a445c8a3057a222a5ebc5c70b921c9a5eac2bb1479212642482bb11152f4e2a68c78979f0b4c4984bc98c162cfa258c65909612f1e2be86470cd52ef614e90230eed2ee679d85670b9a0a9a258c4f709610c6618c919e976f287c5c987f117292ed62ce8201075e17c42b391450ca92cf62e385cd0f4d288e16082c914e927f651189fd06fe2cf2511c369144526ce83388bb13652ece16782cd12ed2026337813f10123f724d9cebb0549102619589b281b303642044bb18cba198c2b34bafa0ce3aea04bc39d01ae025c0ee49e59caa27924d9c335136525fe4bf8976974f00d41dc44c38986247a5d0c677064d2e7e39d8172973709d45cd4b9d85523b0402588b6973700d45cd49258b9a24925cdc0eb05b12e66142908e970b08b468d495b859e0ad44ad4b7f859a0ad44a9495b859a256a5bac0d5019e103a002c56f00092dae01a856f0b1245ca5a1cd79045a36ca59fc7370c6d2b7651682cd127d2a9605783fe952f0a54047828c95271c2c38d8636937f17bc14649258eee09a404982a8881310243bf49198b9a0a1c2fa48f38dce2a02472c0d30551002e06a800a915b1734143913a87f310f41fc91f290e7482c3318f1a90cf1a048e3483984be1e6e35d836086e30dc416b906f0f36419226bc5d309ae1042406c5b523551ffe1068f750819102e26b840a8ffb014411e80788ff715ec7ed47f58a9e157c33547ed802200e47e247e985ae38623f1c5352035117e2a885f28687092c1a1442b82de117c270409183f2024421587230c223fba065c9c7019626fa3f0c70106891f6e12583408fab2f7c3e3cf0f18891f162b783f5224d087e10f8f4b0c6d1f0e133809310cd1efe7178d4c8ed711c45dd475590ea21cc014474b8e362b8c19247038b7618ca368ce431c820fac71f46c78b6616e42b346b9a36e0772322d07d1f4e299a2bac56f0ae915862b085550be518be1cd814522f2178633b83228ad340940d2452b9ee218c2294c021002204ba283c28521fd136e39d863489a3283c5be84fb16f1130e196894c897f14d429b8002896f00fc3aa44b18e561b42255c57f220911964c9811f13a9118e85d80df2105116e0b581f70a1606a2229c4f11069112e37e86fb089e12c426884478fea1fb2211c12503da0552202c6670cbe159a201c39d0c261c9a1e8c1f5016a06aa0b9cf710c6d000e2c883da8003000c000852f0a5a131c5b5404582e60f42001c52f0a522dbc000c0030d220002001c529088e0114000800309362de2001c5290806111c001440388a6100c2b484b50d71100e2298447080a073421184030e2612dc2714405880a114c2238045000214a4225845b0c8a23e41d880010a52159c3338b7888b7111c022852916f2114c293845b09c6072c0e783fd0e4e12ec21644538986111e26380450d8d10961c9852521910efe0ba83bd8d7a0d72022c52d077a14a40228b80877b01141de87c7008a000423a910b0a4e1a1434a8447077e443c2a685590c2219ac35885090e4e071c2a243cf8b22443a1dec52b08a601161de8044877f141c1e78c6a877b131c21283bd08060efc2138405076219f40ec85270002190c23a80010a52118a1dfc713097e0efa201c0d503b2074c293872708ca0ebc1ec80010a5223e406e857d0af218bc20144658982136c2134425877a074c23a80010a521c6c308860d084a13041d98647098e118e34a8463088e2d1a1dec4c7008a112c23a80010a4e14a423284b5097612ac3bf8b4711f2442c34a85e1173231ac32183bd0c5e31b430f8b8c8bc3149c1f88c9b173e11dc39384d7194512ae022871508ea131c23284b5083e15a42f083af000214a4255450787e20fdc5d744ab91f2482c2924465800214a45a3910b0d2a111a231c5811d5600542b3444b8c220f6421644478a0e0fc41f58c62877b0ec42be83bc88430374393877f0cf210142b343d182de00a21dfc1cd0842139a1d2d005074506f681983a2836f43a407b40018a52000422580038a562e1a000c4650006112c0db81bd0c120ecc00085290986111c23141bd8a5a14a421384b5170106de25584650896000c000852909860e941d781b70efe0efc0e689190d62139a0dbc0030e2a1784232844b0986))) (q (q (ReplayFast.packedGroup 6 0x30ac175481f90ea0eb41d7806119e21a8446983e91c51156e0928875075a0ecc6b58d4f0d3230f2161c6950d421efa098c33b11b101de031872f10ea3fe47cb81250965018e480801f002e0b0c03a807700c60ebc79586990b76238c2b18131004e0ba41d68e5d0ab6132409a881f1a6e0f9469c481f8ac604c401382e91cd9156e47183ad075e232c76c455391462a344bd442f83ea23f2161c0630b760ebc1d68c1e80ef322c031c01f002e01e40988063058610bc03b801f0ab6088c2a985bd1aa101de40f8853002e007c03b8426903f007c2ad82231ef20ad4466801f002e01e4213442f859a0b0a213c875075a0ebc67886a119be320467042c380c604c4452888f0586212c449842f086a109c44d442f912621d4432813d03d210bc45084c7084e22745118808885f21d48c742c3875e3cac44d801f075a005c449807919e21a8446842098c060b0a031c01f0262156c1118063085e207c7bc8847041221d41d683af1c060fa47004847803e156c1118f7911260ad4466442f80c6238c350801f0262156c11183ad075e10bc7bc88470413225c034886b041221ba423ce0d1c1e0fbc705442f90f201a4452406380c621944238870826304c419d8017003e01e4217813106761a8434f88931aa23df47ce88e8885f04c41d7833b002e007c03c83ad0d4233c2031c42f10a6018c449442f80d201944254131826210bc40fc8a510f221d400f8553075a156c00b83af11d201e42de8069190a337a217c131075e0ecc5dd881f10b6319c7be842f10ad211e033884690b7074c48483af07662eec42bcf6710ea0ebc42b88651096224c511886090af21d41d782cd10b6211c42b890710a5207e09888f5075e0ecc5dd801f002e01e44898c671efa182c4c984cb122e034c43a8027003e008c00b88b111ce266c7e9888111b61fc41b488eb1de613bc40f491798ce3df40698faf0c16178439d86770736158c013891701e60724393835505d5245e43a8c671efa3ebc30582070bc21cec33b839b18fe245c3938c4707d22eb248bc355122b22b431a4913802e007c03c8940921b0a0c6cd490780d2325a47ac131075e3cac1d98bbb10ea23d41608a231b5923d6160889291a721d41d683af1c4e0fcc71848d190ea0ebc1d88ce119c6105c672486180ca3382098cc8b10c231ac4838c8b10f223a41d783b31776244c43088d30262245c39981eb15062344285c20f048104c61d783b31776244c43a8027075a005c2648c6b11d224344838c7b079a24546708e270a160fcc23f813091a7244c09f81eb10ea0ebc1d883b300c2056447487610fd623d448b84c918d6241c1e691a91c661bf448a819909fe142c46989fc91eb21d41d783b111ea463a430cc8b003e005c4308075191621e41d783b31776244c09f88751936245c399843f11d1326e43c83af07662eec43a8027075a005c26488e9121a31ec032891519be3384285847f07ca04c60988d4e992f0f346704c8b8b7621d41d683af1c6a238a644c5bb0491321667083e719d132061f28ce498ff21d41d68daa98f721d41d683af076638cc71583e919cd310e3378c4291eb275c47a4875866a21d263cc73b0b761a8a63ac3af076210cc21e89d7120902263dd808898df1c543794c6d87ea385a635c3af0762275a633c677064914ee395853a98cb1acc1c48f6c98c71c4c3794bfb97f63cf47bd44539886111c2294c43889e45ea61ecd6f08fa357261bc11f1a5d307e67888e2983307b48d648f5886210f4483481f91ea143440f4bcf83ea02d407a4bb5827e451a541c60315052e5e39f8634972b13fc290437383c20dca5c9c677064106163958184944722741e6889a93cf133c88649d58d461c4c3784427875e0ec421349938c16411a469c509103f0ec41d9881e8a17142c469442f8c2a0ebc1d880df085d24261d783b10c1210ba213c609084d234e0b590688e8b07cc1b58f4e89670ebc1d9813d027e12ca295c0df1d0112ce4698bbb121110862a685590b5e14aa1fccc1f14c90f2e1cf8d0e8633014c8ea40a988420c640544357a1260ae219bca0320ce302218cc07b0e76034c9008acc815310840548591232e44245f6910f20ce037c30a85511ee6053418c8fd120e60bac350832286330b440548591221e10848cb90671ee62fb406f8f750c2a4424854854f04da05342bb85a1073a412c02983cb098e475418c8357059e0f2c21080a90b4244242bb8591221e465c8338f7317da037c7ba86152152153c13680532096131c8ea839d029a0c641ab81f509660cdc5118ad4866f018419b82c10e6615c44f3435783ea01843a283f9132629d44ea873315890c668a4831906ae3c5419143f980c2077c5c983f914692e4e511843d240502a62108053186e02a403d41b1979e299a054c0a90d323c240298079007a00ec0d88cbb1cda25ec45183f114b11d168fe8a2a88c7118c6a382f71a61118e17a83011b4d02a605484632106280c74e814d08420e745c991490efe07d47688053075e412c7ba8c1923aa01e401e90730b3a1d145ca906305d60e4c2a8910505292e561ce8fd305be0d547b58c430e4d1d1610087449727014c8ea916c943f419c73082a890e71b8436c87268ea315f45dc41b1859e30f403d805323aa118c07c83af2096108461e8463210616740548e9d1832280c0a6807b00a6) (ReplayFast.packedGroup 6 0x14cc5f78bf50f0a2f92339c4e902f6400c2544601886e285c2778b8888e714cc33982ab855613e454d42ab942613ac507424d8abe15442fb417b8bf2176c29985371e0a13a4390871703b614d40e481d10afa1ba42fb81a90aae157c2e68ae1214e0d7c2398f1902f62f7c04282070556180462e8c4d02fe0932300ca8d0e2e07441af8601099e13bc627824d93ea277412689ec951b1c5c0e8835f0a66284c55b8b3315e605fc1268c4a82f713a40e481d1035214cc29b8f05151a05ec5f58c5b18ee28360bf8ca082f713a40e481d1035218a420b817a8c5314c4299853716da2dbc2778a0c82f72fc427481c903a206a40bd86018a6214cc5c38a15099e05fc630417b8b42323c2998537099e2e245098b6d0c0205ec3144a8d83a213a40e481a917de3174626817f04e6277253cc57f0bed011e02380490a011d7e2b68c448ce714c450a853122562de20a0c75f028119c633986710e36233486b4a238b6e220c0b986350b6223324ffc737207127f628490ce80e7004403949bf9f36492c110484995be0b2453b4809848601ea00ac0150e5e0a5c4244015901208042dd8014934b1cbc10089a5053235e2436c32b10d926a609f8640934b080c6c24981898e0f8209ac4c90269212615a8848802b0054122495b8af219aa4acc05b1cb5251e44581a6925b02642eb826a922f1e5c7d94913840e3d6c2c980849223372417c8d98921f48e416380d3125d243685d890b9d72420a2aec04901da3f345d2441f8b9615fc2c88ea5001e00441ef83e10822107c1e980dd1d961c9c39a84aa88af040422b405f8aba164c2c8805f0051242635886f0920f3bf427f49058e361c3435140778b7601da481c38d035924062c982010af21a3c76486430baa159a47ac59512b1111e2238c42802f005c5cf48ed802e2ee23a8c0170ea123ae00b8bb091d3005c5604421802e1082406c01710191b1e00b86c6880b005c20240dd802e03721e9c01707a5011600b80448ad3005c2b44173802e05ca473c0171559238e00b91b291bb005c81348db802e409246cc017227d235e00b919c91a7005c8d548d1802e3fb2467c01723ed233600b8fe29197005c55f48c5802e29e2461c017205922f600b89fe916b005c4a346c9802e1b223ccc0170f3122c600b9150915f005c80848a5802e4162450c017218d227600b90b89137005c7784897802e3cea449c0172135223e00b902e9117005c8204887802e3f82442c0171f09220e00b8f70907f005c41f46f9802e1be2414c0171051220600b8f1a9087005c421487f802e3c0a43dc0171dfd21e600b8ea08bfb005c2fe4875802e3a62014c0170051159e00b85668ac71e943d087910f2e158a438cd8f04ea3462437cebb0ffe3ec48e8486ba2da026a432cc2f1a3d218600b8ec90baa101242fc29f051e384242ec1390725216e38a863683cf08141008ba0830b079c0c248598fc2222a42bc389202520d63588b049023023c41a44698aca20420b7c16f08d12156047890c81b3183406c400180023092429c017052e1cbc7bf44618aca1182428c45d168d212e73584d2908b168470344fd83c213f241ac9a910d1204633d8844856f09c415b4183866a060a1c2c38511890ea68b48e7283fb07f41d4466f8b2e26922b8c1e511790d9e40f83671022080c4df88b486cf15c41b382030e5e20d41268d868ae319bc40485711169202639782bb10be1cba1b3c809040a080c4088dd106ce2372404c8b5101215c4337484781aa1dfa288c51107a120261b28205040620446e8872f057621422aac5550aba16f2337c66f1022211c6aa866f8cde22d413988088cdf2044101866f051a211e2f7872f057a23fa337c205040620446e8866f1b0d20d610282031022374446e481f855e1cba408c90306f22026101872f0402361c14c8d7a8f970814100833b1725107629787cb10221d34257841c8fc30ad43974755910e1cba29fc72b0a7d1cbe467872f23622152397c8cf05a623fc10082031e0d1c168dc838e8d23367c6d882f11a791a061e688088cdf19bc43d8369115d19be1b3837b10fd199e3508240888f111c41a44538cde114a226c44d1b8d167e68882751b0d15c605a89808ac71f84188441b802e03541cd814d0d0228a48a489ff011a03e200ec3cd0f961fac20d87052351005600a801d00e9156e30a88ba8967164c11e8f5e884f12d450143b386ba0d641d8c5d522610ebe34286910e4d0eb65b38a0709ea2d821b8c6730b3d0b0e5a98b2b16b22d441b88b0c836b3ef431841b186f22862098c0170d6e1aec8fb40778c124452031c95b1259009e5d981b0804715dc2f9401f802e197c33390b8802f005c1648062802f009c00f8023002e1d54471806310ea007c00b8077026206d440f842700ea1cc42b882c3121612cc441873d219e066428b8379121d0b0e0da8017004e238c03b8131026a156a0dac017004e238c03b8131026a018c1d783b1086611040da89d711d906d643a801f075a005c1d783b300ea21641618cf08263018c2648131088231d442e4131898a1324488806310ea007c00b83af0762207c213807900ea275c48283cd036a04c4718407791c6018c43a801f002e1cbc21e81ed0a7e201c3b2881f084e01dc0ad90b323ae01e403a84c50236047c09d813f0ac6009c46b88c3110a19dc0fa80b51452)) (q (ReplayFast.packedGroup 6 0x4fc09181550eca1e9440390a3200e2dcc21c8978819b028404f81db039214cc29b8363019a0e3469d81f30e6604745b6814107461ea4405817d027e06640f8806109d5050604f80cd071a048e29984370141047604f80cd071a02842998437014213b404f80cd071a0d8c299853716e605f48ef8b4a819b028404f84e90e421c5c0ed870f0a6611cc2ee86650dde17bc14282a7019a13bc50b82bd13d903365c482bd15e5028605080cd0a620322050c1410a62047459a8365014214cc5c384e90392074429b81ab18c23c1409140cd828214c42998b87023a2cd40b180a10a6e2dbc29a8b81013e1c840ed838d171e1cb486f8b1d04f20a9c57a80cd0c060db4267841d02fd0db6298872103b60a9c57a871d189e0af415a8299171a299419d85bb010a31e213cc531071a2e3c1b28533170e058c355824b068e1e5c0bfc9c70f42428a0a0c531013e13a4390871703b61c3c23985dd0282199437785ef050a2e3415389a0828314c408e8b3506ca02842998b8709d21c5c387853718c21bd42678c2918b9047629880a10a662e1c04f81d1023a177450a838921860ddc7968c610247133c62e411d8a62047457a809f09d207441c383d1057625d208ec09f0e2e074459d825721861772064c1eb138d028676b853101422cd427487170e1e14d4299811d171e032437987ad12850326298809f1dae028459a811d171e3d742998b87071a11cc33280c8823b0d942988533170e058c355853716de14d45c087210a4e271c09f81eb21461ea43d081bf0f7a1e5c7d98af48143027c38b81d106ba0e241c385dc813f027c298853302822e1c55c84e90e2e1c3c29b80a10dde1e140bf811d1e0a048a0bfc09f0e1e1c5c27480a10dde1e147ae811c814314cc29a80a1091e250a050c09f0a6214cc0a08b8715720284091cbbf02463cb461f827918050286298853302822e1c29b8f050245027e0a0809f0afa05fc05083830a620e041b68b1c87071c5c0e8908b06ba16b41b0438183ae1c741918327040e1a5c042436d8a622ae459a836d05ae439c62940a182fe027c298814111f22ae405087250e2e075c38781d10e3a11cc2ee8a150cc21ba4442838118a60d744898b35064e28920bfc5330a6a332429b8c290a6205045c381239842133c616409f8a6614dc614809f0f0a0476298853302822e1c064cc21099e30b476b84910fa9027e2988141138e1c5c38784e90de60d8c36085310a6605045c388fb11ee14dc5b78ab90a6a2e04293813f013e28541c58b3503d60cd435581630eea2bd40bf8123023a1f1c09282d50a0a3bbc3fc879d019206fa0bfc5310a662e1c0b186ab03d614d45c0813f0e42149c8a3905b122e1d8204fc5350a6205045c0813f0a662e1c55c8161013e0cd43e9409f83b614c40e4809d013e03e44ba414182fe18a429983830ce605023bac0cd0eea3ffa339c13f03b6072439983350bc627748718375087206647f9892889d703ec4b943839d2226120bfc533070605fc21bc33502f905fe1c180a102fe0ca438e8533066a0ccc4e2898f09d631e425189c082ff13a40e481d1034e1c5c387817f0cca1bbc80184a91dae1f521c1c5330a6e10dc546838309da38248714383886e14cc546817d07060d8c29b8b6d23be2d121c1cd3b027e13a40e481d10a6606a408d867317161cac1c14673823634ec29b84ed16e607b409f81550ec21fac7048b4b164e19ca21bc4e90e2e1c3c0e481d1086e1bcc82681a8886f0d8c8d080a1153616ec21b4a9b8a6214dc92082c12439284e4bc84ed12e505fe2998a130a6e05fc60a8a9b0a0630b46208f2d1e0a11dc61f8c03177e09e45594a9b8a6a14cc6668ed712861f520bfc47309d21c5c38785331dc605fc61086ef1a0a129c6168a9b17bd10de390870f0c6d05fe0e481d1208a31f40d340a18142046c2988aad02fe14cc2778b8905922ada0bfc0a1023614c4299817f1e6a2afc546873302fa34ec09f853707062dcc21b9212870707b41c18640957f14c41648ab88f0b14c42998a13170e2e3c2788b788a0714cc6168c150f0a30820bfc0a1216a128c27480a102fe42d4250812b0d821c5c38785330a6e1bbc3798c29049a0e2c63482eb185a301c60a850318412ab655c8b8d0a62271c0f58535170204fc39883750c81284e50984f709d62e2a509cb7d09da2dda339c13f183105f66be89c4814313a40e481d10142069c0be817f93ba0b2450b417d89d207440e480a1034e05fc29986290c022f7c0be8bcc82ff13a40e881c90142069c2ee8bdf0a6214cc29b8b87142a05fc0be8bc30ce630a43748bcb17b2133c5e88ed705f22f02339c4e903a2072405081a70bba2b0423945dd8a6214cc0bdc0fd171e2e1c27a8a1481fb05ec50c84ed142502865ef80fd01423b5c3e3417b89de13ec5c540fd82f614cc29b8f0509d21c5c3878673155a323455f85330a6e3c1429880fd1e6a2a342ee8b73086e320a556c17b0ce62ab429885330a6e133c5c48b8716da2adc21b8adf1716177464a4adf89d22b0638b870f157d2ab627487170e1e327c5568abf8cca1bba556c5310a6614dc07e8f35151a17745b98437191d2a3655b84ed157919ce3398533153630b2339c5330a6e3c14643847b15660b245bd417b8a6614dc782853502f61f546648673208a2a346168c211537133c23d8b76951b) (q (ReplayFast.packedGroup 6 0x48c1cf841b0e2e092412084bb219a330c5228dbf07e60fb46dc8dbb0082017413344bb8b260d9c84785cd0aee006404a82690ace3a2c35b835c883709c4091830b04e2048c17f90cc861700e48c442ffa30a423a16ec2ff1b91099e898808f0aae0b741334123873e1be41b3875f181a361c13b82751b8e34448018db90e82038418582490482330c018841b0c3236fc25d8dbb1e562f9c0918dbc8977164c2bb9083140612ec00581f101ba445a20dd19323b10c2e3af87730b760e7c6c3877300fe35ec14c82751a221d046df875f01e209dc6e390031b723034387827123b20f946dd91970b220f3c8f18fef2292106c45e8849061636623b9c39f1b0e09d468887411b7e03c413b8dc7200636e43af86f91b8a090c1f891d901121dcc50140899b763cac0448be71b791dce841841b22311d061cf8d8704ea344413b8dc7200636e43a0877319851d061cf8d8704ea344413b8dc70eea400c6dc82710ef629143158dbf0e820f946dd4775873e361c13a8d1100721d7c90b8242811315bc5d284170112205a3b9ca4507e61fca3afc39f1b0e09dc13a8dc71a2236fc91c90031b720fcc1f28cc3015236ea3acc27904491d0601c9197011602f2003c56f082e001c1dc439f873e1c3a394c2710bf11c9e1b387150096220c7cc884c8e4b15f42fd472186ce16c42bb862d05e6159a16ec367005208940b682dd07651c7625284088e2f09c4495470f9b5209cc13e827b1b0a36d48488d0e8e0f042c01446f99b5208a411882331af6330c03f8dc48deb19cc19246c58bfa130235cc1cf038e069a355c1c703b203e226fc0dd09bd19ce385871b0c6919b604a88bc8cd7043c0a7465b85fe37c2327c3932245193619a886c8c97043c0de44dba11e09ac453855709b616f2321cec1207e0aa231ec2291afd18e61d582e88c5f10cc50d4131873204c40e44629883a0e5a30fc7c10ee5186e22a90a68c0706dc31987c9220603da0dbd0030afe06da08cc1450231180621e90068bbb1cec2dd8f8e8b87244469a45c1865a1fa2218c4310b8224bc52b84d314a5170621e84331266134c536443194b229d449a843109a629ba0abc125066a1ccc1bb81568a9742043cf8f588a9315fc476405980b201540de44198ada122420c4117822e194c60244798076075a23bc54908ee35cc2418d5e88ef11dc23c8d648a9335846ba45378b2612cc31688930ace19ec0e4418983ca0cd40c44535881e10342e984e28a6720a4011417581e203bc0ba81bc8a6315dc414918a8a4f211c1ef40338066256228fc0331201141601988f48a0700cc4a3441f8066107a280c03310c10ebe01983ae89df00cc8fa40978066025a276c033177913ae0198bd6899f00cc43944bf80661ae2256c0332085129e01987c2880700cc20144a5806618ba236c03308d9125e01991ec891f00cc8a5447f8066193a23ec0330c8511ce0198e1488af00cc3364137806604da22ac03319e910de019915a883b00cc46f4237806608da1d5c0330c990e0e0199096870300cc850436d8066226a088c03302210da6019888a85e700cc80c42f180663ce2177c033106109e60198f5a849f00cc41e422f80661be2105c0331e2907ee019888083e300cc76541dd80663bb20edc0331d7d075e019863883a300cc75a41c980661c9a0dec03303b906a60f28369037a3dda0bac033031618e2091c3ed082e01243ac8448823b00cc4ac83de820300cc2e88860819b00cc7a1892d0bae026410180411df23eb48c48ebb16ea43240ba81f51d6e426204fc5590c960c9c5148fc080ff014411e8fbe808f15642a885bc806706a404f8c33146e07240d483630066048c0238c4517be1a8461c875f184e15240808481019a0fac08e8c1518b21ebc3da87b10fbe20943a3845708aa196c2d284ad00fd047604f8c330a6e12647718b4d082e308203fc7290d4e027c293861b0c3e1c1a023c1c902460eac0d4809f186614d429b8c45019a306c2808bdf097e412c240810118722ea43af822f008e00bc03f87af1066305462b84990a9a44e203fc1fb0e8201fc2a481fb1d4e152c3a0820b023a093c14b8c3f1732300a0d4c1a903931a6401941a9988a303c04f8c33060234b2019c033181504a648f812512a9029e0078ffc810b12748ae4033813e30cc29885330066072462282fd181e0684896403380661a5404240338652075c38e8207064a06a41948129013e30cc0e486eb014e14c4299849b0a3e2f7c0bc81a305e22efc6168c0700661924335882d05ce160461f8349182a300c23f88188393311417f8bde83530ca438e81d7040e0c9404f8c330e1e072424e86a31d5a07240d4809f18661b146168c45180e305417e810b20da11f460790f5067e0d2465f8bbf18061e0461f41c9813e30cc74a84a5180e0bbc6074129981604a45ef41a985e631120bfcedd066a26320bec03b025d05062c985bc824714cc29a87d5199230b2066c63d0c7e0334616411d8b82170c6108f2d1805033676b8c06814307ac4d4409f813e047438b80cd0e1e13a437a85ef0a6614dc61486f30142050409186290c02128c2478bf118be320c5068c8e828311cc091c4e90392074406681a90e2e1c3c08e86f30dea129c29a84970a6614dc61484a30a05047606680a1013e13a40e481d10a6614dc07e8d3b07a206a408d817d03da) (ReplayFast.packedGroup 6 0x182c016827b058a344c2bb859f0b9a0e741b38ead0796159c2d885930fce190a1e5c47d0756118a162c02d04f6346486680070aee167c2e68005073a09c41e58cab07e60e9c305862d058a0d9c2c9856708fa0eac68f82f71a190f2e016827b1a32001c866859f0b9a00141ce836704e20f2c30587d50552249483381cd232e1c8468a83e50fcd0f2e1b3810520ce24f48cb83e51a290e9e866830b000d021e1ce8086800f00b413d8d1b1a32001c1f883eb07ee344c68a83b71955001e016827b1a3634643138005000e32ac076896917920bb61be896a84631ecc5ff4007805a09ec1768d151a363464866859f0b9a001414b82711052344c2b780071a122e141f1877d1749001e2cf8005053e00b413d8d1b05da345484c8d19000e445478540078ade089c5d28817103a1d0c3db800704610bb6002836704e20bb483391750f0a24f2176c02d04f602a411c83ca84633aec68b40878afa1d4438b85f4805b0bb486680870aee001401690670b3e17341388dbf074e330c11885f6874f465c8818dbb07ca36e2176c087000a00b4866859f0b9a09c449e82c59d82472c0e6841b0fcd021e0438dc51b7e12ec3874087805a35ec6e285891862001468890cd04e2206449e8db91d82478401e82450fcd00b62cf90cd000a0e741b38271053e00b404381050faa330c118d0cd000a0e741b38dbf07e60fb46dc8dbb03ff107c75c91c4820b15dc2e687c6810f37140168dbf0e1e0fc402891531b7100b64198cc3219a167c2e682ed0aee0d9c2c98567000a0e74138802d2106280c83183d30d6e07c449e402d9b7e344401680e70b3e00146dd90990092041403587530e861eec0ff85471d7636f43c08087080107fe6dd87f907a904166dd8049074e344401680e7219a167c2e6857706ce164c2b38005053e0e7416282311b521a741d5847f1b32370475d81ff020a36f43c0808708921f643a4483385da43342cf8367000a0a7c1ce82710faa24f2176cd1105da330c073896285db433417688319c7636e2414c57f104b17dc5e485fa85db37142cf8d1105da36fa40cc0350e4e186449e42ed8ade189c0758ba70f621d1c3eb8449082a206417690831b75206620a822701521fe675d87808fd71c541b3803901e201bc46288cb06b91fa60a781bc876707341d947e78582243a3efc60b222908de8ab82368fab15dc2e6823d0a6e42a413647c78f8e17d23e9c05123a91f1e1ce829f0b261ed23e1d1a305511f0617185668f7b036c4af47b591a607ea3cfc24d05d11c7625488b28e2f1b7c23e45a9967a17da241c04101790ece17985670b1e10742fd439fa2ee1f246ea405da3261f246dc4005800a1a8402e430b8aee09c422c859e84ef0b246ce42699b0e370c6de8d991b82372424189e71d62441a002c375000a43341388dc704ee361c898854f04d23e7c6dc871d0c664762134c005219a09a4139827d1b2a09c4898855710d224b46fd830b0c66211c6f791d922ea0fac6f0430b84e20c2a134c005219a09c46e382771b0e44c42ab8869125a37141348633108e36fc8ec917505ff0fac6dd4269800a43341388dc704ee0c2c6c3408984e609f46ca4005800a0e7c84890030e2e027412882ff011209cc6c98cbd0ade0fd40189239048a09cc65e823500ba09c43f988130aba362c2ce91191e520c540fa83b313b50226002839f2122400c38b871d23b248e40028cc3073e424480187171b8a0bfc0708d870fce35ec11a87f304d20222002c39f21220bfc3f990030e2e0274128805d000a09cc6c986270ade0fc48ec9239044e08e46bb85890b52205c3a1879f1e56362c5f38c491b191e7e91c806f23b200e407780f121220d9c1388bdd0c6e1c243c2918107be0f844ed808b11b900161cf90910fe6400c38b805d1b8a361c31383f12472089c11c8d7b053200123c2c54d0ab2005a3c0cdbd082e36ea1cfc2ff0df203dc138859f073e09ec847809301f234640fa87810f0a0fc43018d128f0b0dec15789ea8f0309ec68c91d907e206dc6894775897a0f72393c56f22e50e7e138859f1a22423c02e8dbf2152089c11c8d7b0b121c9c1cf83f10ee90e7e6df8627073e1dd63018db88e4f36fc8ec83f1036e36e22cfc59f04e609ec68542ff85fe291238ecdc507ea330a17fc2ff2122400c3f9871707e237141398d928e2f36e41398d8885ff1be417f870f04f634641fb8caa8e1f36fc1fb8cc28df3371413d8d1a85ff09c437c827304f60bfc68546f99b7e12ee1f883eb1b720edc6dd439f8ade20ec5d3426980ee420a091c31522310176134812304e2017489885d510d20e7c60681da84d3048c138805d2262153c1cf82691f3e36e202ec05d0e2d09a61cf805d1986371412484ba80bb09c4091892d073e36f402e86f90e1e0d9c134909110d244c404780f101de371c42385571b7e45d43118dbb082e28fc43a90d70e3909a61388123219a423c2e680110032025413487270aee01e420d85f68ebf39bc4574727a19a0e7c6e2875f0e4e090a3b9c2af15c91c9e13881230b9a09a4847809500320e7c6df877323b21c9c89a477386ce0fc41f58db91b7615fc2ce8a032232159c16f8ed08ebf048c13890cd211e00441cf80a9247236ec1f391e11b711d0689885d510d243c40ed471781ee017225dc3f52471106e315872084cf15dc22c405d84e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb437483d5009a014c36182a307160d24053855287ab419c1388075007612ec7da8553035e0f5225dc39d074d1196122821104260924016827108ca15fc3f782970e5e0e7411b84838b920e9a232c39d000a2a1c13885f90db60e9a226c0bd1645112649282a4883f09c411c841e883301bc03882970e5e098c1a4887508c242fc265441791ca1c5438d806f00e2034c14b872f073a46d407888751196044432a434f873a0a741a78777037a104e010814e87d7364c13a8d1a87c70e0c0cb818d0fd10d3e1a780950eed0f4e1a781bc879721541d343b38db61b8c0e443a78d1a1a7c0e4439f8f7e22ca1bec13d0bc50c6e2ea81da8617071c0ec80fa85ff13ac2fd42f390ea228404d42ed8e221c8c31842c78da2392c72783e71c910b161b388c506bd0b0666b82c118da3362160c3e707d2336a15bc8d30d450a063bf908319e109f627584cf0bf509ee309830a84e7241486b42678e6e18c402588830cba241211bc7b50be902f6164840881130b1c90a405d8a42149406e923a80571cd437840078446236c43c81bc800b001c0158089011e09c402e8039000a02f20ffc01b11cd001600281ff20ce0174139800700560224047827101a63de48b582a90096184c7da87eb0b7a47f411b82ff1b8908de015827103fe001406982a900963de430980070112023c8b5805d0fd616f48c390670e2a0b147da827304fa0e9c6f084171bd107fe003805d00a2257c015800700ba07fc319823d0fa507fe003805d01e200e40ff87fd00ba01440158089000a0a74003803904e6023c1ce836704e2099c13e8dc507e20fac6dc82371b75099e0288039073a37ec1f883eb1baa378411bc337210621fc7d68eb883ff017416481ff000a47f41078239137a2c4c1988da883ff00ac13e91fd0472458202ec273000e00ac044808f000a09c40ff906704ce09ec3058ec10c66450431a805d0fce471439b90a50b6208dc1628cc30f0203b44b2427b9e16199c1224273805636fc13e8dee84cf00140ff8007005609c40698f791026453415483cb009622fc1f182670cce3faa133cd51048a461c23241ff805600148d781fe846f09f46688def01da0bb202ec02b0c66001c02e8633073e33420ffc02b000e08dc0ff8fa904e6017613e805d198507fe11b802b03fe3ea211bc02b000a001c138914d046e099c139827d198636fc1f983ed1b7236ec7d6890a84e733446f783f307da375478e8de100823aac2628a0284cf00ac00291fd041e08ec13d8dc71b7e36a43118e3c846f00ac0448005053a03ec0ef914d1e2e461c02b81ff83fe09f43878dc483ff33446f783f71bf5015e10391fd16ca07fc4de8a09041e09243998b1306520e8c09e87a51cea1e445ab902b098a2d72015c007000a09c401582371bce015a11bcf79083d015e002802b000e0d9c13880570aee08dc305862d1e0e3b042e683b3115908de02b85770056001413882670fde0a9202bc02b000e400c002824506f6015c3f38ec080af00ac0028271083e0ada015c007000a09c401580570c1645648bf8faf01e20f4a02bc02b000e001413885ff22b2015c8bf42318e261c243514057a2b200e4473839d04e203c43d388ad09da05b40878f550bf100ae0028007005615dc2c982310c5a112413880bf05e6037c14e805717ce09cc3f94231805600141ce82710bfe14c40ed402b800e400c140861906f600ac6618db91b7e371401880ed0ade08d42ae8dbb21061054118402b800e400c1bd8281000a182c31b873f0e1245645e4836704e20c6c8a682c109061e14007802b007e08dc84c800d0fe637346658ded1bb634f42e6856f195e209420c857d1be108de305839d07c2420c75c8237222d0dee8f3837b198a0fdc6e9437b87e20fcc667431b86fa0dec5054281800e400c2ed809d000a09c42ff831b198636fc6e28ced01da08d4313896914b2034c3d38f1701f609241258b6503be0ca414087330f0e0e8a18dc007200609c42fc831b017e3eec49e8d0123cd0c6e0038271000a17fc8ac8483200602c418d8cf104f50c6e40982710bf2001c2ff80050f4e2cf489d8f5522b2120c009839d21063ae488b8427063604e20cdc19b032606f2162c5d708260b1426e85d71e860b1491e835c811302242264273897609cc6c68cbd1b1603b489044bb99861e04076896c85e7182c1b38fa111da22b40b482f288930d9c069844911d9120e05e914d0181107620e8ee90a3511263058faf10260bcc456441b8836120a20fc0d3167a1f0a017c02f17f9106e59e8a788803034c1ce80b102d2422c1c0888f00b217f4335431b899e1b8418d863887c7351413e8d3487ab350438e43d38c16456401c88e7073a0d9c45684ed02da21e408784b306ba1c2431b43cb86ce45ac154871500960d741718896874f0b0453743758cb634f2185c71b0e1a012c2e388b711d61a8a162c08f0bae3d0c483841284f70b240ff402d85922d22003c0070b3e4334002839d06ce09c407b802d04f6182c3ea8f7884f74334185802d805a0dd468841ff86f62822016c02d0fbe0012016c6f904f636fc00380f701c24334418862704f615bc01a83f1174e47f43d882270e8e1f5c3938ba5089216146dd841522e9001e003802d04f64334002839d06ce34641628d13220632ac1d383cb07da07fc68a43cb800e43341d3862d000a) (ReplayFast.packedGroup 6 0x1d8a1b6c25102210d3e2dc86890b6607ec0ed83950d6e1aec36342afa25207ea13ac5bb005907761cc81c903ba0db2043c3cb07aa0f94438402d810e00b4573426787a6129a0ffc0a720f1021e01680870111075e4a58198810f122c39d848500e201bc002826706520cec34c8531010e18cc07880ef200617ac37685450c6e01dc3918bdd03ae207c39d863704ea005a0ebc00504e2473c0de813b005a2b840eb814f098a12e43b9848500c200b40028363055e3b645488ed303fe2bfa13ac7230156237446584610995021e2458633091609c4016848500e21cec133868d0a6209d4496800b000a1a642f5908f0bca43fc80480211d4a41ac043838b025e154c3b94275890a00b400282b30bd61b6c752827503922f741a7877284eb300413a82508a63122c39d82710a6218ca043c73b00de021a1a7c2b3090a38ec1a7426789161cec242806f005a00141388a1d048617fc30d86e904cd186e138848b005a1214037873b048617fc34280050722077439286328bff3e1c3518677044917de05588dc8beb1af48fd43a987523b644a48dde8b631cdc318459f82da06f4087836088270064209459b9cae0912242c02d0112122c31980f709161214002827103220c2c4a0861b0b3600b43aa8785044235442cf85eb1f3e0dec528459f84e21cec298459b800a12140c881f509160914124820700da080401687850b0b0cec23945318a6218da242c48b0c66121407b45319d06200a242c02d21220014298848b04e20e5c1c787550e6e17ac40987850c6e05cc4df871b118e1212043c08718260f7a2aec1c703b203ca298c0f704e200148538531071d151e39b83968a63122c016800504e20914124833b044a21342cd862889db1c2442d44dd8a9a3e7a0d3c1f5034d12ee0fa838e891700b413b424f84f211ca066c6dd0199088e39b82230db6093a111c60b052e1cbc1ce85e50e6e17ac36d80570391015602a8222890b3ccc872400f8032003a226c98f023e27421f7c5250a42122c27f402d805a0fbc319441f8e6a115a1f7c3ef179200b2035c06b0eae3cfa016c02d23350fd657088be87df09c43ef85f887d7182c14b872f073a1cec46981c887d309e411143d5934e36221e5cd1504ea362a1e3c48508ed0ebe23b84891cd10e7e2e4836d8d6e159a0ffc12508ed003e00781fe86a31f8c33e8566856325ec45183f11cd909fe2af826c805b4824016427b91d62412131c6bb0acd08de06e902883bf04447a940cd8dca0722043c50507bd01f603e8d6319720fa46b4407d80fa0fd41f38cb680fb32d41f78d5a80af19fc33d8566805b021c03e80cd010e01f41598057005a08e419d800504e246146cd893d20ce0a5c397839d0d1a1a641d3804b0c1e3ed444b826d069219540ef8fb70aa60684002827105620e741ea8553032e0bc20efc39722523e2424583c70aa501f602b802d00fa090c108895e8377174c0e4407d84e200b402b8039047247aa02bc02d010e0e740028271048a092410780570566217c49e807d0d3e1a641d38e9706a2366c2778011004237644ef827f10c9015e1228249005a021c1ce800504e224f41cf829f079500b60ef8057010e00b411b80cd8486083c0dd90212406189c204402d83be015c037807101a60a5c397839d000a09c4078841f06da023c43a827b217a068c81d90d3019a132475c802d08ba39b211bc2710472239402590e883bf0fac0ef81f51e49077e0438057083e077c121829f04260014138823704c60e3a11bc2970e5e0e746cd83af0b060e5c11b838e84f719b432541df810e015c20f806f01a60a5c397839d000a09c411c833b0562239438d87150096184c307889704f607d40de81df0042098c0a7839105ca23ac25c865483bf0a5c39782710472239402588970e2a1c6c069806f00e20e7443a88cb0222077a13dc2970e5e09c411c88e50096225c30786130e2a419c20f8005072e0e3c4758263225210642a1827a87d7015c20f806f01a60a5c397839d000a09c4078808f10aa0db41f588750322068c46e8111037a043c2268243053e0ebc25484cb08cb1cf42a2444d852e1cbc11c88e50e36012c0ef8896883f0a5c397800504e2209c3d38213041e44dc38a804b112e2414324865d22cd0fae04780711dbd09ee1ce80d3052e1cbc43a811100de01c40028271047223941cb871b0096184c3078897119623ac32a40bd80e2030202bc245010e015c1cf829f0492034c1ce800504e202f48b7839704f60e3a05ec29f01790e7e7ba9083164901f6810807d07ea481c66942c991d644a424c8e7e80af015c12241df8d32195202bc0d301f63c5c8a681df0592015a13dc6b3074d09963438693039108de13287b4817b215425d408788ca38ec11b841f04860844107821308ca00b4043895f0899021e13882970e5e09ec2e6829d010e09c403a80bd007638d419b84b5098a0e7a1a7c3a907d508de20f82430422083c1098271052e1cbc13d800501a62cf43d380870e521b8c7598237071e07d41a74237883e090c13882970e5e09ec10980d3167a021c00287290dc63acc501909908ca0a5c3978271083e09ec3d3800506921ca41c5802d0486084c107839d167a08dc2bf80d3010e1b8c7598a031c6a102426e84790aa513760fc8e871db1107e2328e3b08ca08e4016800504e2107c19d87290db6)) (q (ReplayFast.packedGroup 6 0x35c4354865905d90d5e5c78a1515ae2de2179c72d07490ace5b38a0706ae0aca176c72d0d963c8a159ca07201a2cb2136cfe5000d097e3cc84cb0a3a42fc3b4405d800e01742f787030679056604e82b305d903f612f87c106b9017619e8703000e017414385ed016a0bcc1b3833d0b761a640ac824504da3cac5f385bb048a3ebc29c9135102613b4426835f0c86029c90684e501fa118c6e14159800e02cc056806f01e203bc89a872307a90176179800700ba0a52042c0070bce0d9c461917d035623f40ac8adb0109017619e85bb000e17b417983670a720ca403b913501ee1aac8b6876d1fe2005c276860700de0a2c75d84b100ba139407e84f90b6f251477944f986ce09741ae82e310e912c61b381f5035623f4313851a85e70cf4179800705121c0a179c33d0b7603dc19e832900c20d8c03b87030bb60bcc8d0853910ee3824548872b09620664478813d027e131446a42f3800e16dc38185ad226a45b4276807700e21cec1b18a2309f20e4c7ea836105e606bc7d88a85219113e629c800703ea3d0445090bf09962a14838442b89d203f421584f88cdb38243958bfb0fe207cc4fc89e913e62a0c4fb466b812a09ba1d7ce69075e399423b44f98a7213e232dcfe7000d192e1b38363112222648ef88628c87458c290463d800e265c513828e89f3134427b84f9143118a68548ff501ba1042313c83702dd17967ce863700b221322c5c20f1ef1001e00280070bca162c1778a2c8c3727340ab8a3085df16ec1774273943a1cdc176827285df1cdc31b861b0c6509ce865842104e60bbc475461b8c0e241446b86e906cd17ee7a691971fad162e00380050b1616ec51645eb909a0144124458b8b1608042f286332266121213cc20700da080439d821f0c6613b4549848504f21a8c3248a988b1717ac2f282430b1517ae2dd858a86a30d440e44059840e01b4028881300b11796350841c8b53091419e458b800e0014516455394fe0b9207fc00501fd0d36660822b1af1012e025820506c10bfe1a682e683cf18f46d84007800e0e6c113873b0cee10742da85af05fe0bbc2a9858b0e2a182c31580f7072a204c4a0886903ce23ac4418ee103460e3c16f91b88b17001c33b839b05fe0bbc20e85af0b6a089c3aa87b48aa719dc1cd82ef0b5e16d439d90a91fea154c3da88eb11b2220c1ca860b15c62f744538ee10b16231c1c785190ede132a17fc73b044e001c20e82ff0b5e3b942d480f7137e107400385a912821a8463345a9844e001c20e82ff0e7618d4772867721523fd457186a1064a427c46842ff8b6a19dc39d839b05fd154e39d8677073613ac31585af0b6a42a47fa88cf07a60eac3bb91dd1f5e08848ea8a94883b1cec20e4007844e001c0028f792441107600280ff0c6d001e39d8201043e3ebc30591af167a3e7474f83d3000d0c665198f2b06323f220acc41d1e89007609f8159003a1d822a3c72d158914de382839687db0fb46e5446fa19211bc2fa453180da09e2279c2df067905be01483b502dd136e20981bc8977148425cc4c90a4511160228444870b273c4c68a5b070a295a245cd5114a1121639d8a93002e15f4351441985e21fa220bd04504a10aae1558b8716f213cc50a43f78c162b8a1eac8cb0052044445843d391a604c21d6cae5056a29421cac36711d61bc209bc03f026d0b4673182d107ee0fcc71642d199be0fc467442778f663c82104ca4714ca297451e820914c100ce0198775037909d6484852484db482488c42238c92005a0eec0fd0759064619180890e161c6c74f41518756233a044c0570645021e35085e0805b15dc2fd400784da472c2c991ee800b021c1ce8089000e0054016800504e20b4430585b50b5e1cec34481fb03b904161a482e70abe44ea044c275000e470a043c089000f001c13b919a800f001c13b802d000a09c4043839d01a646c47bc860b020a15dc59e80f701f214dc11181f5072904168d78087800e00b4082857701ee440c13b800701ee02a4138802d2152136c0439238820b09c413b80070e7603dc31a90a9114e3842025c5671faa2282003c0070d4200b2003c15101a60e7413b82710eaa00b4002810507a607d405581910162001c1548f790095001e2c98059000d04160698577167a3e4415487a710aa0fac08243d382a2034c1ce827704e200b400283d300960aa41ea87a68097012c7f543d38a8e3b920a8c271000a05441c8c19d07e905460a8802d0aee09dc8fc862b04e21d5404e87c904a216bc1c887b50bf50e46016827723f218ac1a7c5c903b5054613b8005069e06440fa898b04e200b413b809d000a1f2412883d302a20bc41c8434f869e00b42bb827723f218ac1388755013a00143e482510b5e105c2f287b4882f15dc31583950bf61aec0ed434f84e2429c13b898b069e0e468ea8150869f09c43a0802c84c70d8435b826285671f2412841dd83ba0e4213bc2b3005a15dc13a82710b5209da159c81f005a0014138841704ee034c159834f047a419c472804b112e1a54880841909763c9220bc81f005a09c41a7823d04ee239402588970d2a105a1e9d0f107a50d3e1a7827687ab21540478e5103b50d3e01686a10482083c1ce8275103e0014138914d1e2e0d3c30a829f1c7239348f243d390aa21a40ed427784ea09da1e5c29f048105468f48e3902a2) (ReplayFast.packedGroup 6 0x8142f380570bde176c00b85590ca60b7c32488b503ae35441fc41d780a642dc7cf84cb095213a418b92190cda25140eb4317870a251416342f3840a03c407780510a8e06f2111c0070bce0814005839b0446182439d83ab119e18da111c00700160bcc18b85e7040a17b402b822309e50c5e00385ed040a179c02b839b0c5618b41d5876d119a164c19242f3800e17b400582050bce015c1cd82f3119e19440f842f385e6002c18a8f79000e17b407b873b040a01fc005800721520a2c891835505be220c22b42f381ee001c03f90a9076a41cc71d836300161cec18a8317065217b42f785db040a0e6c8b6801709da18dc32982df1f6a139c1c981f508aa140c7a884e908d2486454884b103d62e3c5c386a705e511a61d48a5080ff002c19d807e83231db45498a2880ff002c00387030bce17b403f80b3015a0a242348367119a015c10b88d080ff002c38180f70b1601fc50e80070bbe085c46685ed0bce015c3b681910c9231e22efc58b01ee090c03fc0070bda179c03f876d063e0c9410280568b5b21f446845478226221a249cecf0bbd082616b815f0ac5002e005805d000e09cc904820884e716ec2f782728413002c02e85bb041209242dd873b00ba03c412fc5e50485082602e800b0b76082486b825f0bd6091a12fc00b00ba16ec50e82090e761084037822504850826005805d0b760924005800700ba16ec50e867118f2001c33880770e761db4511865f0925002e25985ad001616bc2da8209073a46c430585470f6908262d68f4b00ba001c00585ef04120d3434a87371d8a180c46c8f6d0dde0d8c2748ef314c90826003800b0b5a1a546328689041216d405a85ef0e6e3b1407880ef13fe450489485531fea097c44146038c96227a104c0f70b5a001c00585ef2206082456945ad800e2b2400540fd86ce03f41af4085822606f2005c00700161cec0428faf0c163e8c48a4229845201b2042c0851b020ccc042422b80da08ac5d540858c0602147a5800b00ba0d342d680068c5304741d64603801602140038f4b0f9202d402e91d500a60eb408e83f88017002c07b4547800e096c7d7400b800e002c14a808500160d9c00385e70c5618b4355805d119e1a541d58d968017002c259c3331b01125e3b68a270c69002e042910300160824042421fa3422992104c4b31ef20eb41b184b300ba1cec7629197043e04760f38dab07ca36b2005c11d010a1aac3b680070c5a18ac2598f790b5e125c00591970666082224bc5af0d56001c2f685e717e63cac3148bed03e1087e10f8a64823b0214003862d0c5617b42f384b30b5e151c08e8393112a0f4a08ed16d0d561db40038f7903ea29ec08e8209875a225410484971199151e04280070c5a18ac2f685e70a8e1f841e94547810a12cc88185af0726139602e8dab03ce45b43558f79000e07d453d811d1b5a0f941d64085810a151c27245ad816a0fe22a3c00700ba18cc144828706ce2a4c39d86a31e5e121227cc32b111905c60108171194d13ce39d86a289cb017400380850e7613941b382950bce17b415b836709da45b40b9864906b913963198085000e17b42d680070bda1cec02e8a9309da45b431b86a306c23ccc40282e889bf42a413744b19de613a43e7421fa37e2972042c0070e7602143188f8f0c0a087c05a8aa8843f1cec3188f8f000e0a541478393133e07d4854863c810b1cec02e80070bce17b404280b5015a0a2414383671f5e0adc32b83670e76087c31b81731686181c30488bb0c8e197c4a2852509be29945348a4f055607cc49b4493905a2f1c265855922ea1302042c73b00ba001c7ce8a9309da03dc3518085072642a48914085a2da1aac3b680f7000e179c22a8f411ea22dd40d3849b09262c0a02ec6a100ba2b24003405d80ba021419e86a1058b1cfc0fc90d1000e02cc05680b521b618cc27685e50c120a241b3824500de03bc465844680bb1a8431986a100b90ad60b6888680bb0ad40038085050e0a24276805d058a204c1af405d810a001c144805d016a24ec30182b5168e0b1c6768bdd22690ad635084ed000e02141438faf05120d9c2f680b500ba0ca439d80170c6e182415a893b06ae1314301899903ad0d5e1ab89c6856b13cc1ad41d7858e2ba415a8a56810b001c0428993220203dc8b680cf0d42436c31984ed0c0e075c1b388cd067a0a2c27c912283af021407b910122da001c2f385ed0b5a0cf47f8823f21b613b4303804b03ae0e4a223c5ed14461e640b7852283af001c2f680852202179c07b833d047e13b47f885ad22da436c303804b17ba43447c1836300c213a439f8329206e1e5426383a90586111c39681d7136d111e5978b1516c6111c5af408580ba02145c78b1d138e2854396837c810b12c4003829509620cf4346873b01ee001c2f681f514660d9c11c806f00e2230c1458f790ad223f4042915d099642fc44144b181ee0cf411f86330962001c2f685ad067a08fc1c9868d00ee139489a871517ba1db48b68fce89cb018471d8c0900ba0ea45b389bb0a8e281a258c33d000e38ec11f805d03ea0e1c51984b1098a30241d48b2d1ae22d9c58890df16b512c6003868d0d3207d45198387067a38ec2ed823f06c6017419484cb074a0f5489a8bdd0eda45b426084b121ee069a258c1a105610f5617290bf05cd0e965b38b55165a))) (q (q (ReplayFast.packedGroup 6 0x2a484c80628377173c0dd4481867a0e6c02682c5015201ec1fb84558c8a426403c444381fe1e9c0d94439a13219121fbd10116ea173c2e983a686eb0b94736409f888625dc21c8b7080f311741fb404d858a02a4026807b0d421aac8b6876d08aa1a542448348809b02a4162809f0652120401e90eb00f2324403d9073120a01345a180e106e9120604f817f01520ea2065c5eb019508ce1198dec813f0b1424085df013e00f4875807920e63a9422f8e770aa214cc73645df81520b14244c5fb004d120671d809e88bf03fc00781b2813f02a4162807b0bf636c416280a900f641cc355916d0eda11542fd833d0d32177c26384c92202034c22f8a3b1cba25f42408489013e397a2efc699058a02a403d86ab22da1db422a85fb00c2177c26286028c4f07d46154603878e11a424b812512f91156839845500f517ee4eb85eb08ba0f1a2f5d10101a619122f2c2f71b3d177e19e8e6d062a48642348a6515122982218c2c500f61db435085770b7a164c63384b286eb44042188e7706e911567a8845502f9027e04f8f528b9330248878611108d16363fa8a808b170144738845707d115a64cf847a8a9307ec1d983668a8f198c0fd453383ae0baa298c5d50ba20992136c69304d9144e8b690890859140e2f882b689e712ec01144ed8e6a0ada272c7350de50efe4d983be89bf03fc3d344d79176135c0e444d59c6a0f1a156c0ff11ce0ab225dc5570a9e16f2065c0cb067233f224bca5f059e2dea23dc1c911ca2fa2234c9c9059e263a22fcb011481111e5ab82cf14a910860b4866a877f08341df8b2888331c5432a86c887ef20545a343c794a20eb61678b48870b23bc503862f14410dce043885886d30b3c5c64327838e0692191caef057a2dea18cc6b322450c5e50b8b8d0fe22e42185c54d0fb90bfe2af845e85c3004c7b141fd8c7e07f216fc00523190b16001807a857f001456e425384a61d3c886426d8d0e13ac20241c38386069212fc0870a9104c639d8130803f021c00f422b819e21aa114c3670ad10416141810483e318ac3af41918b9214ca04fc653013d060e043889c82ef021c41f4173845208aa0a4c65105fd03f639c89fc810f46c400a407f840e14c202ec1eb0c81015e4558a6480972dfc5ea400782da03f2001c007009617bc381800303f2015c07d8007009627fc4c98ac90b1a1a542f78f9b0e7e3b140688f4d1282181486886730ff6144c28b8f8900fe01742da83ad010e48f486c4087896618a43df8a5e80ff1a841924057800e012c2f78703000e000c02589ff0e462b2402b81f921a2145c05685090d2a31948ea907302ee0bc202bc003000e012c2f7899303f21cfc57d80568097000c86884e903f21cfc003808721b618cc27687230c12181c30285ed036e052407b80fb1026250432d8f29016a02cc14380d100960d9c67881730c4e148c3cc82d5116a01741628cf700fd05260038003010e18cc2f690db0c0a181c30484ed21a21cfc0c180b5016602b4144836702920b1403788b5088d060e001808703f21cfc0a4818300ba097a0c1c0032202033c00386330bda1cfc0c8820502e60b8443a41498006021c31990db0c123ed40db899307520eb2043c00321a2001c26485af0d1216d40a4808704da0c2c07b836703e202d406e8522810f001c0a48003036e16d434485af099216ec8688ff5010e027405a852304a203740f84087800e05242dd800303f242a42f38ff5119e41cc35089930b5e3e6c344862b036e021c19086950b6a1324868873f0d5645b40f8847f06d2037425d84b30f7e139452f4149800616ec0fc83190b6a16bc264899321a2001c5cb91410c0a052407b80fb102602d40598efd0a46139c91e881100962a9a0a4c003172e1c8c0fc85bb063217ec35089930b5e3e6c34a86890992131c868800700c2440c8398149016a02cc0778e7d0a46210420c84d5096618a43df8a7114d6264452489d314aa07943404149800e000c86885bb03f20c645cb910320e63fd430285fb0d42264c2d78f9b09d244043b688a118ce1fb414a8387096618a44c78a6913a21cb40c1408780061cfc0038205119a0eac31d809d0d5501fe52d8a4d139e26348e6837280170bdc6d04003857e001c0a485e7010e002c33b80030e7601fc0db86371f3a03dc4a086091dfa0c9c4868cf107590afe043800b0cee000c03f91dd23aa002c33b873b000601fc31b876d07ee0c9a0a4c633010f002c03f8087029225048ea876c810f002c00180868447330c11a8dc481130c8c43e8878802f0224100831e8007001c102800b0e76005c31a86330b6a220c170864905be1084302923d235e4504762807f062e02d43e48efd05b622fc14683630726341c27482231026139c28e84c500061a8415f834986ea36c215fc3491de60afc5a34349866a2a42111c0170e7618d410286330b6a220c003807f235e181400582df062e1a84111431781ee137c14742f386a60a3213cc47b078e399a111c007015a0814059887907360bcc37a41d7851e0d2414a4057800e125c147401780160e6c00385e7002e182439d81510c6d005e00b800b0736001c2f3815104460a1c7d780ad040a02cc43c85ed00ae01fc13c8324802f002c1cd80070bce005c0a8c73b040a18ac0a84017800e088c05980b500163c4c18a832905120a1c7d7807f0bda) (ReplayFast.packedGroup 6 0x464415141dd83ba35241808e2283bb0bd417b8d6e835f23a443d865482e31a6423f82ff0516248c00a8f7508d23a141228211041e131434f868d02e20e1c8978e6d073a238c1f141719eea11a4122820f073a0e4c0ee81af07de102c0b884d683bb3dd424e849121923a140ee8dea835f12a40d7848488ff00542f885e908fe198436986df07b601fc0bb8922895714644814493924e0b4c460447f88fe0a2c376838909523b9c242c48509133dd449144859d0a39b223fc49105161b6c3718389071a029c346847f090201fc110c22506760882240cd51048a294223fc0151eea100c23488e9067641b432a41a5839a07140d24477840e01b2238c585048911a61b98e8523fd115617f845f08a90d361a684a888c70d9c1e8812d11b5117e6808e8916911156133904f0875114e3868c6e888f0ddc50044438e16318a21dc27d1b7d0ff636c84cf0a3a0ff4273441d802243e2207cb5705a6259a1fdc3670be20fde43d86f287db41b474d865121390eee25a83ba836306c41f643f396da2e2421d897287db370c5ac8a0509ea2d4a1f2c6b309dd0f662388bdb1dcd002e0058dc287af2f6c83d43d385fe148c5ed82e6869b06bc03d427d8bca37c2005c00b1bf1099e6df8df1060234f20bfc0dd09cd039e66e80e71a4500de01b80311965054643d86f0817f02fc1f68cc4817f0f941f98cc680af391c133402d805a015c12380bf0e7e18dc304815102fd05ce26383dc82a3131c4cc40bf805a0b44207802d848202fc1a6805700060054221873f0c5602fc2d7802d0bce05441eb402d8d120d342bb802c817f015c22185770c561cfc00180150b5e02fc1758173057e27fc2f3880d07a605440e48b93098e132406e897912de25844ae897108a625ca05fc0570886000c1ec809d0aee18ac39f8003017e402c344825104f90f661438f07009505ce175817312610d361cd84b2832b2a941fb8133032a151215bc0051ded03a64b182bb15c9015e001834d048e015c2598c6703a63b040254057869a0fec1ec8a4b0bce000c00a873b0bda0adc123863705a2121430480e90c92015c1448e8e87f70d3420e43d9869a18ca0bfccf102fd0d5e1ec84ca86ab0d541ab434d869a0e6c5c98c670cee05141fd862b08850fee39d8003002a04c4247434d8b6a16ec39d8003002a12cc221862b069a111c78385cd07a622b41fd44478b76000c5ea44438b76000c8d7804a8873000c025402d83f600b2218c4b5133100b6275802c881f091c5258a5081d3292c12380e887f70bac001834d12610efe04c83be87ef067c7ec40e9800618641fb8931081e0fec0748cdf16d633521fdccad1a4a00c41fd8d20881f33a40748d2a87f7162469587271a490fde7618e371c5238145b58d2887b719843348566815f02dc05785ac87af2e4c25943bb88fe11aa1dcc5f50a410ebe09588a4870b15cc24983ba86e724bc1698a5886af175435f432583f203d2170d08305c10bce04282e885b3080c28082d885d73cdc56842e19d520f6c8a7859906490b66347868303f611f44ad42cb810a0baa162c36506f22ce213cc67704f10ab670f8e1d07ce388213cc8970079079e5a5837f1401070e21e835683670ddc1c241b196b20dfc50241939a7e373a093c4eb004500f601e81fa823b049c0928984814b1d940c4407b88c6170a039c3770361013e0e581c2800301ec0018001073a1912004cc73000300048ea804f00f600e40ba800100f600248ea9103000600e46488061014a2d0c22f80b500e50296000807b01e200248ea82f1000201ec8ea9003000641cc22f8f9f0aa21a3419e81b323b9020e39e91d30a890026000807b01e2475417880ef0006079c26384c9014a011c350869503be000401c8c9123aa013c633807b01e21cf42a281930992014c0018061001212cc08e87bf010508ce21484d30c1a13620f3c00100f6475402980391922018411980b5014a1a84001807308aa079a052c00123aa014c1d480a48467000403d91d50006117a0d9c2eb05960bca087c003036603fc4724103873641dc042c10f0109032e1d78477090e09e2052c2c5078d01ce2348a6700e62742051c6d300fe210a041c99114e6274c039c731158900260bf8008809b14c4202403d84360dc201ac1bb08210006162804d010600040518099051e110a000c04d0106000416282e100e600f4156828f0bae00d2051c00100f645b401e8be3009a40ec7fa907321d22da424688a10a9e144c29a40839c76000201ac0730912103a004c7bf088d00060548035000210c402685cb00020ca416280a9019608cc004876d09022fca040c7350d45000600080a9006b01341628645213214ca000c001058a013403d85cf17e500260398489076900060548005019601341fd8db1067a0e6c34f869900f603846e68ded1a3200046ed83a90aea00d42c383b90f5e1ee43d887430eba1d1c05180a505b23cfc2d28009010602040bc8d8f2432189430e87f707ae0fdc4c3858b02063ee435284af0fa1032e0658be3058a10e403d916d019600f402682c50a660dcc255857f185219147558acb112e476a240d09909a618443a5890509f2210a065c04d058a032c03d90a9097602a42078a3908a9032e16280a9087201ec16280cb0152120416284d48b9f15dc7c8910909a514ce75d828f05bd144e28984108913)) (q (ReplayFast.packedGroup 6 0x255c4a6891f0252056c3b0878d1112253c59b41b1a30a014c06f910f12be01d42ac81b1002600ec7a980cb12a905be0058009047202a400a85e90be23404469833b0d3205bc1348c1119260f9c638416f8e6a34048c2805312be01d4009803b02de06c410e838905ca0ac210ec3190de506c62f485f1043905be02985f10bd20054469839d066e287c42b82c3076613140d281b0815309f439a800b001201c403780a903f2089438a869906a20a2405a80ad02dd0d46054827d148624e2112c27d00160d44004416f81de1bcc7c488cb00f502a649c800b015209f400488e104720dc434c87150be201bc0388735104e034c8338897050a09647a086f302de01e411243718be217a4470837105ea1ed2134c3710a9104e62f88ea31e2606ba054c00b00a604e40548595130102a609c800b00a602a40b980fd9472211c07e9116815304e400585e90be202a411c82688273002c09c8fb50c2a24e21b9c6ed07fa14741b38044827304e400580a906a308e41a842f585421aaa09cc00b02723ed430a89228273002c5f6805301520bd449182390766419c03a8699007604e210ec6ed043a0b0e3768367058509a639c801505ea248c161826905510d46472893885eb0e7449142c38db21b841a88505221d0aae39c90ce85430274128427981724462136ccf919fe0f9c679400b8d42002a05ccf75017105de26380df959a036c06f83dc80170dec00540b982ee420c2a680b880171a840054269838a1512112c49b1f12099a10cc4950ca907765d78b28836339b46f5907b055506ae6a883151b4506865e284ef0542154a04bc4730489016642982a2807b07746ac8e5305f2386a005c00b007a0164264858c80b3016414480f709020bd44918059007a083c17f800b0652025c1c381f709921cf426390370a8a11ac16181a10325025e1428f75041e0bfc1c984c9098e04cc04b846f08d6032c5a040978a86148c04b85f5022e13fa0cacac712f1025e1da8413012d01660ca805909150656122805980b200f42b0820700da0862035c38104dd0166035803d001606540fc80f7050e02cc05a8bd303ce03ec02c80d5044a2f9c18a807b1b723e247518268832b01ac491418f83563d14335406b80d6002c78b82f480d7081c036803d0ac20864005820f0e7a00f403584c9032a3e4c099818f07b20f5c06581b0832b002c107873d040e01b401e868d09d613241438257053e13bc1d3818f1e620bfc35f418f826601ea035c00b041e1cf4108803d0992131c2a18f1700d60a2c0ca82ff031e116c235826c831f0f4c03d406b840e01b412b829f053a13bc03d8133031e12fa01ec06b007a0a2407b82f4807b01ac00585f109161a3434c84c7067a0c5451d8a03073613241b3803d04f21c5415084530caa14242a1846c85ef3aec78642f586e60b34167896884433dd4106852a80d7002c39c85f104420a2414286ed0dd21b6c1c6824500fe0804474806b01ee03a2035c177099204cc73d80f7081e032c3298e6d04aa03b403542218016088417a86991f76091439c82f7219e0fec3799125155e085c1d7cf8100f50bde7dd8245040e01b439c85430db201fc19d84710eb2204c54f42f5848a081c03683670bd217c4005821310f6132426386990f6a139415085170a12150c7c48f1708da09b60c9840e84430884136427d92c60b4c5a4426d81ee248a110c39d0bd217c41228221051506ce06583228017002c14380f7036508861018213053e1ed20d9c923078e002c12b839d0b9a0a141228213053e06cc54084548367173410185f10f690616122833b223105c609683ae820f02dc014400b82e20a241b3800b016a1204103810700da08640c2828906ce081c0368107043202d4117818b02160d6422a4107816a0a240838699030b122409cce8504cd041e103806d0be20a24117819f021a041c095845109961a6427291450981044e18a8bc48017120409c82ff17a605c41448367040e01b410c800b036601ec18a8c05225e006c089822506be1c543d3400b83ce027408d803f1f122d1c7898733001642bc02e8b4b140206e40c2421997a609b42c641b383ce2f4c54f82f5044104e624082f702e206cc09c831507de2f1440990c282730a2434c8dd1092601ec2f8828906ce22fc0998f890922128c0848443027206bc2ce884b00f209f20d9c2891eea086418a86990d3e0cf410983fb1f1206cc13342199eea17a414483671ba2124c05680b30f4e06cc2cb821907b610ea1f7ca9f224a1e0c24943a5918202cc44380450222147406582bd13dd0bde0b8828906ce0bdc05680b3074a120451d83ef08a204cc2658699067617f488c84c107b201ea1f7c17105120e94194848105ee1a642628a0307de204c7a388b91de613a42548ee700f50fbe45f849d0922042409c884b00f236fa1d2c17105ee02cc05685e905120d9c1948f75104e1e9c2cb821907b6114c2748dbf1de6214210cc5f106ce225c10c82110d3205ba10cc5f106ce225c19e8699043205ba17bc1710512248c17acf751d0a36fa11acaf5057a2e320b8c0f702e101ae12a897b114634e411a804900d505c634c817105ee0bd4122840f12463dd47428e6d022e064a17bc28b06c605c42ed8133071a0e1c49183291eea3a148d083a485eb018c7ba846882df1ab4229816f0a3905de7ba908302ee) (q (ReplayFast.packedGroup 6 0xcec01780e104f20952017c68d005e000c7cf91d304f20f0c46484d300f239b2017c81303f20aac78b866f0199006e017801b0232429c570833b0d3e0ba4172815b0d6e204c09c835e805f091408c8117062a3fc400d800301c21a7c0a48173178a048c133817b001633c403c81e7082a371c72a802f006e09da0bdc00300f22da4864884a82e7091400180d3042605cc146800b05fe097a0b9c24504220c5409c825709dd052640981f909923c5c2a281a10a461af4127401b872e046412283150292045c4a0881306c6027419480030d3e1a341d3807f08aa05cc091884d0982006c6028e6f10960f4c21284e9093233c40a18a011de62a844dd4173872602b414180031eea183c2ad890702e605ec03c8dea8233000c08c81b70bf1046608c807a842b370c67881e68233104c1cb839304e2204c141833f107209142fa83611df2080410a82170e12221c13181190b06109c2468523219e0f1a209c39704e2204c14180ad048a0e4c34f868d067e17d41b080350826446422d81f908bb13244d6445b87020f1e0bd83c688ab07e478b8096836f000c0db800a88a315fc005443d9de62aaa21dcab9087a2aea02dc05b029d0536398805c812b219c0a680950379103e5598ab709e22af212ac255114600c420744178a9a160c8f88472809337ec6f08cd100921f12209c71510aa1e9a1e3c97b078e07f2207c25512f634e45fe89e08817000c03c43ab800624e21aac3ab06aa0722201c00301fe2394200c00523822aea0a1c94b1372050c4d7427584ea14721ffc09d082d0ff60028ab11cd90fde25d85550aee3e4427988d3099d025e409809687df00146788f8a87cf1c3438a86f087c3225c13243df86ce160c0a8421fa07a33f410f402f9c86355c7228e3f005e33aa1a6c6e706990f763b58ed086a72ae4547882313b90b2e30b854884ff0d9c43d84e4812b02541a9827f05950bce04282f287b7037c11042f385e639bc0ad43d980160a3a1ebc1cf039a02144ec43d3a19221721e3c56d0ad637fa0fecdf71bba161c6d08d911bf207f46f243bb8bf20c2c1fb43a1874228421dcc19d155d0ed61079066876703fc3bd839d0391056e0ad8638875305ec29a84e080ab3e8402a82a4872b0e543c943a595fa25d21cac2d312fd0e061dc839286f717bc374801286eb23ac4698402800f0084003826e86e727241b8c2d31241024e137866b0126136a1abca1312e908be095822e86a317a43da434d8bd21b8428141018aae040205fc0bf23750cde84a822482d705ac2884319816a189a180c2050e0d005600a800311fd0b262ac82c885fb03bc3de42fb8156100217bc0ef0fd50406101810085eb1cd41ca42f1844a3c4c6cb42e7883a059c47e42dd825a04ac01442c395b22aea159c5cd13c64022134c20f1d5108be103806d045d0896112826905ba34d2134c2fd05f6351a112cda9043b36dc1808d3283ff36c46f882fd1b7d0776742834883870ba400382e6836315fc0b7c3c50955026e0b3809a80671dfc214861107c1004e00580130066018c19d857f17a643a475286a10b3500ce1ce800b002615fc86e8ac30905004e005857f07821324005857f1d4a004c0b780330712117c0d8806306760dd20d8c00b0afe3a9400980150bd2234c1e0816f0db60e2439a8403091a06bc172833b004d05d64bc82d3172105ce5ca839282df002c2bf816f09920f020b7c033026904e619d8245053e213209ac45f04cd04be789812f072604243cd4033a41e002e35080098016000434c8009075200cc49c405985d201ea01cd079032e0634178403380120ea4005823900660a14413827c8067002c11c803300720a1c02c882701f900ce005823920ce0024019828b04ae04e47e1833b01fa0b9421d807b1d0a00ec09a4139849608e483383290272034c8808945058e0acc19d816f02e601ec1a683d5099505ce8368079087505be19484e90b6d04e60ff833b01fa04a6172807a81fb004c2df40a984b221d203ac5751bae15b46e94053a0ce04e2004c03300a6171c5408053001200cc0058fb514f61654888816f0652131c262807480a700cc02980fd0015014e004800b00a600cc05484c7221e153409440a980160024029803306522f4c88883df07c2131453d8075826614940658bb71682070c26885251bd50026005805300ea00ec009800900662f4c17f83e10d320cec26382e90151056e1cc82e4808b01140bf413985ee156a094cbd3220a149a07ec05317a6163426283e08153117c736403381520ea4094800b001201bc03880330e461c6c0548061065216547da816f2222478c53d86990676131c262813906e6032c4e08b1716f61f345bc4033825217c4005868d001208e4037803301fa05cc0ad40338016002409482390d1a17c4019815b85ea09a209cc139004a05f2019c12901520bd400580090472239403780710d321a3439a85e90be20e9c16183b30a921acc3588033098a17240ee9117051500ce1b384cb06ae0eec25e845d02b602d407880ef02ea00cc1d28dbe82b745b489183d107fe06ca094c0a9001604a40ad84c7075205be2ca910e82b704a400580090152340419d869907521c6c00a85f100a6165403a9111002600ec0d782e50712099a094c00b001208e400a85e90be20184194816f11a60cec34c84c7099206c4134839d0732) (ReplayFast.packedGroup 6 0xd441a780228083000c22c828503fd00a6344800300f2131402284030d360a543b68c670d5645b42dc85b30006010405386c70126185c64c802908c2042c1a44093852a029c472847b03f6024c0fa8098814f1744130847a81231aac2d986830d1e0214202810109d60112042c76d18ce00ba019c695006600940008007047e021201ac03509950216001807901e203bc04e834904a211e201ac6750d8900ce07780250002001c11f800301563d0403c869503fe12dc1a440258d2a00cc04e8251000208fc0388033004a08f42d98035172603c47f7806f005e00a201ac0f1013a081431d8fef10e9009600080d500de00cc0788021013a0db403885b9004a00d426983cf0bfa2fb4423869b01aa0274128800100de03c40128071037a06ec22240358e36232c20c403381aa000411e90670b7216cc003806f00e245b435580f903ea021401080250d2a024436480a708c2131417180330e1a1c6c01a8acb0c9e03fa053c0250d921c6c01080d501f207d48b6800100de01c400184cb028e119c6fa841902fe0c0428e81b2812300043558085004a008442380910abe076c35a841081231aac42386c70ba6076a042c001047e001c2d985b9047a419c3b68c67005e21d406c86c7010a024434a800110ea035407c81f50a5202641cb822481330a3c4c18a968123000443a80d911a6035435587b511d60f9c07f86ad051e0e2404c82e50852444432a408581b2035407c81f50d56000c57588430be60d442948349010a0af44d18ae4810b035407c81f50a52000c2048225043a0a141158407163e08d47798e791b4a1e94262884f074100be32689a4800f000411e8007005e28e42d985b90e7a1a24042408d8e5a1b3a042c6ab104e000c02284eb0596049a022c28f010900be02280ad01560fd434a8045011a03bc0008091220602ac0568007047a08fc0174085904e020e0018400805f08941cb82ab03f2027412881bd0a6e0e5c39c802f063a03fc066404581de0274000823d000e209c0fc806f0006011443a82050aca0d9c3e584c90e7a020c26386891ea6433c1e7814f04a2068c0de8233014e27ec066404580020214022823f0d2a02f40d1819f044902f605e8000810b07e42324045808a07e40778007016a0a3406080850a8a1c24388859f072502160608045000e0a3488d80ef03f202140608045000e0a3405a83930bea12e2060c0ef03f20274881836d008a001c1468129055643ec3759103000208f400388270006064c1914045804a03bc04e81f9000201bc0388003200615dc1b680c1016a01142f4873902520aac47986d907fe021421b88d3035d01162bb81f900062f4c88280450e7a1172060c003211a17e2003c0010006080c0608021000e03cc2bb8287211a2462079c0010b6607e4000823d0406030400380ef01e60e74472808502221c6c38a85d10d2a195436340f3800e000410180c1004203cc14191030542041417b899e820b000400380ef00de07e410180c100420274079910306da0a0c05a823d00e202141df820303f216e439e82d9020a011422e40f3914e43c41d881da800f000410180c1004207e411e8a3922da3c9435580070b661cf434480f3114e0c6c13540f3852a01042b440078d5607e47928a390042080c0018577211e2e640f89123000e163c0798bd2800f17340108b99211e080c1cf800681e7133c15540c180e2228443a808f2201029e1c9852309fe3aec2fa405b897a016a04bc39d009501d62f7800a809327b415d8928807f265c07980d3094d00c607b81130062012419d8003007e07d405a819f0316030c2fc830b04fe11cc8e4403f807e14a40db80c0809303dc144839080631a8407b81130062062c05a81f5009225048a48118809303dc01881f50676453426e80968063044c0ad80f70062048c7c480310a5200fc0608133117e1314084810d0992029c14682450272280c26983a9042900c6294803f018209c409984c908ea0cec113800301c20a0c122827919e201d43608735106a212c20680791b9a332c0248031230e1f941c2407599e214a401f80c100ea0a0c13888bf021a3c4c1c9812f07022d1c19f90c91df210ac0fe415b822612840994149829a2d22094c1f919dd048e7c486f682330914002908319e22a8a08bc43b1545044e350801a820b0d9c39c815080b300147578ad480830a3c00181d704ba095c41c861708f500be0018105104e0bca015c73507ce0f94015401b81ee006c02080b503ea000c0708245102625048a6914900b20cec39a818508e200bc337854d0616407c2778f9f04a901667dd838b02260ff2020c003003602d40fa8245229a010404b91190a9a3e7c1f740418082091418a807a8083006c0fa914d048a000c05a85f901c2068c19d8185082e3e7c6788255022e032c2548b40805f0ec4848802a8037006c19d8119005e429c5708041048a1cd402c83af0eb10166122800304260f7c126805880832b8440980410182023c7a381288233006c017838f0d6600de07f83a6805f00bc122801b00061cd401b811900160a3401583df0d5e084c35982da823306dc37b849904e900de39a833b102609140fc8f1708aa093c2ab81b70d662b3a017c2450402006c001828905060e24017920d225e044c2af85510f4e18541648e6119e2461c5a4402f80360a0c14482451fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x8e4112406b8002001c19d80c880a3424407b402180424244101806b0932002c028406b80423ef4005909104060146082834c8043173413580210dda1e7c159403f8b9a07d40288009007e4244210826b2012359c1c58f45093a107201fc051001243fc035803f0db2146420f80d31f7607d414f8095099500fe0358051001243fc0fa807f00e21b6c1c588ad083e00fc003800106762412035c051001243fc03f806b00de01c436d86e307161ddc00c83e9021d01c60698051001207d403f85cd040642b422988ad05f60aa2037c06f03ea080c45682fb0716114c472406f81a6002487f81f50b9a080c07a90ad012201c403781a707c61314256406b81a6014400490ff1f7607d403f85cd04061bb428c8aeb00d6048c038806f1186132c0de85f710fe0b9c027406b80a2002412686ed01a643fc03588ad0162066c45491831ea901ae000917080a3421c02885f901a60e740fa8203050e266c12c800110ea074408a4051a12201ac02880f680d717342109091210e10ba028c0d1000e42440fa807f0b9a0f240359087031e15042f985f908a202cc02885fe80d742440fa85cd099601ac06080d9019e03e206cc20301a2236c000909103ea17345cc887504de08a408583bc81a31734008803b211e0c64137406b83ea0064068814b00d5015e2e682850a0e015a060d087212207d42e6851b031d01fe2e6857d0be6173410188eb0dbe1b4c06c800700fe030471d80b281b315f422c828701ed03062be84588167002c0644097820217bc0058939012e02cc06c8697207e239400940978bde002c0a7809701821ba46e240c1801638ec8018b49002603041678a50829f17bc0058e3b0be20f1480185a1029e004c0608a5103560cf20a7c5f10cca0f02080c5ef169223842f885e9059e24e41698a5112c602cc06981830d5a1cd41ba84ec812f025c22340b3820217bc5a488e10be217a449c82d3073a258c00380d30306156442180f7051202cc01882f08293034c0c141478e621cb45c840ab8c4602aa0a0c49919d904e62f780ff0b762cfa09ac2bb15f104be33c82368147183c051403381a600ca095c1ef1e4504a60b483ed06b1048e018824882273c4411240178baa478c0fd80dd06aa005a07dd031105d03c61bb836513e9036611d80d881df06440ed40ed8472000205bc10f125502ae0768976811302ac0778089016a00244b182d301e22d22044c0b7016a022404b805f05a2405c42240ef815602d4044805f00123eec078845f1c6d02ae00487788113002402f838d0e6a27541c680890cba198c05585570d5e070c8458009096609cc204805f13ca0cd41b289b48157002404484b301560e348b2827301f61acc36a811301dd03ee0448009096602ac13980fb022702d426140fb81121cd41c683670cc619742b3807f00be12cc123800922ca03ec0b3841d22fa461207dc0890e6a00241c6829106ce198c32e856700fe017c2598247015609bc84581691d2a27648be80fc815719743318735071a0d9c0c180ab1d1a0a4436a825b06e902ae32e86630306035c1c68367112e1cd4583805f0ffe028c2b3821305fa091a051c6af0bb10226004838d22ca002402f838d06ce1cd433b86a30cc6197405186b30d5e1b5443d80fb043602ac20e904f011202dc07740fb8cee02bc7498c6681570e3456789028147017c39a86770d4619743318009160e0e6c1c683671f7607243648bf707ba10c40554009822617bc07d809700be00242f485f1071a0d9c0518808822717bc08980fb012e017c004838d06ce230c1a683d0823301e453d845e8227000407dc05f0bde025c004824901f5028e39a80a309d903ee2f780fb012e017c00485e90be20e341b3873509da1b4c1ba806281f702d407b4097812e044c3bc8581093e03ea089c38d052a0e348aa8ff682230f9c2d8405f871a017c080869502130d9c39a85b30b720542080c05f071a0d9c2f481010cba1b1a080c101016a041600380f6820303cc1c68fbb08be025c03a81fe812f04047de405f81e6017c05a80970be20a1c7f58141054a018a04bc69500be0e3437b819f016a03cc7dd813480bf0e3402f85770529017e1c680970a3212ac7468e93025a04ac082800708c6006402f866504fd041604b838d020a03cc7dd866522aa01d422f81fe812f0424079838d06ce1cd43bc85e911a6044c2de8047012e10dc35881108227001c2ae838d06ce1de42f488d301e605ac084804702230e341b38fbb11d222bc7b48591099e132c74984c0821b0d948374109871a04240d680f307ee1de2084c1cf064d04167b287c90af605ba080d003036103ee05b8eaa81e717bc078c9ff071a0d9c1f386050c0e23aa077c1ad0526107413740d98af6050206ac3651661033600184df0801032612180008183157401840bd829226da055c2e11775029e113800119ed026601884770489024e38887190de502464618000810b081c03682010a8d020e33b9052808b04f41968422808304fc8424035800203da019c00101f500be51c8bf880530ccc19a898e800f000403885b91d4a001a012c1f30191001e34a8001047e08f4003802500660214014919700e2102c1a490ed083a00d2014c001047e08f4019876d18ce00bc000823f047a001c012803301221aac2dc85b300de01c4001802900f2010441381f10106) (ReplayFast.packedGroup 6 0x3fc38a806f05ea009c00084e906c60e341c48f17043e3bcc1b4403f8bc22c7a019c179023e04744e0401d823e178c56281b900c23b1c0c0401580ce00740198003056e005402482bb00a225d401f892112f20cd485187a50f1613244b78659014d01460198003002a01241bb801d0576019c0288921066a477c03b896c802b00cc00182b700ce007415d801512ea00fc264892112f225bc3968379024a02842638970802b000c49080f30e760cd4001897906f214e430c80151fbe3bcc4b7835702ca288a019c401072a00cc035801d057a27240368b83027e14b401981eb066a100450b811f06ee01c411a84c9026634d42f1914707121bec3b08b370f2e057c3a6829b068d01c609f87330bc501b60198395003a0af44e48401098a2dec0358a1702ae131c11a4033803a0af44e48b9121461ea4405806d1706131c11a8033098a2dea036c01d057a0e544e48b9121461e943b2837903d60cd4200813f00da08d40aa812509922dea036c9c90a722ed418b811b016a12c200ec067003a0e544d581eb15ee1cc4028800514fa0cd403883a30f52202c30082350e6213245778125014201b2038c37906ee2be403589ec80cf10e4322401d80a2019c00e83351355019e0018953086a44d43048aec803b000c4a981ef0b76001453e8067074a46644d58aed00ca031c00e806d898e2bc2033c067007e04d2033c3792341018e11380011aa10166109839e80af0014161404b800a24fc00c80cc805b047c016403d84ae0a9c15182110e2a00bc15a835e806f095c1ac81cd01f500be12b828a805b0cd46a54011805a07640e3803d005e004407c8723223a308c205877f01163b6c7cf402f805a1c440e3911e80230e7439180110e2200dc48f839b129a04f43bd803d005a01b4103871903b2254424c849f005e090c1228329002601841db86ef085a0654742922a805f004403682070cce440c0164011873a012c031805700da081c05b803d005a0e640e381cf005e17bc8f08011224612647098392805f012c0368207073a018c02b80b7005a1c8c3888631052a3ab401e802d0e320e643888499093e00ba02bc02d20060562025c39d0006191201ec02d073a012c01e806300023fdc2ae403d807a00b4036820720760912025c03d005a1c8c38881b4807b3d94016402f8d721bbc1c9402d854200b41ce8399005e2ca40258019187600f4036822d000a1624608856f0c42169c40d882100cd012e025802f00da081c0ea83990e46071c1ce805900ae24948c2912280b300f42d0839d0e461c443188394809700f403685a1040e0914639402f807a16840368207073600b42d48c1104a23004017881d0eb62e6c611402f80da300414c8061005a012c01e822d000a1624608856f0e321c441cd871f073a3cfc2d585a7182e0fc430c862507b20ecc4ca8a77005e475c02c404b865200b601e85a100da081c064803d0b4201b4103839d048e00b42ae8062807b30d41ce8251013a00f41ca806d040e076402540679daa3072025c5bb009500f6003855c8057089c033401b8d42131400d807100f600ac71d82c7221e01d4185402b8676006c39a807b007a1464378871909323e2401582b080e301ec00d8141007b006c39a83670dee024c01883bb0afe33b437b873506ce024c01883bb0afe0c2c262801b221e0b1a00dc03d0212044400d403d80e204e401e4071873a014200dc6f702121264038801a807b025c1b3803106161fbc43d820b0079025e2bb803c806317c4005801321d200c201ec07b098a0cec0a18097007a1bda04bc519136e02f408f8a00807b025c03d833b0e6a1bcc04984530d6600f411c80b0807b008449e401b89920cec39a86f70de245547c48719003600ac22f803c80f704e40884071899208e419d873500e202cc37b86f11f121c64015807a81670ca403a80b309d2001421e40b38de6114c35980b080e308e48aa80710a3201d422980b188920142033d1bd00ce01a4490404b80963b0401340a7823e0ddc18340818aca0202019c4f7006502560e083d68033000c00c409183ea17da047c3fb0ded02062ac812e80ff15e416c40718d6614641c587ac80df23ac683406b816a0e34001829500320a2a028c3ab01d100fe2dd8ac8806f16ec31b403383da14ea010c0310679006600c802103f200dc2fc802103f200640198019004200fc06985cd15d60e7403f81232202023c846403f804207e400c8037850e3c92010c06b00a200641ce807f004203dc07f88ad0d660e9c035805101ee22b4359801901a601fc01080ff0552023c20d8005073a00fc01b81db014e28d40378a2b050233c410684270a1a4322037c61b131100de00c807f00d6008402885cd006d01ae02880190bf20a1c77a40518032034c03f85cd000e000402890dd00de3c04035828504ae0cda037c00b01da2e72035c5f900a3001400c800101a601fc01080ff0552083c01f811706a500de57582488043173410185f1050e3bd400388d3036e020200cc0190bf2424401a909101ee001c0108ff122da0a1401f807f0b9a00dc2948f1304de08c41ae403780fe00841428224804300642e684510be5006684880f700320a14010807f000e38ec00584430101006602885cd04d642a4003807f20121acc00c90ff0e6a00dc2ff8242804300fc0108f890dda01fc028800100d6)) (q (ReplayFast.packedGroup 6 0xcd402b808902ea00d40f490e10f4a1d941698047028e008c0308001002a021c007803f1a6a049400b802b1bc62c7c1da8e851c4900fe00a800f00c2046c01d817102a640d409d813d007d0126107905104b216b2023c057011200d40118001002a0b1412b8fab20a204a406d895f034900d602b803506f20ddc4bc8089125100d61b98043006a018419a8b0f12ed010e0008015027a04fc4ae826912e100d61b9833512ee1cc402b801f004a0ddc1a5802d0f422abc3cb828b00020054125825712c2057c1a082d70a162572011c01f004a0dcc19a8377004600b455780e68047007c012837706e60cd4169811f1236000400a802304ae2cdc120815f041e2c7c09e82d701c6158c37f83a28047007c012837706e60cd4169811f000200547ba905116e22c7c297813d01c62cdc1c48023155e0baa011c373003e009408f800100460902012ca1705a624a2011c001002a083c014801f028e0dcc011895d06fa24a2011ccb106e6019413e401f800200545e78089004a05d40118027041e00a400f8043002e196401a4043802a2f3c0128373024a007c00b40359962351c2c68d530156353a015c1f70a2a3dbc80e81070359007e00a80250002009c01184c900561324109820f010e089400f84050232073414e9015001500ae00a80250002009c1078023070e0464005402784820002011c001048200440008249002a00945e780270046084c1078211011200ac1c3818d033a065c8368035054e0e0c1f184ad037a096c02180110002092400a820f0422021c28f85b90d8e09f4040804700b60882023cf4d017d00d60088015053a03bc147402b80560a74094828d0b1a0cda015c011054e3f4403f83368053102419a8370804718545a7860f01122f3c124802310be0ee414640278022000400a820f0422021c471817105ba04b41178fab0e2a18545a78167013621bc28784e322ae43bc1f18336804b32240004017802e2dea00cc37706ca285c0f18b36802f0b4c4b7400d888210cc4b6400b869243f43484001802a021c00585a1004a009c305873b0b6a16bc000893114a207bc006867708ae005c09880dd14ba293c531852f018e10d40b1898f00ca00642638a61027e187c7d2401980160094013800114a224c400a800d002e297421a85b5010e16bc39d860b08ae037453186770262293c00c8a65235e176c3a2400d803200043968025126207bc00580270b5e16d400a860b057e021c02a824b04b6095c1f58a4f01ba0dac5318fc70f2e1e8425983a2800300640058025004e16bc2da80150c160afc04382cd0e5a000402a895d0496096c12b832f07d6258406e836b12e63f1c3cb87a1074607ac490400180161a8401282cd004e002c00a80870c1619dc09889610b6a16bc39d845701ba25cc0b1801906d6039400b8f4d12da1cb44b1802912e20f3401a84c9000200ac0068cfa806b25c44b9801512de13c4227854b0bb646ba014c4c507b9005e00885b5010e16bc39d860b08ae037433b8f7504421a8400b4019804a00644bc82cd14d100960058007002a3c5c02384e900060b7c01a809d003201240058007002a034c4cd805f028e0094028802900ce1e9c7e8824b201e35b2023c00305be0064024800b000e0054069899b00be051c02380510052019c00c80030016001c00a80d305be266c023806300be01241bf80350f4e0a0c6e140678c2a01e2014c1e50a7a203c3d58028808f004401a800b000e0054069800305be266c0fc84c70f92011c34a84c903be04dc065849680530dfc01483a280c7014402f84fb0091017e03589d080a30da4532404997220b3c53440198016012400182df00be00540288a670e62018c42b8a4f003213a44e88029089a06a200cc0110016012400182df002a018c47285930f4e096c28f80190e6a021c047806f10aa0412031c04900060144533873100160b7c02f89d1002a021c309860f11d600a4226834b06ee1ea43b880071f2203dc894809d030d01460248003059e272419c800b000e2d240348cc10d42002a024c00b002a021c15f80270c1616d42d788d907d6107c12d80548017002c024805100ce018c038406b859e285a031c01100d6002c024805100ce018c000801501a607e47e584c9064a420c09b8ff7015a01b445d829f00ea26144db803300f901d600183ad0006005414b800500d201f4160826d04a61334291811f142e286450785a309e2340a035c00b009201ac0284067800200540018005179e019a038c05100920004001801500d601c4036861500f247fa038c035009101b600a80d31fa21e9c14180f1044501ae001800500cf0b3c55d405180920144264801114a2000400a8005145a0c940fc80d3133627444c78a5f026e3fdc090817700f901460248001002a034c0028a2d133600a41fc4049804e1f7c00a400b8016012400187370c6217bc15f40498016009c002918d002a1e9c125800101a61cd442b899b005203c40248a67131e2744527873103c2057c1d187a10f2e0d1c1a086a508ae0b5c5234049802a215c00080d3133603c467b82cf142e2cdc008815f059e272400a87a704960e9c35286b1068e2e243ce87710ae230dc5bd84c906d1002e00a860f0c16184c07f8715010e09ec47580490be2002c1e08f9f0932139401a837a80930054309860f010e09ec19486150c16) (ReplayFast.packedGroup 6 0x40ac4e184c50066270432c905d060a00b44e24025827a007400680030026051c00a800103d60cc41d187a50f22009c2f18024804f021c12b8fd3104e1c541038211061a0b541b088c502da221c2e2401d801a000400a8363004e03c2009c01d002a000400680350d82004c012c0f1000600544c28a1713ea07ac19a813d145e0b5c3d287a10f221e5c1868311040e1c041a18826803b008c00e89f0801b00ac012800d0d82004a006c02b007600f4006802500e6051c1b9811f027a017201ec02b06e600ac012897700762574039811f027a0532018c03112c100ee015800b00730cec000402b8002482400a40218022021c33885bb0bba1cec30586a308fa23341098242803700442ee85ed010e19c4305873b0392095c1cf82131e0d004e008802100020054043802b002601cc59c8257003605d4305873b0bba19c478381c90bda016200dc01504ae0cac0f280031fa6209c5c8814713961c541038a2f023e04f43d287650f220624186806105aa0d840ae85c5013a0602009c001002a469c009801b006b0e24013401b966e26d4398837c8027005400091a70046002c00d801300630b4c59b401384ae0e2442b86b3227a0d6c309860f012a004c17a401b802a00048d3800b06e6047c4b0838906ee006a015c023000200545848b210712469c013800d12b900860158021004600764d88023002a00048d3800d12ba2c7c3988335003900be001802e80430b5c1b7815f00020084177800b005e078408f813d065a00c4188870120fd00c616b836f0f1e1e24181402f85ae0dbc0af8015139207941958a2f0f4a1e843c8879706820d141258701104e081c187402180220b5c184836f02be0054194802f03ca00c401a860b13920dcc51780210f4203b43cb87db104d00d60088001006200548d28373004203b447240318002005404386630cba225c0a491a506e500be008832905ae0c241b7815f067e000400a8087023e04f42b1801b005e00c401a86d70cc619741f040358022005400085dd03c20ca40af8035004201840768153104e1d84125891c806b078419f827d006a01940718ba317c203f41724035945e25da018c6e9006100be000813320da19940178031802217bc018402f8022000409986650a521cd400a8087106a1ffc051802f0b6616e4363868b055e21ec10c402f802a000409986650e6a20d42ee84c507b6037c26484a1017a01e4156401b800234d40998665003500ae1b7815f067e0e4c0118b2106560b5c4e5811f027a34d42b1906d0696051c0018c5101c625e2011c001002a0cec107867710024004011800a805300ac00a8057080603b48a68005005100ae1b18001002a0014005800701e2009c014c37713b9009e06980870079008e069808720a2083c081825910ea030a00fc3350016000400a802311ca1c6c7f88049003d008e0008015041e007e19589b0800f0054005801f000e3f0c00a8001000a2aec4ce8ab908062a3c10382111546004409e833103ea00540698087000a41d43008061100e03d43c8809120562ad2003c00b003e0054070800500462aec4ce804b151e0cc478b80071a39008e00a8fc30015007e00081f5002a034c0439051041e129420180a9004d003e7e18014801b0b4c58f400b801a003c02b800b0712051c1c3802506e60b4c02185e2801b003c02b800b0712051c1c38025006a00a41b98977163e008c1a5813d00c202943d2400b806a00a400a802b0c1e184c007836306e60004043800d00c2002c11e801f163e04f413d81470331007e169800d00c200d4014800f06c60dcc4bb8043161d003601a8057003e008c017400b802a003401580350c2a1c3438d800f00ae004400a82a301b60714000824312be41e4147800b024e2a2c742400d805600540298615001e015c00082830482090c8cb8011006a00a400a802b0c2a003c13e80fd001a00e40be400d801636bc0068f4912ee03ac6934035802a00ac30a87150e1a1c6c007836306e6015c000820f20a209a44008321232a0124029825707963b9c09d81cb028a00ec03084e71e2209f40ee83490a8a132400683f309d2005c59b8b83066a06640b1844a8057004402b8001002a00ac107905120be0aa412b81d304820c7c07e848e8057003c1b1837300ae0054014802b006a02240ba804f12ee25744b081eb008e28ba027c057006a02240ba802b0052003c1b1837303d20b4c00a8b1f166e4384023c2d7007f1e943d087910f2e0c3482b9246806b00ac014800f06c60dcc012811f005e0b4c58f8b37027a057c16b80e30ac61bfc1a5402f804a246c014800f06c60dcc4bb804312ba25841048a2e805700a4007836306e6015c00a8257070e3f447ba82a51236009406280d7040e00ac0118977008625744b68a2f0a5e1e943d481bf0f2205841868973005b0b542fa402b802a015c000823d01760a3c13e80b91c7638d2007c37300ae005401a80230056009408f802d001e00bc039885701e100be83c8d34805b015c01a80230002005438d802d041e414419091950092095c0a2803b022500b601483730056009408f803500ae00541698377163e00b462a813d155e038c0178b368057015c01a802306e607a40008015011205d402382d300561c6c38a861516762cdc01f8b1f21be17041ea8b82807f083c8ca80af009200ec027402b86e6))) (q (q (ReplayFast.packedGroup 4 0x7242ed82c50d4a0bb40469147090e2cc417c803e803f000400a9209001a132400a8fc3003e2e341698974803f1e943c8800f002a00347e18025061a081c00e81eb0f52202c00f4025801a005416a82d700620e1c01b401f801a00547e19067013e14fa00ec00f001207ac09e87a50eca003400a8013171e1ccc00e8fc302e900760018979087e2d2a009c13d09922df4009800312f23fec5a54013801a00540ba80d313360184092815280131e843cb800d002a3eec1c681e300121cd4583916500262cd40868b8680271e943b28013008a2dda009c7a10f2e1ea4405915f01aa41bc598400f8f52202c011800d1362003c5908fbb071a002439a8b1d160e459458d915f162d003e39687a910161e943b28023001e2574585804121822c642638b1c801f003c006c013004a008c4f88b21001a007415c400d801a000c194801e803b009c012802313e207840098b21003a00543d287a90f161dc40178b0904ae0cd408f8033098a2c5c32c905d060a00b458d4033804a008c4f88027001a000c00981472156178a017c7711016004c0128023164200340018b1f13e2009c00e815f09fa2c5c585860109922c72013c025004626c2012c01d001a000c0098147002a00944c289cb03ca0cac1a5802f0f4a1ea44da878b0f221dc412b8827040e) (ReplayFast.packedGroup 3 0x547e18003001e0ca4004800d002a0dcc0f590a302ea3eec0f1801306ca00641698960802728bc9024003801e0ca400480010046005400191a700360b1473c801703d60e8c79186fd16422ce45c7813d05ae1d9c0094017924204ac4e5400f801a000400a8021000d002600887a50f22000400a8087001e002400b80030c161cec2ee8671234e006c49081c90bb6272c16289b503de1a9417688890cb2270c26289c0802f003400a8fc306e5002600787a50f16003400a801d003e00247e1801706f2049432c802506090026008801f003a003c00481eb027a1e8c41587a50eca000400a80870c161cec2ee86710036)) (q (ReplayFast.packedGroup 2 0xa447287a703d63c8c1038213047608e43d280990f22195c343869304ca013418686a505ae1b3454e8ee9081d002601c8007800603fc00080150106000400a9209000a000c4ce8a8f027a03fc00a800700162aec01489dd11ca07841038731066228bc3d2879120562ad42638ab91cea13145594003801a) (q (ReplayFast.packedGroup 1 0x3fc000801500ae07ac51780d311ca1e94109823b04721e4404c83130109002e008800500062af40158009151e001c19480ff000200540438057133a) (ReplayFast.packedGroup 0 0xc0028009151e267409e800b005600a455d80070652)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29496 : (runProg 6 (evenMask 217) (s29496,get4 s29496 0) p29496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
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
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h26 h32 h38 h76 h82 h88 h90 h96 h100 h102 h104 h108 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s29496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),(R (R Z6174 u18 18) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),Z7333,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4152 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1101 u18 18),Z5320,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2146,Z6595,Z2146,Z2146⟩,(R u127 Z3063 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z4612 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1307 26),Z5491,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2370 u38 38),(R Z6866 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3237 63)⟩,⟨⟨Z692,Z4898,Z692,Z692⟩,⟨(R u26 Z1517 26),(R (R Z5803 u38 38) u102 102),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2575 113),(R (R Z7185 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,Z5187,Z966,Z966⟩,⟨Z2016,(R (R Z6204 u18 18) u82 82),Z2016,Z2016⟩,⟨(R u24 Z2872 24),(R Z7615 u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z269 u38 38),Z4240,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1174,Z5360,Z1174,Z1174⟩,⟨(R u108 Z2177 108),Z6690,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u124 (R u108 Z3117 108) 124)⟩,⟨⟨Z472,(R (R (R Z4742 u38 38) u76 76) u102 102),Z472,Z472⟩,⟨Z1389,(R (R Z5624 u38 38) u102 102),Z1389,Z1389⟩,⟨(R Z2398 u102 102),Z6920,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3260 127)⟩,⟨⟨Z716,(R Z4945 u76 76),Z716,Z716⟩,⟨(R u32 (R u24 Z1624 24) 32),Z5955,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2647,(R (R Z7223 u18 18) u82 82),Z2647,Z2647⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5215,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2049,(R (R Z6230 u18 18) u82 82),Z2049,Z2049⟩,⟨(R u49 Z2932 49),(R Z7690 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4290,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5391,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2241,(R (R Z6752 u18 18) u82 82),Z2241,Z2241⟩,Z3177⟩,⟨⟨(R u15 Z525 15),Z4791,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1468 u31 31),(R (R (R Z5754 u38 38) u100 100) u102 102),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u108 Z2492 108),(R (R Z7049 u18 18) u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3317⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6052,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z7242 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3654⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,⟨Z1059,(R (R Z5279 u38 38) u102 102),Z1059,Z1059⟩,⟨Z2119,Z6512,Z2119,Z2119⟩,⟨Z2997,(R Z7751 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z353,(R (R (R Z4554 u38 38) u100 100) u102 102),Z353,Z353⟩,⟨Z1277,(R (R Z5445 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2343,Z6820,Z2343,Z2343⟩,Z3217⟩,⟨⟨(R u15 Z622 15),(R (R Z4840 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R Z5779 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z7133,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3432⟩,⟨⟨(R u15 Z759 15),Z5081,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1815 u100 100),Z6119,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2776 u38 38),(R (R Z7263 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,(R Z5154 u100 100),Z922,Z922⟩,⟨Z1913,(R (R Z6186 u18 18) u82 82),Z1913,Z1913⟩,⟨(R u127 Z2840 127),Z7352,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4192,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1122,Z5326,Z1122,Z1122⟩,⟨Z2156,Z6615,Z2156,Z2156⟩,(R u124 (R u108 Z3105 108) 124)⟩,⟨⟨(R u65 Z437 65),Z4652,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R (R Z5589 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2377,(R (R Z6901 u18 18) u82 82),Z2377,Z2377⟩,(R u127 Z3248 127)⟩,⟨⟨Z697,(R Z4921 u76 76),Z697,Z697⟩,⟨Z1535,(R (R Z5808 u38 38) u102 102),Z1535,Z1535⟩,⟨(R u49 Z2598 49),(R (R Z7192 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z975 24),Z5196,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2025 u104 104),(R (R Z6210 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2880,(R Z7645 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R Z273 u38 38),Z4256,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1180 u88 88),(R Z5377 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2187,Z6703,Z2187,Z2187⟩,(R u63 Z3128 63)⟩,⟨⟨Z481,(R (R Z4759 u38 38) u102 102),Z481,Z481⟩,⟨Z1394,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6975 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨Z720,(R Z4951 u76 76),Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5964 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2670,(R (R Z7227 u18 18) u82 82),Z2670,Z2670⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3982,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5240,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2053 u38 38),Z6280,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2947 113),(R Z7698 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4310,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5397,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6756 u18 18) u82 82),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3195⟩,⟨⟨(R u79 Z555 79),Z4796,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1478,Z1478⟩,⟨(R u49 Z2518 49),(R Z7100 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3321⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1763 u102 102),Z6071,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2731 113),(R (R Z7247 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3668⟩⟩,⟨⟨⟨Z161,(R Z4060 u76 76),Z161,Z161⟩,⟨Z1071,(R (R Z5284 u38 38) u102 102),Z1071,Z1071⟩,⟨Z2128,Z6556,Z2128,Z2128⟩,⟨Z3008,Z7765,Z3008,Z3008⟩⟩,⟨⟨Z366,(R Z4580 u100 100),Z366,Z366⟩,⟨(R Z1285 u90 90),(R Z5469 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,Z6826,Z2348,Z2348⟩,Z3221⟩,⟨⟨(R u79 Z647 79),(R Z4865 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1503 32),(R Z5787 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2541,Z7142,Z2541,Z2541⟩,Z3439⟩,⟨⟨(R u15 Z763 15),Z5090,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,Z6135,Z1822,Z1822⟩,⟨Z2788,(R (R Z7270 u18 18) u82 82),Z2788,Z2788⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z949,(R (R Z5159 u38 38) u102 102),Z949,Z949⟩,⟨(R Z1922 u102 102),(R (R Z6194 u18 18) u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),Z7425,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4214 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1126 u88 88),Z5344,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u108 Z2166 108),(R Z6640 u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u124 (R u108 Z3109 108) 124)⟩,⟨⟨(R u65 Z447 65),Z4680,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1364 u31 31),(R Z5613 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2384,(R (R Z6906 u18 18) u82 82),Z2384,Z2384⟩,(R u127 Z3252 127)⟩,⟨⟨Z705,(R Z4930 u76 76),Z705,Z705⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5815 u38 38) u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2623 113),(R (R Z7198 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z987 24),Z5201,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2035,(R (R Z6219 u18 18) u82 82),Z2035,Z2035⟩,⟨(R Z2907 u88 88),(R Z7653 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z284,(R Z4274 u100 100),Z284,Z284⟩,⟨(R u24 Z1185 24),(R (R Z5382 u38 38) u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2212 u44 44),Z6736,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z507 u76 76),(R (R Z4775 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 Z1400 32),(R (R Z5673 u38 38) u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7040 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5995,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2680,(R (R (R Z7231 u18 18) u82 82) u104 104),Z2680,Z2680⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1045,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1045,Z1045⟩,⟨Z2090,Z6407,Z2090,Z2090⟩,⟨(R u113 Z2956 113),(R Z7716 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4360,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1201 24),Z5404,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2318,(R (R Z6762 u18 18) u82 82),Z2318,Z2318⟩,Z3203⟩,⟨⟨Z579,(R Z4803 u100 100),Z579,Z579⟩,⟨Z1482,(R Z5768 u100 100),Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z7112,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3328⟩,⟨⟨(R u79 Z750 79),(R (R Z5064 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1786,Z6080,Z1786,Z1786⟩,⟨(R u113 Z2739 113),(R (R Z7253 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3686⟩⟩,⟨⟨⟨Z179,(R (R Z4084 u76 76) u100 100),Z179,Z179⟩,⟨Z1076,Z5292,Z1076,Z1076⟩,⟨Z2134,(R Z6574 u104 104),Z2134,Z2134⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7795,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z390,(R (R Z4594 u38 38) u102 102),Z390,Z390⟩,⟨(R u26 Z1291 26),(R (R Z5475 u38 38) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2354,Z6839,Z2354,Z2354⟩,Z3225⟩,⟨⟨(R u79 Z658 79),(R (R Z4870 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1507 26),(R (R Z5793 u38 38) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2546 49),Z7159,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3456⟩,⟨⟨(R u15 Z767 15),(R (R Z5118 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1830,(R Z6144 u104 104),Z1830,Z1830⟩,⟨Z2797,(R (R (R Z7277 u18 18) u82 82) u104 104),Z2797,Z2797⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R (R Z5164 u38 38) u102 102),Z960,Z960⟩,⟨Z2001,(R (R Z6199 u18 18) u82 82),Z2001,Z2001⟩,⟨Z2859,Z7567,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z4222,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1130 24),Z5351,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2173 108),Z6662,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u124 (R u108 Z3113 108) 124)⟩,⟨⟨Z455,Z4718,Z455,Z455⟩,⟨Z1381,(R (R Z5619 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2393,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2393,Z2393⟩,(R u127 Z3256 127)⟩,⟨⟨Z711,(R Z4940 u76 76),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5915,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z7216 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,Z5207,Z1004,Z1004⟩,⟨Z2039,(R (R Z6224 u18 18) u82 82),Z2039,Z2039⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7671 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z294,Z4282,Z294,Z294⟩,⟨(R u24 Z1189 24),(R (R Z5386 u38 38) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 Z2219 108),Z6745,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4786,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1411 32),(R (R Z5679 u38 38) u102 102),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2454,(R (R Z7044 u18 18) u82 82),Z2454,Z2454⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5015 u76 76) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1735 u38 38),Z6031,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2688 124),(R (R Z7238 u18 18) u82 82),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1052,(R Z5274 u100 100),Z1052,Z1052⟩,⟨Z2109,Z6472,Z2109,Z2109⟩,⟨(R u26 Z2984 26),(R Z7734 u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4456,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1251,Z5416,Z1251,Z1251⟩,⟨Z2330,Z6784,Z2330,Z2330⟩,Z3211⟩,⟨⟨(R Z590 u44 44),Z4809,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1494,(R Z5773 u100 100),Z1494,Z1494⟩,⟨(R u113 Z2531 113),(R Z7121 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩,⟨⟨(R u79 Z754 79),Z5075,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,Z6100,Z1808,Z1808⟩,⟨Z2750,(R (R Z7257 u18 18) u82 82),Z2750,Z2750⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4112 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1086,Z5315,Z1086,Z1086⟩,⟨Z2142,Z6586,Z2142,Z2142⟩,(R u127 Z3056 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4606 u38 38) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1298 26),(R (R Z5480 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2361,Z6848,Z2361,Z2361⟩,Z3229⟩,⟨⟨Z671,(R (R Z4875 u38 38) u102 102),Z671,Z671⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R Z5798 u38 38) u102 102),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2569 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3465⟩,⟨⟨(R u79 Z793 79),Z5132,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1843 u44 44),Z6159,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2803 u102 102),(R (R Z7289 u18 18) u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5149 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),(R (R Z6176 u18 18) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z7334,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z199 1),Z4164,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1110,Z5321,Z1110,Z1110⟩,⟨Z2153,(R Z6604 u104 104),Z2153,Z2153⟩,(R u124 Z3099 124)⟩,⟨⟨(R u1 Z424 1),(R (R Z4618 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z5496,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R Z2373 u38 38),Z6878,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u63 Z3239 63)⟩,⟨⟨Z694,(R Z4905 u76 76),Z694,Z694⟩,⟨(R u26 Z1518 26),(R (R Z5804 u38 38) u102 102),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2593 u82 82),(R (R Z7186 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,Z5191,Z967,Z967⟩,⟨Z2019,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2019,Z2019⟩,⟨(R u24 Z2875 24),(R Z7617 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z270 u38 38),Z4242,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1176 u88 88),(R (R (R Z5373 u38 38) u100 100) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2178 108),Z6691,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u124 Z3119 124)⟩,⟨⟨(R u26 Z473 26),(R Z4748 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1390,Z5629,Z1390,Z1390⟩,⟨(R Z2399 u102 102),Z6971,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3261 127)⟩,⟨⟨Z717,(R Z4946 u76 76),Z717,Z717⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5959,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2666,(R (R Z7224 u18 18) u82 82),Z2666,Z2666⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5219,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2050,(R (R Z6231 u18 18) u82 82),Z2050,Z2050⟩,⟨(R u113 Z2940 113),Z7694,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4292,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1194 24),Z5392,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 Z2269 108),(R (R Z6753 u18 18) u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3187⟩,⟨⟨(R u15 Z531 15),Z4792,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1469 u31 31),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u108 Z2493 108),(R (R Z7050 u18 18) u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3318⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6060,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2707 49),(R (R Z7244 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩⟩,⟨⟨⟨Z158,(R Z4054 u76 76),Z158,Z158⟩,⟨Z1063,(R (R Z5280 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2121,Z6535,Z2121,Z2121⟩,⟨(R u124 Z3002 124),(R Z7753 u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1280,Z5447,Z1280,Z1280⟩,⟨Z2344,Z6821,Z2344,Z2344⟩,Z3218⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,(R Z5782 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z7134,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3433⟩,⟨⟨(R u15 Z760 15),Z5082,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z6131,Z1817,Z1817⟩,⟨(R Z2778 u38 38),(R (R Z7264 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z5156 u100 100),Z940,Z940⟩,⟨(R Z1918 u102 102),(R (R Z6188 u18 18) u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),Z7353,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4194,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5340,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 Z2163 108),Z6623,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u124 Z3106 124)⟩,⟨⟨(R u65 Z440 65),Z4660,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1343,Z1343⟩,⟨Z2378,(R (R Z6902 u18 18) u82 82),Z2378,Z2378⟩,(R u127 Z3249 127)⟩,⟨⟨Z702,(R Z4922 u76 76),Z702,Z702⟩,⟨Z1536,(R (R Z5810 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2610 49),(R (R Z7193 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3566⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R u24 Z976 24),(R Z5198 u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2027 u104 104),(R (R Z6211 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2886,Z7646,Z2886,Z2886⟩⟩,⟨⟨Z275,Z4262,Z275,Z275⟩,⟨Z1181,(R Z5378 u100 100),Z1181,Z1181⟩,⟨Z2189,(R (R Z6714 u18 18) u82 82),Z2189,Z2189⟩,(R u63 Z3140 63)⟩,⟨⟨Z492,Z4768,Z492,Z492⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5665 u100 100),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6979,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨Z721,(R (R (R Z4957 u38 38) u76 76) u102 102),Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5982,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u60 60),(R (R Z7228 u18 18) u82 82),(R Z2671 u60 60),(R Z2671 u60 60)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,Z5244,Z1023,Z1023⟩,⟨(R Z2054 u38 38),Z6308,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2952 113),Z7702,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4312,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1198 24),Z5399,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3199⟩,⟨⟨(R u79 Z556 79),Z4798,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1479,Z1479⟩,⟨(R u49 Z2524 49),Z7107,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3324⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z6072,Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R (R Z7248 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3680⟩⟩,⟨⟨⟨Z164,(R Z4064 u76 76),Z164,Z164⟩,⟨Z1072,Z5285,Z1072,Z1072⟩,⟨Z2130,Z6559,Z2130,Z2130⟩,⟨(R Z3016 u90 90),Z7767,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4588 u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1286 u90 90),(R Z5470 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2349,Z6829,Z2349,Z2349⟩,Z3222⟩,⟨⟨(R u79 Z648 79),(R Z4867 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1504 32),(R (R Z5790 u38 38) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2542 49),(R Z7152 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3451⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5092 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1824,Z6136,Z1824,Z1824⟩,⟨Z2790,(R (R (R Z7274 u18 18) u82 82) u104 104),Z2790,Z2790⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R (R Z5160 u38 38) u102 102),Z950,Z950⟩,⟨Z1923,(R (R Z6195 u18 18) u82 82),Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z7444,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4216 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1127 u82 82),Z5345,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2168,(R Z6642 u104 104),Z2168,Z2168⟩,(R u124 Z3110 124)⟩,⟨⟨(R u65 Z449 65),Z4684,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1366 u31 31),(R Z5614 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2386,(R (R Z6907 u18 18) u82 82),Z2386,Z2386⟩,(R u127 Z3253 127)⟩,⟨⟨Z706,(R Z4934 u76 76),Z706,Z706⟩,⟨(R (R Z1549 u90 90) u96 96),Z5847,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2624 113),(R (R Z7199 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z988 24),Z5202,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2036,(R (R Z6220 u18 18) u82 82),Z2036,Z2036⟩,⟨(R (R Z2908 u88 88) u104 104),Z7654,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z285,(R Z4276 u100 100),Z285,Z285⟩,⟨(R u24 Z1186 24),(R (R Z5383 u38 38) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2214 u44 44),Z6737,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4780,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R (R Z5675 u38 38) u102 102),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7041 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u15 Z727 15),(R Z4988 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6007,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2682 124),(R (R Z7235 u18 18) u82 82),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4012 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1046,(R Z5269 u100 100),Z1046,Z1046⟩,⟨Z2104,Z6408,Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R Z7717 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4444,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5407,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2326,(R (R Z6763 u18 18) u82 82),Z2326,Z2326⟩,Z3208⟩,⟨⟨Z586,(R (R Z4804 u38 38) u102 102),Z586,Z586⟩,⟨Z1490,(R Z5769 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z7116,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3351⟩,⟨⟨(R u79 Z751 79),Z5066,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1787,Z6087,Z1787,Z1787⟩,⟨(R u113 Z2743 113),(R (R Z7254 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3688⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1078 24),Z5295,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2135,Z6578,Z2135,Z2135⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7831 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4598 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1292 26),(R (R Z5476 u38 38) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2355,Z6840,Z2355,Z2355⟩,Z3226⟩,⟨⟨(R u79 Z659 79),(R (R Z4871 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R (R Z5795 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z7162,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3460⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5128 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1831,Z6147,Z1831,Z1831⟩,⟨(R Z2800 u102 102),(R (R Z7279 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z5168,Z961,Z961⟩,⟨Z2002,(R (R Z6200 u18 18) u82 82),Z2002,Z2002⟩,⟨Z2865,(R Z7581 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z244,Z4224,Z244,Z244⟩,⟨(R u24 Z1132 24),(R Z5353 u100 100),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u108 Z2174 108),Z6663,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u124 (R u108 Z3114 108) 124)⟩,⟨⟨Z459,(R Z4733 u76 76),Z459,Z459⟩,⟨Z1382,(R (R Z5620 u38 38) u102 102),Z1382,Z1382⟩,⟨(R Z2395 u102 102),(R (R Z6914 u18 18) u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3257 127)⟩,⟨⟨Z712,(R (R Z4942 u76 76) u100 100),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5931,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,(R Z5212 u100 100),Z1005,Z1005⟩,⟨Z2040,(R (R Z6226 u18 18) u82 82),Z2040,Z2040⟩,⟨Z2912,Z7677,Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),Z4284,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R Z5387 u38 38) u102 102),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 Z2223 108),(R (R Z6748 u18 18) u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3165 127)⟩,⟨⟨Z512,Z4787,Z512,Z512⟩,⟨(R u124 Z1429 124),Z5704,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2477 u44 44),(R (R Z7045 u18 18) u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u15 Z732 15),(R (R Z5017 u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1736,(R (R Z6034 u18 18) u82 82),Z1736,Z1736⟩,⟨(R u124 Z2691 124),(R (R Z7239 u18 18) u82 82),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1053,(R Z5276 u100 100),Z1053,Z1053⟩,⟨Z2110,Z6500,Z2110,Z2110⟩,⟨(R Z2986 u60 60),Z7738,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4476 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1254,(R (R Z5434 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2338,Z6790,Z2338,Z2338⟩,Z3212⟩,⟨⟨(R Z591 u44 44),Z4810,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1495,(R Z5775 u100 100),Z1495,Z1495⟩,⟨(R u113 Z2532 113),Z7128,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3378⟩,⟨⟨(R u79 Z755 79),(R Z5078 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1812 u100 100),(R (R Z6102 u18 18) u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2753,(R (R (R Z7258 u18 18) u82 82) u104 104),Z2753,Z2753⟩,Z3692⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4126,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1090 24),(R Z5317 u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2143,Z6587,Z2143,Z2143⟩,(R u127 Z3057 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4607 u38 38) u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1300 26),Z5481,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2364,(R Z6849 u104 104),Z2364,Z2364⟩,(R u63 Z3232 63)⟩,⟨⟨Z684,Z4880,Z684,Z684⟩,⟨(R u32 Z1514 32),(R (R Z5799 u38 38) u102 102),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2570 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5134,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z6163,Z1871,Z1871⟩,⟨(R Z2804 u102 102),(R (R Z7290 u18 18) u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5150 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R (R Z6182 u18 18) u82 82),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z7336 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4168,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,Z5323,Z1111,Z1111⟩,⟨Z2154,Z6607,Z2154,Z2154⟩,(R u124 (R u108 Z3100 108) 124)⟩,⟨⟨(R u1 Z426 1),Z4636,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1311 26),Z5503,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2374 u38 38),Z6882,(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u63 Z3241 63)⟩,⟨⟨Z695,(R (R (R Z4912 u38 38) u76 76) u102 102),Z695,Z695⟩,⟨(R u26 Z1519 26),(R (R Z5806 u38 38) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2594,(R (R Z7190 u18 18) u82 82),Z2594,Z2594⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5193,Z969,Z969⟩,⟨Z2022,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2022,Z2022⟩,⟨(R u24 Z2877 24),(R Z7636 u104 104),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z271 u38 38),Z4244,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1177 u88 88),(R Z5375 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2181,Z6695,Z2181,Z2181⟩,Z3124⟩,⟨⟨(R u26 Z475 26),Z4752,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1392,Z5640,Z1392,Z1392⟩,⟨(R Z2400 u102 102),Z6972,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3262 127)⟩,⟨⟨Z718,(R Z4948 u76 76),Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5962 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u60 60),(R (R Z7225 u18 18) u82 82),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3616⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R (R Z1019 u82 82) u88 88),Z5221,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2051 u38 38),(R (R Z6232 u18 18) u82 82),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2943 113),Z7695,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z4298,Z300,Z300⟩,⟨(R u24 Z1195 24),Z5393,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z6754 u18 18) u82 82),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3189⟩,⟨⟨(R u79 Z550 79),Z4793,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1470 u31 31),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2504 u104 104),(R (R Z7051 u18 18) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3319⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6066,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2719 49),(R (R Z7245 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3663⟩⟩,⟨⟨⟨Z159,(R Z4056 u76 76),Z159,Z159⟩,⟨Z1064,(R (R Z5281 u38 38) u102 102),Z1064,Z1064⟩,⟨Z2122,Z6547,Z2122,Z2122⟩,⟨(R u124 Z3003 124),Z7755,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4574 u100 100),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1282 u90 90),(R (R (R Z5464 u38 38) u100 100) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,(R Z6822 u104 104),Z2345,Z2345⟩,Z3219⟩,⟨⟨(R u79 Z645 79),(R Z4860 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5783 u100 100),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2538 113),Z7136,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3434⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5084,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1819,Z6132,Z1819,Z1819⟩,⟨Z2781,(R (R Z7268 u18 18) u82 82),Z2781,Z2781⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R Z5157 u38 38) u102 102),Z941,Z941⟩,⟨(R Z1919 u102 102),(R (R Z6190 u18 18) u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),Z7359,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4202,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5342 u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u108 Z2164 108),Z6624,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u124 (R u108 Z3107 108) 124)⟩,⟨⟨(R u65 Z441 65),Z4664,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1362 u31 31),(R Z5610 u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2380,(R (R Z6904 u18 18) u82 82),Z2380,Z2380⟩,(R u127 Z3250 127)⟩,⟨⟨Z703,(R (R Z4927 u76 76) u100 100),Z703,Z703⟩,⟨Z1546,(R (R Z5811 u38 38) u102 102),Z1546,Z1546⟩,⟨(R u113 Z2621 113),(R (R Z7194 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z977 24),(R (R Z5199 u38 38) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2028 u104 104),(R (R Z6212 u18 18) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2896,Z7649,Z2896,Z2896⟩⟩,⟨⟨Z276,Z4264,Z276,Z276⟩,⟨(R u24 Z1183 24),(R Z5379 u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2203,Z6719,Z2203,Z2203⟩,(R u127 Z3151 127)⟩,⟨⟨Z503,Z4769,Z503,Z503⟩,⟨(R u26 Z1397 26),(R Z5668 u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7035,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z722,(R Z4963 u76 76),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5984,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u60 60),(R (R Z7229 u18 18) u82 82),(R Z2673 u60 60),(R Z2673 u60 60)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3986,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R Z5248 u100 100),Z1025,Z1025⟩,⟨Z2083,Z6320,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z7704,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4332 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5400,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2295,(R (R Z6760 u18 18) u82 82),Z2295,Z2295⟩,Z3200⟩,⟨⟨(R u79 Z557 79),Z4800,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R Z5761 u100 100),Z1480,Z1480⟩,⟨(R u113 Z2525 113),Z7108,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3325⟩,⟨⟨(R u79 Z748 79),Z5057,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1770,(R Z6076 u104 104),Z1770,Z1770⟩,⟨(R u113 Z2733 113),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3683⟩⟩,⟨⟨⟨Z165,(R Z4070 u76 76),Z165,Z165⟩,⟨Z1074,Z5288,Z1074,Z1074⟩,⟨Z2131,Z6563,Z2131,Z2131⟩,⟨Z3018,(R Z7779 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4592 u38 38) u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1287,(R (R Z5473 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2351,(R Z6832 u104 104),Z2351,Z2351⟩,Z3223⟩,⟨⟨(R u79 Z656 79),(R (R Z4868 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1505 26),(R (R Z5791 u38 38) u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2543 49),(R Z7155 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3452⟩,⟨⟨(R u15 Z765 15),(R (R Z5093 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1825,Z6139,Z1825,Z1825⟩,⟨Z2792,(R (R (R Z7275 u18 18) u82 82) u104 104),Z2792,Z2792⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,(R (R Z5161 u38 38) u102 102),Z951,Z951⟩,⟨Z1977,(R (R Z6196 u18 18) u82 82),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z7450,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4218 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5346,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2169,(R Z6648 u104 104),Z2169,Z2169⟩,(R u124 (R u108 Z3111 108) 124)⟩,⟨⟨(R u65 Z450 65),Z4700,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R Z5616 u100 100),Z1369,Z1369⟩,⟨Z2387,(R (R Z6908 u18 18) u82 82),Z2387,Z2387⟩,(R u127 Z3254 127)⟩,⟨⟨Z708,(R Z4937 u76 76),Z708,Z708⟩,⟨(R Z1550 u96 96),Z5851,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2632 113),(R (R Z7200 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z989 24),Z5204,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2037,(R (R Z6222 u18 18) u82 82),Z2037,Z2037⟩,⟨(R (R Z2909 u88 88) u104 104),Z7657,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z287,(R (R Z4278 u38 38) u102 102),Z287,Z287⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R Z5384 u38 38) u102 102),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 Z2217 108),Z6738,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4781,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R (R Z5676 u38 38) u102 102),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7042 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,Z6015,Z1712,Z1712⟩,⟨(R u124 Z2684 124),(R (R Z7236 u18 18) u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4014 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1048,(R Z5270 u100 100),Z1048,Z1048⟩,⟨Z2107,Z6451,Z2107,Z2107⟩,⟨Z2961,Z7730,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z4446,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,Z5412,Z1235,Z1235⟩,⟨Z2328,Z6767,Z2328,Z2328⟩,Z3209⟩,⟨⟨(R Z588 u44 44),Z4806,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1491,(R Z5770 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z7117,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3352⟩,⟨⟨(R u79 Z752 79),Z5070,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,Z6091,Z1788,Z1788⟩,⟨(R u113 Z2744 113),(R (R Z7255 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4088 u38 38) u76 76) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1079 24),Z5307,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2136,Z6579,Z2136,Z2136⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7839,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4604 u38 38) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1294 26),(R (R Z5477 u38 38) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2358,(R Z6841 u104 104),Z2358,Z2358⟩,Z3227⟩,⟨⟨(R u79 Z660 79),(R (R Z4872 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R (R Z5796 u38 38) u102 102),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u49 Z2549 49),Z7169,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3462⟩,⟨⟨(R u79 Z786 79),(R (R Z5129 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1834,Z6148,Z1834,Z1834⟩,⟨Z2801,(R (R Z7282 u18 18) u82 82),Z2801,Z2801⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z964,Z5169,Z964,Z964⟩,⟨Z2003,(R (R Z6202 u18 18) u82 82),Z2003,Z2003⟩,⟨(R u24 Z2866 24),(R Z7590 u104 104),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z247,Z4232,Z247,Z247⟩,⟨Z1167,(R (R Z5354 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u108 Z2175 108),Z6667,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u124 Z3115 124)⟩,⟨⟨(R u26 Z462 26),(R Z4735 u76 76),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1383,(R (R Z5621 u38 38) u102 102),Z1383,Z1383⟩,⟨(R Z2396 u102 102),(R (R Z6915 u18 18) u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3258 127)⟩,⟨⟨Z714,(R (R (R Z4943 u38 38) u76 76) u102 102),Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5939,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z7218 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,(R (R Z5213 u38 38) u102 102),Z1006,Z1006⟩,⟨Z2047,(R (R Z6227 u18 18) u82 82),Z2047,Z2047⟩,⟨(R u49 Z2920 49),Z7685,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4286,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z5389 u38 38) u102 102),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u108 Z2224 108),(R (R Z6749 u18 18) u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z518 15),(R Z4789 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5706,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2478,(R (R (R Z7046 u18 18) u82 82) u104 104),Z2478,Z2478⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u15 Z734 15),(R (R Z5018 u76 76) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),(R (R Z6035 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2696 u100 100),(R (R Z7240 u18 18) u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1057,(R (R Z5277 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2115,Z6504,Z2115,Z2115⟩,⟨(R u124 Z2992 124),Z7740,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4478 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1273,Z5436,Z1273,Z1273⟩,⟨Z2339,Z6818,Z2339,Z2339⟩,Z3213⟩,⟨⟨Z618,(R (R Z4829 u38 38) u102 102),Z618,Z618⟩,⟨Z1496,(R Z5776 u100 100),Z1496,Z1496⟩,⟨(R u113 Z2533 113),(R Z7130 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3380⟩,⟨⟨(R u79 Z757 79),(R (R Z5079 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1813 u100 100),(R (R Z6103 u18 18) u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2768,(R (R Z7261 u18 18) u82 82),Z2768,Z2768⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4128,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1091 24),(R (R Z5318 u38 38) u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2144,Z6588,Z2144,Z2144⟩,(R u127 Z3061 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4608 u38 38) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1301 26),Z5488,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2367,Z6853,Z2367,Z2367⟩,(R u63 Z3233 63)⟩,⟨⟨Z689,Z4886,Z689,Z689⟩,⟨(R u32 Z1515 32),(R (R Z5801 u38 38) u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2572 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5135,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z6170 u18 18) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2805 u102 102),(R (R Z7291 u18 18) u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5153 u100 100),Z917,Z917⟩,⟨Z1912,(R (R Z6184 u18 18) u82 82),Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z7340,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4190,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1112,Z5324,Z1112,Z1112⟩,⟨Z2155,Z6608,Z2155,Z2155⟩,(R u124 Z3101 124)⟩,⟨⟨(R u65 Z434 65),Z4640,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5507,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2375,(R (R Z6884 u18 18) u82 82),Z2375,Z2375⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨Z696,(R Z4917 u76 76),Z696,Z696⟩,⟨Z1534,(R (R Z5807 u38 38) u102 102),Z1534,Z1534⟩,⟨(R u49 Z2597 49),(R (R Z7191 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5195,Z970,Z970⟩,⟨(R Z2024 u104 104),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u24 Z2878 24),Z7643,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z272 u38 38),Z4254,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1179 u88 88),(R Z5376 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2182,Z6700,Z2182,Z2182⟩,(R u63 Z3127 63)⟩,⟨⟨(R u26 Z478 26),Z4756,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1393,Z5647,Z1393,Z1393⟩,⟨Z2401,Z6973,Z2401,Z2401⟩,(R u127 Z3263 127)⟩,⟨⟨Z719,(R Z4949 u76 76),Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5963 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2669 u60 60),(R (R Z7226 u18 18) u82 82),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3976 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1021 u88 88),(R (R Z5238 u38 38) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2052 u38 38),Z6248,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2946 113),Z7696,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4300,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5396,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6755 u18 18) u82 82),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3194⟩,⟨⟨(R u79 Z551 79),Z4795,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1471 u31 31),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2514 49),(R (R Z7052 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3320⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1762 u100 100),Z6067,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z7246 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩⟩,⟨⟨⟨Z160,(R Z4058 u76 76),Z160,Z160⟩,⟨Z1070,(R (R Z5282 u38 38) u102 102),Z1070,Z1070⟩,⟨Z2125,Z6555,Z2125,Z2125⟩,⟨(R u124 Z3005 124),Z7758,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4576 u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1283 u90 90),(R Z5466 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,Z6823,Z2347,Z2347⟩,Z3220⟩,⟨⟨(R u79 Z646 79),(R Z4861 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1502 32),(R Z5785 u100 100),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2540 113),(R Z7138 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3437⟩,⟨⟨(R u15 Z762 15),Z5085,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,Z6134,Z1821,Z1821⟩,⟨Z2783,(R (R Z7269 u18 18) u82 82),Z2783,Z2783⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z948,(R (R Z5158 u38 38) u102 102),Z948,Z948⟩,⟨(R Z1920 u102 102),(R (R Z6192 u18 18) u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),Z7367,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4204,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5343 u38 38) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u108 Z2165 108),(R Z6632 u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u124 Z3108 124)⟩,⟨⟨(R u65 Z446 65),Z4672,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1363 u31 31),(R Z5611 u100 100),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2381,(R (R Z6905 u18 18) u82 82),Z2381,Z2381⟩,(R u127 Z3251 127)⟩,⟨⟨Z704,(R (R (R Z4928 u38 38) u76 76) u102 102),Z704,Z704⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5813 u38 38) u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2622 113),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z5200,Z980,Z980⟩,⟨Z2029,(R (R Z6218 u18 18) u82 82),Z2029,Z2029⟩,⟨(R Z2906 u104 104),Z7651,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z281,Z4266,Z281,Z281⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5381 u100 100),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2209,(R (R Z6731 u18 18) u82 82),Z2209,Z2209⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4774 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1399 32),(R Z5671 u100 100),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7038 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨Z723,(R (R Z4981 u76 76) u100 100),Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5991,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2678 124),(R (R Z7230 u18 18) u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3988,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1039,(R (R Z5249 u38 38) u102 102),Z1039,Z1039⟩,⟨Z2084,Z6328,Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R Z7715 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4334 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5402,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2300,(R (R Z6761 u18 18) u82 82),Z2300,Z2300⟩,Z3201⟩,⟨⟨(R Z562 u76 76),Z4801,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1481,(R Z5765 u100 100),Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R Z7111 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3326⟩,⟨⟨(R u79 Z749 79),(R Z5063 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1774,Z6079,Z1774,Z1774⟩,⟨(R u113 Z2738 113),(R (R Z7251 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3684⟩⟩,⟨⟨⟨Z173,(R Z4072 u76 76),Z173,Z173⟩,⟨Z1075,Z5289,Z1075,Z1075⟩,⟨Z2133,Z6571,Z2133,Z2133⟩,⟨(R u63 Z3037 63),(R Z7781 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z380,(R (R Z4593 u38 38) u102 102),Z380,Z380⟩,⟨(R u26 Z1289 26),(R (R Z5474 u38 38) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2352,Z6836,Z2352,Z2352⟩,Z3224⟩,⟨⟨(R u79 Z657 79),(R (R Z4869 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1506 26),(R (R Z5792 u38 38) u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2544 49),(R Z7157 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3454⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5095,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1828,Z6140,Z1828,Z1828⟩,⟨Z2794,(R (R (R Z7276 u18 18) u82 82) u104 104),Z2794,Z2794⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,(R (R Z5162 u38 38) u102 102),Z952,Z952⟩,⟨Z1978,(R (R Z6198 u18 18) u82 82),Z1978,Z1978⟩,⟨Z2855,Z7458,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4220 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,Z5348,Z1129,Z1129⟩,⟨Z2172,Z6659,Z2172,Z2172⟩,(R u124 Z3112 124)⟩,⟨⟨(R u65 Z452 65),Z4712,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z5618 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2390,(R (R Z6909 u18 18) u82 82),Z2390,Z2390⟩,(R u127 Z3255 127)⟩,⟨⟨Z709,(R Z4939 u76 76),Z709,Z709⟩,⟨(R (R Z1552 u90 90) u96 96),Z5870,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,Z5205,Z990,Z990⟩,⟨Z2038,(R (R Z6223 u18 18) u82 82),Z2038,Z2038⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7670 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z290,(R (R Z4280 u38 38) u102 102),Z290,Z290⟩,⟨(R u24 Z1188 24),(R (R Z5385 u38 38) u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2218 108),Z6739,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z510 u90 90),Z4784,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1408 26),(R (R Z5677 u38 38) u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7043 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1733 u38 38),Z6019,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2686,(R (R Z7237 u18 18) u82 82),Z2686,Z2686⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1051,(R Z5273 u100 100),Z1051,Z1051⟩,⟨Z2108,Z6460,Z2108,Z2108⟩,⟨Z2965,Z7731,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z4448,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1236 26),Z5414,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2329,Z6783,Z2329,Z2329⟩,Z3210⟩,⟨⟨(R Z589 u44 44),Z4807,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1493,(R Z5771 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z7118,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩,⟨⟨(R u79 Z753 79),Z5073,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1789,Z6095,Z1789,Z1789⟩,⟨(R u113 Z2745 113),(R (R Z7256 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3690⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4106 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1080 24),Z5314,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2141,Z6580,Z2141,Z2141⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7852,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4605 u38 38) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1295 26),(R (R Z5478 u38 38) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2360,Z6845,Z2360,Z2360⟩,Z3228⟩,⟨⟨Z669,(R (R Z4873 u38 38) u102 102),Z669,Z669⟩,⟨(R u32 (R u26 Z1512 26) 32),(R (R Z5797 u38 38) u102 102),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2568 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3463⟩,⟨⟨(R u79 Z788 79),Z5130,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1837,Z6155,Z1837,Z1837⟩,⟨(R Z2802 u102 102),(R (R Z7287 u18 18) u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z965,Z5175,Z965,Z965⟩,⟨Z2015,(R (R Z6203 u18 18) u82 82),Z2015,Z2015⟩,⟨Z2871,(R Z7598 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z261,Z4238,Z261,Z261⟩,⟨Z1168,Z5356,Z1168,Z1168⟩,⟨(R u108 Z2176 108),Z6668,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u124 (R u108 Z3116 108) 124)⟩,⟨⟨(R u26 Z471 26),(R Z4736 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1388,(R (R Z5622 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2397,(R (R Z6916 u18 18) u82 82),Z2397,Z2397⟩,(R u127 Z3259 127)⟩,⟨⟨Z715,(R Z4944 u76 76),Z715,Z715⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5943,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2645,(R (R (R Z7220 u18 18) u82 82) u104 104),Z2645,Z2645⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1016,Z5214,Z1016,Z1016⟩,⟨Z2048,(R (R Z6228 u18 18) u82 82),Z2048,Z2048⟩,⟨(R u49 Z2921 49),Z7688,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4288,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1192 24),Z5390,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2229,(R (R Z6751 u18 18) u82 82),Z2229,Z2229⟩,Z3175⟩,⟨⟨(R u15 Z519 15),(R (R Z4790 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1447,Z1447⟩,⟨(R Z2479 u44 44),(R (R Z7047 u18 18) u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R (R Z5021 u38 38) u76 76) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1758,(R (R Z6036 u18 18) u82 82),Z1758,Z1758⟩,⟨Z2700,(R (R (R Z7241 u18 18) u82 82) u104 104),Z2700,Z2700⟩,Z3645⟩⟩,⟨⟨⟨Z139,Z4038,Z139,Z139⟩,⟨Z1058,(R (R Z5278 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2116,(R Z6508 u104 104),Z2116,Z2116⟩,⟨(R u124 Z2994 124),(R Z7748 u104 104),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4553 u38 38) u100 100) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1274,Z5440,Z1274,Z1274⟩,⟨Z2342,Z6819,Z2342,Z2342⟩,Z3214⟩,⟨⟨(R u15 Z621 15),Z4835,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,(R Z5778 u100 100),Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z7131,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3420⟩,⟨⟨Z758,Z5080,Z758,Z758⟩,⟨(R Z1814 u100 100),(R (R Z6104 u18 18) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2775,(R (R Z7262 u18 18) u82 82),Z2775,Z2775⟩,Z3697⟩⟩,⟨⟨⟨Z194,Z4142,Z194,Z194⟩,⟨(R u24 Z1092 24),Z5319,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2145,Z6591,Z2145,Z2145⟩,(R u127 Z3062 127)⟩,⟨⟨Z406,(R (R Z4610 u38 38) u102 102),Z406,Z406⟩,⟨(R u26 Z1304 26),Z5490,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2369 u38 38),Z6860,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3235 63)⟩,⟨⟨Z690,Z4891,Z690,Z690⟩,⟨(R u32 Z1516 32),(R (R Z5802 u38 38) u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2573 113),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5137,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),(R (R Z6172 u18 18) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,(R (R Z7292 u18 18) u82 82),Z2806,Z2806⟩,Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29496 ok29496)
