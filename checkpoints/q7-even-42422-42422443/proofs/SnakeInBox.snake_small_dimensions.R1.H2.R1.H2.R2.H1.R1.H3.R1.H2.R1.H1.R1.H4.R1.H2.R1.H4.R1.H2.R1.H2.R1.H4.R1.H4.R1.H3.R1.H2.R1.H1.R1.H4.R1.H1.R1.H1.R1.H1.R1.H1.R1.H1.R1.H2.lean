import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600833256674315042832) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 837768491032854580) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756686) (lf 8559919828922833928200) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846315739) (lf 13153992772) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731907717) (lf 98961684070424) (lf 9731907717) (lf 9731907717)) (node (lf 63225610018867) (lf 113256140750912) (lf 63225610018867) (lf 63225610018867)) (node (lf 16913244378) (lf 9002956938666584981512) (lf 16913244378) (lf 16913244378)) (node (lf 3211529) (lf 108857020432444) (lf 3211529) (lf 3211529))) (node (node (lf 87970662154376) (lf 837755300651417628) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653868811560468630) (lf 666609717040283660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1908841) (lf 828743700665794580) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 51131384569869) (lf 1080956277062533160) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 14094426194) (lf 1564847) (lf 1564847)) (node (lf 1974385) (lf 1062957271447273508) (lf 1974385) (lf 1974385)) (lf 1597464))) (node (node (node (lf 1597587) (lf 79172890787856) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 12080382004) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158341) (lf 74770817515528) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067180253) (lf 14764703824) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1155085) (lf 13825064984) (lf 1155085) (lf 1155085)) (node (lf 1089973376620331187) (lf 138552290541646) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 942183) (lf 107761535320076) (lf 942183) (lf 942183)) (node (lf 3490067) (lf 990899676335702084) (lf 3490067) (lf 3490067))) (node (node (lf 1220629) (lf 1080949679992766492) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 1062926485121916940) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925227) (lf 1044916484390387732) (lf 1925227) (lf 1925227)) (lf 3490133)) (node (node (lf 990878240020267148) (lf 810742495222071340) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 1062954527366152242) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852679219) (lf 1044956066809085988) (lf 7852679219) (lf 7852679219)) (lf 1135014320964337722))) (node (node (node (lf 10000375941) (lf 85766202163224) (lf 10000375941) (lf 10000375941)) (node (lf 127555698237576) (lf 12214599734) (lf 127555698237576) (lf 127555698237576)) (node (lf 135254024700054) (lf 8707610875103090622472) (lf 135254024700054) (lf 135254024700054)) (node (lf 909407) (lf 9002839868166017318962) (lf 909407) (lf 909407))) (node (node (lf 702640716170477700) (lf 756690503600504860) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286613) (lf 1080977167783460942) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852597349) (lf 8707908114877520871436) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 8560280150977884684358) (lf 3162407) (lf 3162407))) (node (node (lf 810733704834072708) (lf 6715425583125804515368) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11585104751533025091610) (lf 1044916484390510612) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 110016824881924623630630956) (lf 11945787428) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539303)) (node (node (lf 1237135) (lf 8855274919476792344620) (lf 1237135) (lf 1237135)) (node (lf 1908935) (lf 990899676537126980) (lf 1908935) (lf 1908935)) (node (lf 66528305913909) (lf 1044926379994873894) (lf 66528305913909) (lf 66528305913909)) (lf 119859854442586))) (node (node (node (lf 13355901063) (lf 1134999473395925016) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 12483035194) (lf 59927477723173) (lf 59927477723173)) (node (lf 1810525) (lf 828737103596027912) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 882806687403638840) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745222791) (lf 6862999529118679597084) (lf 11745222791) (lf 11745222791)) (node (lf 134152566751380) (lf 666607518017028104) (lf 134152566751380) (lf 134152566751380)) (node (lf 1892455) (lf 9932603412) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 3959660571) (lf 92364614402088) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311925) (lf 127550328922148) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135037413930598572) (lf 97861903990820) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3252619)) (node (node (lf 319523) (lf 9298086849239174463532) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 1044950569250971730) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880247) (lf 115461069619256) (lf 16577880247) (lf 16577880247)) (lf 702640711002193936)))) (node (node (node (node (lf 90119) (lf 98965710602256) (lf 90119) (lf 90119)) (node (lf 127005875298439) (lf 8855274923874838855732) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728595) (lf 6567707497755597504520) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 129755526299716) (lf 16846119099) (lf 16846119099))) (node (node (lf 1138699) (lf 12214255640) (lf 1138699) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 119853210615872) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138553297944732) (lf 666609713080860684) (lf 138553297944732) (lf 138553297944732)) (node (lf 3440907) (lf 115454224498748) (lf 3440907) (lf 3440907))) (node (node (lf 5570453523) (lf 85768349941788) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 860285394758287372) (lf 31339772813337) (lf 31339772813337)) (node (lf 13282160193960349040680) (lf 9002839851673342902292) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195211)) (node (node (lf 85837127663781805736280076) (lf 1080956277062631464) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 15570821224) (lf 565315) (lf 565315)) (node (lf 13577380161132323242064) (lf 1062958370958917668) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 13087506460))) (node (node (node (lf 1409359877) (lf 9664462864) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 927840484922605620) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132995510293) (lf 1044909887320260616) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664527069) (lf 120960372670546) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9887652990688889487364) (lf 16107044888) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 983124) (lf 1482805) (lf 1482805)) (node (lf 1925349) (lf 120955675049996) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 9002956971651933814852) (lf 3375385) (lf 3375385))) (node (node (lf 46732801187861) (lf 1134992876326813724) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023577) (lf 12819005460) (lf 66524816023577) (lf 66524816023577)) (node (lf 16846266603) (lf 8560280123490093989908) (lf 16846266603) (lf 16846266603)) (lf 3375457)) (node (node (lf 221207) (lf 8855247897879028072492) (lf 221207) (lf 221207)) (node (lf 1468216364241534982) (lf 1044940129259290680) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 16443662547) (lf 1099008059235991588) (lf 16443662547) (lf 16443662547)) (lf 131954482479168))) (node (node (node (lf 1105927) (lf 85769960259608) (lf 1105927) (lf 1105927)) (node (lf 12550774923) (lf 981884780768084022) (lf 12550774923) (lf 12550774923)) (node (lf 138003542139091) (lf 107761266884616) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105583) (lf 891810588123512882) (lf 2105583) (lf 2105583))) (node (node (lf 774704907479523460) (lf 9297915703657241051164) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 64325255864341) (lf 119853210615892) (lf 64325255864341) (lf 64325255864341)) (node (lf 7315693637) (lf 882786895388770324) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 9003002010946742485066) (lf 3162419) (lf 3162419))) (node (node (lf 12282159251) (lf 810740297540993064) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 516132) (lf 35738222026805) (lf 35738222026805)) (node (lf 13429788193594314358828) (lf 13288128548) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342697)) (node (node (lf 2214830097) (lf 94564442964012) (lf 2214830097) (lf 2214830097)) (node (lf 1613961) (lf 1098986074036666436) (lf 1613961) (lf 1613961)) (node (lf 112434676557187076642734132) (lf 8707908129171172032550) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 131954482544752))) (node (node (node (lf 13745036271623) (lf 11543085080) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906218125) (lf 1135009369000935482) (lf 15906218125) (lf 15906218125)) (node (lf 68725718605909) (lf 1044909887320457224) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 9002893914660080746552) (lf 8658034753) (lf 8658034753))) (node (node (lf 1187857) (lf 810733701276532764) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 9127583752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047274535) (lf 9932767252) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 12550643867) (lf 1134999473396121640) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 12819251250) (lf 33538661785629) (lf 33538661785629)) (node (lf 7584210991) (lf 882806686598234148) (lf 7584210991) (lf 7584210991)) (lf 3449251)) (node (node (lf 88255274414894044227608610) (lf 1080958476085887020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535523139655) (lf 1062970465587028060) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528306077753) (lf 134152767569976) (lf 66528306077753) (lf 66528306077753)) (lf 6346436645261274316816)))) (node (node (node (node (lf 1138821) (lf 819734302656217104) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 98961684168756) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16309248211) (lf 8117233999950018412552) (lf 16309248211) (lf 16309248211)) (node (lf 68727329366077) (lf 127556637229126) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10403029131) (lf 1135007169977434136) (lf 10403029131) (lf 10403029131)) (node (lf 102816485367955) (lf 131949449314368) (lf 102816485367955) (lf 102816485367955)) (node (lf 778319) (lf 8707529812508821061644) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 990907372917112892) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 113260167282716) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 882782499154460684) (lf 66524816023607) (lf 66524816023607)) (node (lf 16175145191) (lf 1098959680723976212) (lf 16175145191) (lf 16175145191)) (lf 3244369)) (node (node (lf 121506572230797) (lf 1134999473396580392) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 16376127604) (lf 1614019) (lf 1614019)) (node (lf 1153054011731837160) (lf 1098989367538040868) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 107213658980392))) (node (node (node (lf 2483134469) (lf 927820693713305616) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160359) (lf 1080962874132398132) (lf 128105521160359) (lf 128105521160359)) (node (lf 12544308438262509764628) (lf 6789149491433807593480) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153060609606910172) (lf 127558113624156) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86321394720907) (lf 6443139096) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864371) (lf 16107044960) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990887) (lf 76971183144972) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 9003056050843736145988) (lf 3440925) (lf 3440925))) (node (node (lf 83418980840616371454885892) (lf 774711499179786280) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717040857256) (lf 828743701672427540) (lf 101717040857256) (lf 101717040857256)) (node (lf 1958123) (lf 9003056024455457079316) (lf 1958123) (lf 1958123)) (lf 3490145)) (node (node (lf 778255) (lf 819749695819005996) (lf 778255) (lf 778255)) (node (lf 15503843527) (lf 111057050353724) (lf 15503843527) (lf 15503843527)) (node (lf 16846315731) (lf 108862791794726) (lf 16846315731) (lf 16846315731)) (lf 14631329882))) (node (node (node (lf 4765048839) (lf 819747494782369816) (lf 4765048839) (lf 4765048839)) (node (lf 15772115083) (lf 12482773050) (lf 15772115083) (lf 15772115083)) (node (lf 138003407855819) (lf 115457848393736) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 8560280139982768406578) (lf 2056383) (lf 2056383))) (node (node (lf 3154239495) (lf 774704902110019612) (lf 3154239495) (lf 3154239495)) (node (lf 64324987297813) (lf 131949449314388) (lf 64324987297813) (lf 64324987297813)) (node (lf 6778560549) (lf 945837291111481364) (lf 6778560549) (lf 6778560549)) (node (lf 3506487) (lf 1098999263142838352) (lf 3506487) (lf 3506487))) (node (node (lf 1499287) (lf 819747495453573160) (lf 1499287) (lf 1499287)) (node (lf 33539064504365) (lf 105015708942372) (lf 33539064504365) (lf 33539064504365)) (node (lf 139104396091621) (lf 14764703780) (lf 139104396091621) (lf 139104396091621)) (lf 3342701)) (node (node (lf 4362346521) (lf 11543412780) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 1044943972181205062) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135041812513980596) (lf 11946033202) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 79169132363792))) (node (node (node (lf 9740061023700435124228) (lf 1135001672419213336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 1135009369001230394) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555767837) (lf 9002893888271801679880) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050865) (lf 8560235107285029503032) (lf 17249050865) (lf 17249050865))) (node (node (lf 10035389081661512728584) (lf 100066027552796) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135802102669491) (lf 891817738707189768) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577798375) (lf 129752305074196) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 12550627467) (lf 11275075624) (lf 12550627467) (lf 12550627467)) (node (lf 95509714816837451367415836) (lf 13154902084) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16175194319) (lf 1098979471933243428) (lf 16175194319) (lf 16175194319)) (lf 3219847)) (node (node (lf 1368103) (lf 810743594733699118) (lf 1368103) (lf 1368103)) (node (lf 113813011087502) (lf 1099008064269221996) (lf 113813011087502) (lf 113813011087502)) (node (lf 13872528070710125199416) (lf 655420) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 7600815242275805528080)))) (node (node (node (node (lf 1204359) (lf 9297996761853464100880) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1135006070465888308) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970752647314) (lf 747672307484622856) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672658288700) (lf 120959835799626) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13624270987) (lf 6442975256) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 119860592590926) (lf 133603213631667) (lf 133603213631667)) (node (lf 12987084341976450596896) (lf 1062926485121433612) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3457297) (lf 1098999263142838332) (lf 3457297) (lf 3457297))) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 945832893937762316) (lf 35737953542185) (lf 35737953542185)) (node (lf 132506789388457) (lf 891794095449096212) (lf 132506789388457) (lf 132506789388457)) (lf 3162451)) (node (node (lf 121506572181645) (lf 783720901215895596) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 882810542271004722) (lf 1613893) (lf 1613893)) (node (lf 140753663541480) (lf 129749620490276) (lf 140753663541480) (lf 140753663541480)) (lf 927848737836482614))) (node (node (node (lf 4630814725) (lf 1134986279256752144) (lf 4630814725) (lf 4630814725)) (node (lf 127555698237606) (lf 1080963973643763766) (lf 127555698237606) (lf 127555698237606)) (node (lf 2023623) (lf 7453232278088559411208) (lf 2023623) (lf 2023623)) (node (lf 1056863) (lf 134155988795496) (lf 1056863) (lf 1056863))) (node (node (lf 95117487743109) (lf 8053850136) (lf 95117487743109) (lf 95117487743109)) (node (lf 29140480991253) (lf 138554572243056) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990851) (lf 8560172032700990390284) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 990900775847329862) (lf 3227941) (lf 3227941))) (node (node (lf 810733704834072708) (lf 774711502937882664) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416614568) (lf 909808494965243924) (lf 12416614568) (lf 12416614568)) (node (lf 1941613) (lf 91264834125860) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 1564833) (lf 837764092986343468) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 129749620613180) (lf 15503843527) (lf 15503843527)) (node (lf 2007157) (lf 129753513033766) (lf 2007157) (lf 2007157)) (lf 16913031292))) (node (node (node (lf 13355786375) (lf 92364614205464) (lf 13355786375) (lf 13355786375)) (node (lf 128655344107658) (lf 102262634971194) (lf 128655344107658) (lf 128655344107658)) (node (lf 990912328639266970) (lf 134149546344456) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1153058960071049406) (lf 101160438956088) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 11745239183) (lf 8855211860285916020764) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573461) (lf 131949449314400) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443613413) (lf 1098959680723779604) (lf 16443613413) (lf 16443613413)) (node (lf 3440955) (lf 9003056058540317540434) (lf 3440955) (lf 3440955))) (node (node (lf 10330428896601853558792) (lf 9297978760649094119464) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860077) (lf 111057050353700) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135039063399416036) (lf 828760191729549348) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506545)) (node (node (lf 6510092321) (lf 138550008840236) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 1044946171204460618) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554908639412) (lf 107764488110136) (lf 138554908639412) (lf 138554908639412)) (lf 6198808649475800924176))) (node (node (node (lf 92918464454791) (lf 819754091852234776) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384938639) (lf 786496) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839366271999406669852) (lf 1044909887320621064) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3219847) (lf 107757508788284) (lf 3219847) (lf 3219847))) (node (node (lf 720655664502898824) (lf 102265050841116) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 990866691188293640) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040911015) (lf 8560090972305744085012) (lf 16040911015) (lf 16040911015)) (lf 3342661)) (node (node (lf 1286173) (lf 927833887852838952) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 13557555274) (lf 516151) (lf 516151)) (node (lf 16040911055) (lf 134148203708452) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 11677728814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192783) (lf 630578718649188360) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980599027) (lf 15838576700) (lf 16980599027) (lf 16980599027)) (lf 9297915697060171284496))))) (node (node (node (node (node (lf 90117) (lf 774698307187736592) (lf 90117) (lf 90117)) (node (lf 127005875314855) (lf 102266661453876) (lf 127005875314855) (lf 127005875314855)) (node (lf 1513262256791076880) (lf 8707493781512778776584) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846315707) (lf 115461874925636) (lf 16846315707) (lf 16846315707))) (node (node (lf 11342520453) (lf 98962489376792) (lf 11342520453) (lf 11342520453)) (node (lf 63225878454323) (lf 119852807913536) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832844956) (lf 8560280116893024223240) (lf 14832844956) (lf 14832844956)) (node (lf 3227913) (lf 990900775847247932) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 9297996768450533867548) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 76972189581324) (lf 1515577) (lf 1515577)) (node (lf 66528037642343) (lf 7748461254658811691028) (lf 66528037642343) (lf 66528037642343)) (lf 3293511)) (node (node (lf 85835946946058649289785356) (lf 92367030485032) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 14093639762) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722695761) (lf 1098986069003108388) (lf 62129722695761) (lf 62129722695761)) (lf 113262784528408))) (node (node (node (lf 873778601320824964) (lf 1134986279256588304) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31338833158153) (lf 131953475846196) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734814781461) (lf 882780298319003656) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224719085) (lf 15570108496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 24740957921293) (lf 688152) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089971177462849682) (lf 14630469716) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 942187) (lf 108861046964236) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 1098986069003206724) (lf 3277077) (lf 3277077))) (node (node (lf 29139004497941) (lf 85769960718364) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 1098983321835044876) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449976939) (lf 1098959680724140052) (lf 7449976939) (lf 7449976939)) (lf 3244381)) (node (node (lf 990879889489035404) (lf 98967589650476) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940565910645915652) (lf 1098983324385181746) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7718199347) (lf 1098999263142838308) (lf 7718199347) (lf 7718199347)) (lf 1597504))) (node (node (node (lf 13221601413) (lf 10469212184) (lf 13221601413) (lf 13221601413)) (node (lf 12550791341) (lf 12214796342) (lf 12550791341) (lf 12550791341)) (node (lf 1794139) (lf 97865662087176) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 97861904072754) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 774698310208405636) (lf 92369446043676) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325524332597) (lf 981897974907617358) (lf 64325524332597) (lf 64325524332597)) (node (lf 7047258181) (lf 9932406804) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 9003002008747719229510) (lf 3424553) (lf 3424553))) (node (node (lf 98966516703364) (lf 6862999535715749363752) (lf 98966516703364) (lf 98966516703364)) (node (lf 12550824091) (lf 1062954525352886292) (lf 12550824091) (lf 12550824091)) (node (lf 13429734148749317144620) (lf 12348489764) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178857)) (node (node (lf 1564815) (lf 9297996777246626889772) (lf 1564815) (lf 1564815)) (node (lf 1630345) (lf 1044942878508122180) (lf 1630345) (lf 1630345)) (node (lf 68727329169461) (lf 891803991053746214) (lf 68727329169461) (lf 68727329169461)) (lf 1135026965952036954))) (node (node (node (lf 13356032135) (lf 810742494416699416) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 131953878499386) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332555817045) (lf 8560117987306438590472) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067521) (lf 7748515317645549535288) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892706439) (lf 810733699129049116) (lf 13892706439) (lf 13892706439)) (node (lf 134152768102548) (lf 105012487553032) (lf 134152768102548) (lf 134152768102548)) (node (lf 7449944167) (lf 107762072190996) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 6107389979) (lf 92365419708456) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 129749620613156) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135039063399366828) (lf 1044932977064558628) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3375481)) (node (node (lf 417827) (lf 94564443127852) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 1062964973599031378) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023655) (lf 120958627840056) (lf 2023655) (lf 2023655)) (lf 85771570872336)))) (node (node (node (node (lf 155655) (lf 810727103401459728) (lf 155655) (lf 155655)) (node (lf 819750800968704134) (lf 9297996781644673400884) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12470512453668838203458) (lf 666607515668217864) (lf 12470512453668838203458) (lf 12470512453668838203458)) (node (lf 2072701) (lf 134153572876356) (lf 2072701) (lf 2072701))) (node (node (lf 5033271307) (lf 100062001020952) (lf 5033271307) (lf 5033271307)) (node (lf 102816619602099) (lf 131948912312384) (lf 102816619602099) (lf 102816619602099)) (node (lf 16913244316) (lf 81373255860236) (lf 16913244316) (lf 16913244316)) (node (lf 3178765) (lf 120952453726268) (lf 3178765) (lf 3178765))) (node (node (lf 82814444134824463330082835) (lf 1080949679992602652) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279136309) (lf 860288693293219852) (lf 66524279136309) (lf 66524279136309)) (node (lf 13282196222757368004648) (lf 81369229656084) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244363)) (node (node (lf 85837127663781805736230924) (lf 92367030583336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 15570108511) (lf 581699) (lf 581699)) (node (lf 13577380161132323209296) (lf 1098987168514752548) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 878304193193394216))) (node (node (node (lf 2483101701) (lf 131951059927056) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378440740) (lf 98962489638964) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 64327672045589) (lf 1062924286098178056) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445872513900345131228) (lf 127557442535506) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9887652997286160605194) (lf 983064) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 33538930286643) (lf 16912449620) (lf 33538930286643) (lf 33538930286643)) (node (lf 1990885) (lf 127552744914956) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 8560280149878373056580) (lf 3424537) (lf 3424537))) (node (node (lf 83417800140907063963435012) (lf 6641602578033813061672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279021593) (lf 9932890132) (lf 66524279021593) (lf 66524279021593)) (node (lf 15906726091) (lf 8707854076080038838292) (lf 15906726091) (lf 15906726091)) (lf 3408225)) (node (node (lf 778267) (lf 9297969755648862617644) (lf 778267) (lf 778267)) (node (lf 12027736546106338197510) (lf 1098983324787834936) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443662515) (lf 101166210285606) (lf 16443662515) (lf 16443662515)) (lf 13087211584))) (node (node (node (lf 1006706695) (lf 1134992876326060056) (lf 1006706695) (lf 1006706695)) (node (lf 15772115117) (lf 1080963973644025910) (lf 15772115117) (lf 15772115117)) (node (lf 121510733439131) (lf 108860778528776) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 9002902918560800620594) (lf 2105535) (lf 2105535))) (node (node (lf 1171471) (lf 6641602571436743295004) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 1080983764853276756) (lf 33538661720085) (lf 33538661720085)) (node (lf 7315693605) (lf 891794094777729044) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 990907372917112912) (lf 3424565) (lf 3424565))) (node (node (lf 1237139) (lf 810740298346299432) (lf 1237139) (lf 1237139)) (node (lf 35738222026797) (lf 1564708) (lf 35738222026797) (lf 35738222026797)) (node (lf 139104396091627) (lf 13556596772) (lf 139104396091627) (lf 139104396091627)) (lf 3178861)) (node (node (lf 4362346525) (lf 94566053576748) (lf 4362346525) (lf 4362346525)) (node (lf 15637979273) (lf 909835982755938374) (lf 15637979273) (lf 15637979273)) (node (lf 139104664576181) (lf 101167015591986) (lf 139104664576181) (lf 139104664576181)) (lf 756683904919994384))) (node (node (node (lf 22541129293831) (lf 94563637493784) (lf 22541129293831) (lf 22541129293831)) (node (lf 15839109260) (lf 1080966172667281466) (lf 15839109260) (lf 15839109260)) (node (lf 51133398294557) (lf 1062924286098374664) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969249) (lf 945857082321141816) (lf 8657969249) (lf 8657969249))) (node (node (lf 44531361882121) (lf 8855247889082935050268) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 860285394489851912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6912794663) (lf 115458653700116) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 14698127515) (lf 113260972589096) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 12819300408) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449731119) (lf 101160438923300) (lf 7449731119) (lf 7449731119)) (lf 3506553)) (node (node (lf 88255274378863047984037892) (lf 94566053838892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813078204559) (lf 1062977068226936936) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710259515448) (lf 13153894460) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 6641584550441164013584)))) (node (node (node (node (lf 1204357) (lf 819734305072136208) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 98962489475124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698569875) (lf 8559955857719852957704) (lf 14698569875) (lf 14698569875)) (node (lf 68727329235005) (lf 129755660517446) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1155211) (lf 12482723864) (lf 1155211) (lf 1155211)) (node (lf 133603213615283) (lf 1135039055815114816) (lf 133603213615283) (lf 133603213615283)) (node (lf 12987084341976450695248) (lf 9395535884) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3375377) (lf 1098993765584617532) (lf 3375377) (lf 3375377))) (node (node (lf 14161191059) (lf 10469670940) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 891789698409218060) (lf 31339772715033) (lf 31339772715033)) (node (lf 132506789404841) (lf 7748515297854340235284) (lf 132506789404841) (lf 132506789404841)) (lf 3260753)) (node (node (lf 88521223348365) (lf 6641611587432091074604) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 16375513183) (lf 1630403) (lf 1630403)) (node (lf 1153054011731837160) (lf 115454224498724) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 13087637548))) (node (node (node (lf 4630618117) (lf 981863889644453904) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 102266795671606) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728711) (lf 747672308961034248) (lf 1728711) (lf 1728711)) (node (lf 1139548161054703836) (lf 129757136912476) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 95117487743115) (lf 131948912214040) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538661834789) (lf 983136) (lf 33538661834789) (lf 33538661834789)) (node (lf 1892547) (lf 1062926485121630220) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 9003074065242245660740) (lf 3490077) (lf 3490077))) (node (node (lf 83418980840616371656237060) (lf 94569274638376) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416630964) (lf 81370236289044) (lf 12416630964) (lf 12416630964)) (node (lf 16846250187) (lf 11140382756) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 1319067) (lf 819749696624312364) (lf 1319067) (lf 1319067)) (node (lf 13893165191) (lf 115455096930364) (lf 13893165191) (lf 13893165191)) (node (lf 16846315699) (lf 111061815083046) (lf 16846315699) (lf 16846315699)) (lf 1597536))) (node (node (node (lf 9597689991) (lf 837761893560287256) (lf 9597689991) (lf 9597689991)) (node (lf 102266259734666) (lf 102260219052090) (lf 102266259734666) (lf 102266259734666)) (node (lf 120410684874907) (lf 120955406614536) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 8707854092572713254962) (lf 2023663) (lf 2023663))) (node (node (lf 5301985295) (lf 94568469331996) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593222676) (lf 1080983764853325914) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15906709733) (lf 990873288056274964) (lf 15906709733) (lf 15906709733)) (node (lf 3522871) (lf 1099005860212703312) (lf 3522871) (lf 3522871))) (node (node (lf 18143619751945) (lf 100066832859176) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504349) (lf 12818284580) (lf 33539064504349) (lf 33539064504349)) (node (lf 132507057823917) (lf 15570108452) (lf 132507057823917) (lf 132507057823917)) (lf 3285391)) (node (node (lf 6509830169) (lf 11543511084) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 1062958370959122502) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 138554908754100) (lf 127555295051826) (lf 138554908754100) (lf 138554908754100)) (lf 9663873040))) (node (node (node (lf 9740061028098481635332) (lf 810743593928343576) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745419407) (lf 13825065024) (lf 11745419407) (lf 11745419407)) (node (lf 68725987057693) (lf 909801896888844296) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249042672) (lf 8707809059874974351416) (lf 17249042672) (lf 17249042672))) (node (node (lf 79724190736521) (lf 819740899725983772) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 891787499385962504) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638257863) (lf 134150351650836) (lf 15638257863) (lf 15638257863)) (lf 3227973)) (node (node (lf 14698111115) (lf 131952670539816) (lf 14698111115) (lf 14698111115)) (node (lf 95509714830349899516968988) (lf 13154115652) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16175194287) (lf 5369200676) (lf 16175194287) (lf 16175194287)) (lf 3391869)) (node (node (lf 30239724216359) (lf 98967723868206) (lf 30239724216359) (lf 30239724216359)) (node (lf 130855776895118) (lf 5460866824533992112136) (lf 130855776895118) (lf 130855776895118)) (node (lf 8389615707) (lf 14093533244) (lf 8389615707) (lf 8389615707)) (lf 756683908678221840)))) (node (node (node (node (lf 1597575) (lf 9664200720) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 113261777895476) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995625029) (lf 9127100424) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672121417788) (lf 127556905664586) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269899) (lf 131948912050200) (lf 1269899) (lf 1269899)) (node (lf 133602945163411) (lf 13825212494) (lf 133602945163411) (lf 133602945163411)) (node (lf 843877) (lf 91268860657676) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 8117477227315245695044) (lf 3490065) (lf 3490065))) (node (node (lf 14161240211) (lf 10469965852) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 990868890211549196) (lf 35737953542169) (lf 35737953542169)) (node (lf 15638241449) (lf 8707754996888236507156) (lf 15638241449) (lf 15638241449)) (lf 3195219)) (node (node (lf 720662262378037388) (lf 9297942734051098345516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1459221260487139394) (lf 945860937054306354) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 140753663525096) (lf 134148203872292) (lf 140753663525096) (lf 140753663525096)) (lf 1135014320695902262))) (node (node (node (lf 9463472261) (lf 981863890047156240) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580040) (lf 100063611715638) (lf 127554691580040) (lf 127554691580040)) (node (lf 1630359) (lf 747672310303211528) (lf 1630359) (lf 1630359)) (node (lf 1007711) (lf 134156257230956) (lf 1007711) (lf 1007711))) (node (node (lf 95118293082253) (lf 131949449314328) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412517) (lf 16912449656) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089999768121016514) (lf 8707754992490189996044) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3260709) (lf 1044943972181082182) (lf 3260709) (lf 3260709))) (node (node (lf 85771907383428) (lf 9297933724652820332584) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 945837291984273428) (lf 1531963) (lf 1531963)) (node (lf 62129722712109) (lf 990883183660941348) (lf 62129722712109) (lf 62129722712109)) (lf 3342691)) (node (node (lf 1269911) (lf 102266124582956) (lf 1269911) (lf 1269911)) (node (lf 1630405) (lf 891820484734795844) (lf 1630405) (lf 1630405)) (node (lf 68727597867109) (lf 134151559610406) (lf 68727597867109) (lf 68727597867109)) (lf 113262784675918))) (node (node (node (lf 11208351879) (lf 92365419511832) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124042) (lf 1135009369000771642) (lf 128655344124042) (lf 128655344124042)) (node (lf 1126020867820241050) (lf 801715505831755784) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105473) (lf 1044936275599523896) (lf 2105473) (lf 2105473))) (node (node (lf 13892722831) (lf 9297933718055750565916) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025301) (lf 138546787582048) (lf 134702591025301) (lf 134702591025301)) (node (lf 15906676933) (lf 91269397528596) (lf 15906676933) (lf 15906676933)) (node (lf 3178813) (lf 9003056064037875679324) (lf 3178813) (lf 3178813))) (node (node (lf 10330428900450345598984) (lf 102265856147496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 115455096930340) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298240007368016167084) (lf 97860561813540) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539313)) (node (node (lf 10805813393) (lf 927836087681400876) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 1062960569982378058) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023543) (lf 108863999754296) (lf 2023543) (lf 2023543)) (lf 6346382602065745772560))) (node (node (node (lf 9731907719) (lf 98960341893144) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664227982) (lf 16107044928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441861148) (lf 1062924286098538504) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3285391) (lf 945863679390810172) (lf 3285391) (lf 3285391))) (node (node (lf 79724123619464) (lf 837755298235498524) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 1044909887320743944) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577781927) (lf 9002812830075578630164) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 33537050976269) (lf 927833888658145320) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 13556768842) (lf 516143) (lf 516143)) (node (lf 16040911023) (lf 945863679390810148) (lf 16040911023) (lf 16040911023)) (lf 13087408144)) (node (node (lf 100617059377319) (lf 95663954755630) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 7231754255613330292744) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599019) (lf 16375513148) (lf 16980599019) (lf 16980599019)) (lf 6641602564839673528336))))) (node (node (node (node (node (lf 155653) (lf 8855211853688846254096) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 837768492375031860) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271052884099088) (lf 666607514057605128) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846250203) (lf 120959433146436) (lf 16846250203) (lf 16846250203))) (node (node (lf 11342585993) (lf 98964099989528) (lf 11342585993) (lf 11342585993)) (node (lf 92487031319406406334308386) (lf 8053751872) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138553297944732) (lf 9003001974662858768392) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293449) (lf 1062958370958917692) (lf 3293449) (lf 3293449))) (node (node (lf 3422724115) (lf 10469507100) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 12818939916) (lf 35737953558581) (lf 35737953558581)) (node (lf 66528037642281) (lf 8560117993903508357140) (lf 66528037642281) (lf 66528037642281)) (lf 3342663)) (node (node (lf 85837127537679366701088780) (lf 1134999473396285480) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 14765514844) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 111225898279995991999184976) (lf 108857020432420) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 13087211544))) (node (node (node (lf 1089541) (lf 113259361976336) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 12080578612) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327135158293) (lf 74772159692808) (lf 64327135158293) (lf 64327135158293)) (node (lf 141304224719069) (lf 15838576720) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 80999653353768227677749252) (lf 14630469656) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1089973376486105234) (lf 786516) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 106994141370981130044981282) (lf 111060070252556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 8117513256112264724548) (lf 3293461) (lf 3293461))) (node (node (lf 46731190542357) (lf 1134992876326518812) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 81370236092436) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315742795) (lf 8117513229723985657876) (lf 7315742795) (lf 7315742795)) (lf 3277149)) (node (node (lf 270359) (lf 810742496564248620) (lf 270359) (lf 270359)) (node (lf 125357547602052) (lf 105015708975160) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577896691) (lf 1062977062656868388) (lf 16577896691) (lf 16577896691)) (lf 113262784528448))) (node (node (node (lf 13221666949) (lf 85767544340504) (lf 13221666949) (lf 13221666949)) (node (lf 11745468555) (lf 100062001266742) (lf 11745468555) (lf 11745468555)) (node (lf 51133398278219) (lf 101164197019656) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 1098976173398392882) (lf 2105595) (lf 2105595))) (node (node (lf 774704907479523466) (lf 756690504942682140) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339638464533) (lf 113257751511118) (lf 31339638464533) (lf 31339638464533)) (node (lf 7047258149) (lf 801722100888141844) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 8117513259410799607882) (lf 3391789) (lf 3391789))) (node (node (lf 1237015) (lf 810740296198815784) (lf 1237015) (lf 1237015)) (node (lf 16845856947) (lf 1062930883168428052) (lf 16845856947) (lf 16845856947)) (node (lf 13429788193594314407980) (lf 491556) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3211625)) (node (node (lf 855771900466610318) (lf 11543248940) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15637995657) (lf 1044942872669577284) (lf 15637995657) (lf 15637995657)) (node (lf 112434528969722038816768052) (lf 1098969576328790054) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 131954482479200))) (node (node (node (lf 7305658333200028598407) (lf 819749693805658136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 12483231802) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725987057755) (lf 74772159889416) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 8560172056890246201400) (lf 8658034801) (lf 8658034801))) (node (node (lf 13892968591) (lf 98966515908636) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 74773166325768) (lf 1499191) (lf 1499191)) (node (lf 7986815079) (lf 108861583835156) (lf 7986815079) (lf 7986815079)) (lf 3440961)) (node (node (lf 10537361555) (lf 1080956277062369320) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 134153237332004) (lf 68723839311917) (lf 68723839311917)) (node (lf 1957999) (lf 1098976173398310948) (lf 1957999) (lf 1957999)) (lf 3408249)) (node (node (lf 29140078370853) (lf 1080958476085788716) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 1062964968028889170) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781943) (lf 127555697705016) (lf 16577781943) (lf 16577781943)) (lf 702640712344371216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810727104206766096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531660455) (lf 12080119860) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12470512450370236071954) (lf 7231790284410349322248) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 68727732019261) (lf 13288210502) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9814001127880497659915) (lf 1080963973643681816) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 100617462112403) (lf 8053850176) (lf 100617462112403) (lf 100617462112403)) (node (lf 794719) (lf 666609716033650700) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 127550328799292) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 85769960554524) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 76972189777932) (lf 35737953558569) (lf 35737953558569)) (node (lf 13282196226605860044840) (lf 990873288056471572) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3178833)) (node (node (lf 86322065875085) (lf 1080956277599633448) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 15839256684) (lf 614467) (lf 614467)) (node (lf 132507192107241) (lf 111056043720740) (lf 132507192107241) (lf 132507192107241)) (lf 107213658521640))) (node (node (node (lf 4630585349) (lf 9664659472) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 1135006070466052148) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327135043605) (lf 1098953083654012936) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609606975724) (lf 129756465823826) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9887652997285959254020) (lf 16912449560) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579237) (lf 14630518874) (lf 31339638579237) (lf 31339638579237)) (node (lf 1876163) (lf 129751768203276) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 9003002007648207601732) (lf 3490073) (lf 3490073))) (node (node (lf 83418980840616371656237074) (lf 6715389554328785485864) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101717107974313) (lf 860285395295158292) (lf 101717107974313) (lf 101717107974313)) (node (lf 1941739) (lf 9003001981259928535060) (lf 1941739) (lf 1941739)) (lf 3440993)) (node (node (lf 188431) (lf 819749694476828716) (lf 188431) (lf 188431)) (node (lf 1468229558381068294) (lf 107764957872188) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16577880275) (lf 11140562982) (lf 16577880275) (lf 16577880275)) (lf 13826023502))) (node (node (node (lf 2617319431) (lf 774711497837576216) (lf 2617319431) (lf 2617319431)) (node (lf 12550791307) (lf 100063611977782) (lf 12550791307) (lf 12550791307)) (node (lf 121510733373595) (lf 111059801817096) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056439) (lf 1044932977064804402) (lf 2056439) (lf 2056439))) (node (node (lf 3154255887) (lf 6715389547731715719196) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299813) (lf 131948912312404) (lf 64325524299813) (lf 64325524299813)) (node (lf 7852564549) (lf 909808493555646484) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 1044950569250865232) (lf 3359031) (lf 3359031))) (node (node (lf 12282159239) (lf 8855247895680004816936) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 778276) (lf 35738222026781) (lf 35738222026781)) (node (lf 132507057873069) (lf 655396) (lf 132507057873069) (lf 132507057873069)) (lf 3195245)) (node (node (lf 6509830173) (lf 1135001672419377196) (lf 6509830173) (lf 6509830173)) (node (lf 1908873) (lf 945864779774967878) (lf 1908873) (lf 1908873)) (node (lf 139104664461493) (lf 11945869362) (lf 139104664461493) (lf 139104664461493)) (lf 810727101253746704))) (node (node (node (lf 22541666230281) (lf 94564442800152) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 102262635233338) (lf 1433647) (lf 1433647)) (node (lf 68725718605853) (lf 7748515291257270468616) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 990893079265935416) (lf 8657969217) (lf 8657969217))) (node (node (lf 10035172900632860393480) (lf 9297969746852769595420) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 860288693024784392) (lf 101717107957927) (lf 101717107957927)) (node (lf 108203214782563847118569510) (lf 120956211920916) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3547567)) (node (node (lf 12550627475) (lf 11274977320) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1564732) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175194347) (lf 945857082320945188) (lf 16175194347) (lf 16175194347)) (lf 3539321)) (node (node (lf 88255274414891845003001860) (lf 1135001672419639340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131405532684431) (lf 1062977062656868447) (lf 131405532684431) (lf 131405532684431)) (node (lf 13872496543863466164280) (lf 13288128572) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 756683906530738192)))) (node (node (node (node (lf 1597573) (lf 837748699823554576) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1080962874132135988) (lf 1384489) (lf 1384489)) (node (lf 16309182611) (lf 8707529810309797806088) (lf 16309182611) (lf 16309182611)) (node (lf 68726792364093) (lf 134153707094086) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13624254603) (lf 524312) (lf 13624254603) (lf 13624254603)) (node (lf 133602810945683) (lf 138546787582016) (lf 133602810945683) (lf 133602810945683)) (node (lf 12987084341976450695200) (lf 76971182948364) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408145) (lf 1044956066809086012) (lf 3408145) (lf 3408145))) (node (node (lf 12013723795) (lf 119857237147676) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 909804096918732812) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638257833) (lf 8117450179329202356244) (lf 15638257833) (lf 15638257833)) (lf 3293521)) (node (node (lf 121506840682645) (lf 95669054717996) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 860288695843356722) (lf 1663171) (lf 1663171)) (node (lf 132507124990184) (lf 120952453726244) (lf 132507124990184) (lf 132507124990184)) (lf 13087653934))) (node (node (node (lf 2483200005) (lf 79171280338960) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 12214337590) (lf 128105521160329) (lf 128105521160329)) (node (lf 2023635) (lf 7231871349203642138632) (lf 2023635) (lf 2023635)) (node (lf 1153060609204256988) (lf 134155183489116) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 95118293049483) (lf 8053751832) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538661834773) (lf 16912449632) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990891) (lf 7305793435686459179020) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 909835981749305414) (lf 3178789) (lf 3178789))) (node (node (lf 99516339626131) (lf 774711501327269928) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717040857256) (lf 882786897200971796) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056427) (lf 828753594659684388) (lf 2056427) (lf 2056427)) (lf 3539297)) (node (node (lf 1319063) (lf 819749698234925100) (lf 1319063) (lf 1319063)) (node (lf 1892551) (lf 127556167467068) (lf 1892551) (lf 1892551)) (node (lf 16309182643) (lf 11140726822) (lf 16309182643) (lf 16309182643)) (lf 16107724912))) (node (node (node (lf 10134560903) (lf 92363272028184) (lf 10134560903) (lf 10134560903)) (node (lf 128655344124076) (lf 102261024358458) (lf 128655344124076) (lf 128655344124076)) (node (lf 138003407855771) (lf 127552476479496) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 9003056040948131495986) (lf 2023615) (lf 2023615))) (node (node (lf 9731956875) (lf 774704903452196892) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740181) (lf 119854821277786) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443580645) (lf 1044916484390027284) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 8560280157574954451026) (lf 3359035) (lf 3359035))) (node (node (lf 31337759285257) (lf 819747497601056808) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860085) (lf 107764957872164) (lf 68723570860085) (lf 68723570860085)) (node (lf 139104396091565) (lf 15838576676) (lf 139104396091565) (lf 139104396091565)) (lf 3457393)) (node (node (lf 4362346513) (lf 131952938975276) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 945866978798223434) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 134706416615604) (lf 129754318340146) (lf 134706416615604) (lf 134706416615604)) (lf 79171279847440))) (node (node (node (lf 9740061028098951421958) (lf 95661806960664) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 16040452263) (lf 688192) (lf 16040452263) (lf 16040452263)) (node (lf 68725718556701) (lf 945830694042075144) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 9002956965054864048184) (lf 3162371) (lf 3162371))) (node (node (lf 88520417976457) (lf 819740902141902876) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669479) (lf 909801897895477256) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638257831) (lf 7305712375291212873748) (lf 15638257831) (lf 15638257831)) (lf 3260741)) (node (node (lf 14698373275) (lf 11275272232) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 13289119814) (lf 532543) (lf 532543)) (node (lf 16040943823) (lf 120952453562404) (lf 16040943823) (lf 16040943823)) (lf 3416479)) (node (node (lf 30239724199943) (lf 95665565204526) (lf 30239724199943) (lf 30239724199943)) (node (lf 130855776862350) (lf 630578717038575624) (lf 130855776862350) (lf 130855776862350)) (node (lf 8389615675) (lf 14764703804) (lf 8389615675) (lf 8389615675)) (lf 8855193839290336739344)))) (node (node (node (node (lf 1204363) (lf 79170474868752) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 12080283700) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327672045651) (lf 801715503818375176) (lf 64327672045651) (lf 64327672045651)) (node (lf 139105067245805) (lf 129755928952906) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13624369291) (lf 8053587992) (lf 13624369291) (lf 13624369291)) (node (lf 133603213598867) (lf 131955220676686) (lf 133603213598867) (lf 133603213598867)) (node (lf 876645) (lf 101164465455116) (lf 876645) (lf 876645)) (node (lf 3358995) (lf 9002920942854914785348) (lf 3358995) (lf 3358995))) (node (node (lf 14161436819) (lf 138548935098396) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 1044912086343999500) (lf 66524816023605) (lf 66524816023605)) (node (lf 16175145129) (lf 9002902902068126203924) (lf 16175145129) (lf 16175145129)) (lf 3277139)) (node (node (lf 990879889489084564) (lf 6715425585324827770924) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1459212463387459588) (lf 990896933328093234) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1990771) (lf 990907372917112868) (lf 1990771) (lf 1990771)) (lf 13087752250))) (node (node (node (lf 10000343173) (lf 774704900767711256) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 1135007169977516086) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 2023575) (lf 8117315064743311228936) (lf 2023575) (lf 2023575)) (node (lf 974959) (lf 828760191998033970) (lf 974959) (lf 974959))) (node (node (lf 95118293049477) (lf 6346436651858344083484) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412501) (lf 981897974504915022) (lf 64324987412501) (lf 64324987412501)) (node (lf 1876069) (lf 990868890010124300) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1062958370958999622) (lf 3309861) (lf 3309861))) (node (node (lf 98966516703378) (lf 6641611585233067819048) (lf 98966516703378) (lf 98966516703378)) (node (lf 11584834534455804051482) (lf 990873288258060308) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 68727060930605) (lf 1044926379994693668) (lf 68727060930605) (lf 68727060930605)) (lf 3424615)) (node (node (lf 1269903) (lf 837764094328520748) (lf 1269903) (lf 1269903)) (node (lf 15637995717) (lf 107764957970500) (lf 15637995717) (lf 15637995717)) (node (lf 68727597867093) (lf 828753596270444582) (lf 68727597867093) (lf 68727597867093)) (lf 1135020368882270286))) (node (node (node (lf 13355835527) (lf 1080956277062172696) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 113262180548666) (lf 1417261) (lf 1417261)) (node (lf 1126020867820175514) (lf 9002812823478508863496) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658067577) (lf 1098979471933276216) (lf 8658067577) (lf 8658067577))) (node (node (lf 11745222795) (lf 95667980976156) (lf 11745222795) (lf 11745222795)) (node (lf 101167217918100) (lf 120959097626716) (lf 101167217918100) (lf 101167217918100)) (node (lf 16443547845) (lf 97866467393556) (lf 16443547845) (lf 16443547845)) (node (lf 3277117) (lf 9003074078436385194076) (lf 3277117) (lf 3277117))) (node (node (lf 10330428900450345582600) (lf 837761896110571560) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738221977645) (lf 120952655151140) (lf 35738221977645) (lf 35738221977645)) (node (lf 1080994218402152620) (lf 891810587452260388) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3277173)) (node (node (lf 10805805200) (lf 8855364991469339918380) (lf 10805805200) (lf 10805805200)) (node (lf 1053962173398212802) (lf 990907373118521426) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121147447) (lf 111063023042616) (lf 8121147447) (lf 8121147447)) (lf 6641530507245635469328))) (node (node (node (lf 11342520455) (lf 12080021528) (lf 11342520455) (lf 11342520455)) (node (lf 1466419) (lf 983104) (lf 1466419) (lf 1466419)) (node (lf 12839492372788973043740) (lf 1098953083654373384) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326211) (lf 990899676335603772) (lf 3326211) (lf 3326211))) (node (node (lf 87970662170764) (lf 837755299040804892) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651925142) (lf 1062924286098661384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15503777959) (lf 828743699323617300) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 51129237020685) (lf 8855364989270316662824) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 1564752) (lf 1564859) (lf 1564859)) (node (lf 16040714415) (lf 990899676335603748) (lf 16040714415) (lf 16040714415)) (lf 107213658325016)) (node (node (lf 96218610196615) (lf 819754092523339828) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 7305541231908302716936) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980599003) (lf 108864805060676) (lf 16980599003) (lf 16980599003)) (lf 774698305040252944))))) (node (node (node (node (node (lf 548869) (lf 810727102059282448) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 837768493180338228) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716473473078771728) (lf 81372987424776) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846250171) (lf 127556503011396) (lf 16846250171) (lf 16846250171))) (node (node (lf 756683911430455428) (lf 100059853537304) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92487031301390908245950482) (lf 138546787287104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138553297944732) (lf 8707908112678497615880) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326217) (lf 111056043720764) (lf 3326217) (lf 3326217))) (node (node (lf 5570207763) (lf 85767544635420) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813353) (lf 9396019212) (lf 31339772813353) (lf 31339772813353)) (node (lf 13282196226605860044900) (lf 8707691946493453205524) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162443)) (node (node (lf 85837127663781805736280084) (lf 981877084186689576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 14764728412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13577380161132323242088) (lf 990900775847247908) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 878294296783290396))) (node (node (node (lf 872488965) (lf 9664364560) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 138550545711156) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045637) (lf 990866690986508296) (lf 64327672045637) (lf 64327672045637)) (node (lf 141304224653533) (lf 16375513168) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9887580933094851559428) (lf 786456) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322962) (lf 16107044948) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1892581) (lf 9395896332) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 8560235113882099269700) (lf 3326229) (lf 3326229))) (node (node (lf 46732801155093) (lf 1134992876326617116) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023593) (lf 747678908379611156) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040960235) (lf 9002956945263654748180) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 778273) (lf 810742497369554988) (lf 778273) (lf 778273)) (node (lf 1468229558850871362) (lf 945860937456959544) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 16846332147) (lf 1099005860212703268) (lf 16846332147) (lf 16846332147)) (lf 13087014976))) (node (node (node (lf 882786900221427845) (lf 85768349646872) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15772016813) (lf 1080963973643927606) (lf 15772016813) (lf 15772016813)) (node (lf 121510733439179) (lf 9127297032) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 7748515314347014651954) (lf 2105591) (lf 2105591))) (node (node (lf 774704907278172292) (lf 756690505747988508) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864357) (lf 1135020364117311566) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852630117) (lf 828743699055018004) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 9002956974950468698186) (lf 3359023) (lf 3359023))) (node (node (lf 3691192343) (lf 98967321215016) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078618) (lf 1098983322371915796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13429788191944845590572) (lf 13153894436) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309929)) (node (node (lf 2214830105) (lf 94563637657644) (lf 2214830105) (lf 2214830105)) (node (lf 1908933) (lf 1062957277017636932) (lf 1908933) (lf 1908933)) (node (lf 112434676543674628493180980) (lf 8560280133385698639910) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 13087211616))) (node (node (node (lf 1122313) (lf 94562295316504) (lf 1122313) (lf 1122313)) (node (lf 1351139265865949196) (lf 138550948364346) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 53332555816989) (lf 990866690986704904) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 8707746009480191049784) (lf 8658034785) (lf 8658034785))) (node (node (lf 7600842263877932630150) (lf 7600869292068403839004) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 12818907144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7047274567) (lf 111060607123476) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 10537361547) (lf 92367030321192) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 12819152934) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584211023) (lf 101159096746020) (lf 7584211023) (lf 7584211023)) (lf 3424633)) (node (node (lf 88253503491431971867082756) (lf 1135001672419541036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695823) (lf 1044956066809110620) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 129754720993336) (lf 2023607) (lf 2023607)) (lf 9297861653864642740240)))) (node (node (node (node (lf 1106053) (lf 819734301314039824) (lf 1106053) (lf 1106053)) (node (lf 1035923583082487942) (lf 927840484519837748) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 102158438020455122562727954) (lf 666607517010395144) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329366109) (lf 120959567364166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9597722763) (lf 100063611633688) (lf 9597722763) (lf 9597722763)) (node (lf 133602945179827) (lf 138546787385408) (lf 133602945179827) (lf 133602945179827)) (node (lf 778331) (lf 8117234002149041668108) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 134148203872316) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 1134992876326354972) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 882810539720867852) (lf 35737953558553) (lf 35737953558553)) (node (lf 13282196226605860028456) (lf 1062930883168141332) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3211601)) (node (node (lf 121506572230805) (lf 9298239969427482083368) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 15838576735) (lf 680003) (lf 680003)) (node (lf 141303419347177) (lf 1062960569982205988) (lf 141303419347177) (lf 141303419347177)) (lf 107213658783784))) (node (node (node (lf 1409392645) (lf 138548129792016) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 981883681256456244) (lf 101716168335497) (lf 101716168335497)) (node (lf 12544308434414017740820) (lf 91268592222216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153060609606975708) (lf 134154512400466) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9887652997286160605188) (lf 113256140750872) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 31339638579221) (lf 138553095848026) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925351) (lf 134149814779916) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 8707908145663846449220) (lf 3391773) (lf 3391773))) (node (node (lf 83418980840614172431630340) (lf 6862963506918730334248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717040857256) (lf 801722103908155412) (lf 101717040857256) (lf 101717040857256)) (node (lf 16040943819) (lf 8707908119275567382548) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 778263) (lf 100067101294636) (lf 778263) (lf 778263)) (node (lf 1695943) (lf 108858027065404) (lf 1695943) (lf 1695943)) (node (lf 16577880243) (lf 107763280150566) (lf 16577880243) (lf 16577880243)) (lf 1597524))) (node (node (node (lf 4764803079) (lf 810740295393411096) (lf 4764803079) (lf 4764803079)) (node (lf 15772115119) (lf 1080963974181027894) (lf 15772115119) (lf 15772115119)) (node (lf 138003542139035) (lf 9127460872) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056431) (lf 1098976173398556722) (lf 2056431) (lf 2056431))) (node (node (lf 5301739535) (lf 6862963500321660567580) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299797) (lf 8053850196) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852564517) (lf 81369229459476) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 1044956066809086032) (lf 3424567) (lf 3424567))) (node (node (lf 1237127) (lf 9297969753449839362088) (lf 1237127) (lf 1237127)) (node (lf 68723839311931) (lf 105015306240036) (lf 68723839311931) (lf 68723839311931)) (node (lf 139104127639725) (lf 14093533220) (lf 139104127639725) (lf 139104127639725)) (lf 3244397)) (node (node (lf 2214797329) (lf 113261241024556) (lf 2214797329) (lf 2214797329)) (node (lf 127556637982856) (lf 990900776048754758) (lf 127556637982856) (lf 127556637982856)) (node (lf 138554908754148) (lf 107764085456946) (lf 138554908754148) (lf 138554908754148)) (lf 819734300642705424))) (node (node (node (lf 9739988966106397196292) (lf 94566053412888) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1360147564766552078) (lf 1135009369001033786) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 68725987057749) (lf 8117450172732132589576) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 1098979471933440056) (lf 8657838145) (lf 8657838145))) (node (node (lf 10035389081661512728588) (lf 819740898383806492) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107957911) (lf 882780300131205128) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040927463) (lf 127553281785876) (lf 16040927463) (lf 16040927463)) (lf 3178821)) (node (node (lf 14698111123) (lf 119858042454056) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 13153894463) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175194343) (lf 1044936275599491108) (lf 16175194343) (lf 16175194343)) (lf 3187075)) (node (node (lf 88255274414894044026257412) (lf 1135001672419835948) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130855776895174) (lf 1099005865245966440) (lf 130855776895174) (lf 130855776895174)) (node (lf 13872528070710259417144) (lf 13556596796) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 92368640737296)))) (node (node (node (node (lf 1138823) (lf 102264245534736) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 98964100087860) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361344659) (lf 9002677715489687502856) (lf 133605361344659) (lf 133605361344659)) (node (lf 114852675792889672658419804) (lf 13556645962) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1171595) (lf 5637668888) (lf 1171595) (lf 1171595)) (node (lf 102816619585683) (lf 13825114190) (lf 102816619585683) (lf 102816619585683)) (node (lf 106390194929471084095471648) (lf 1044912086343516172) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3440913) (lf 1062970465587003452) (lf 3440913) (lf 3440913))) (node (node (lf 14161207443) (lf 10469769244) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 945860934504169484) (lf 66524279136281) (lf 66524279136281)) (node (lf 16175145189) (lf 9002893894868871446548) (lf 16175145189) (lf 16175145189)) (lf 3342673)) (node (node (lf 121506840682637) (lf 783720899605282860) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 105015306321970) (lf 1728707) (lf 1728707)) (node (lf 140753663541484) (lf 127550328799268) (lf 140753663541484) (lf 140753663541484)) (lf 13087719478))) (node (node (node (lf 4630683653) (lf 1080943082922999824) (lf 4630683653) (lf 4630683653)) (node (lf 101166412513416) (lf 100062001102902) (lf 101166412513416) (lf 101166412513416)) (node (lf 1728663) (lf 7305658325498614562824) (lf 1728663) (lf 1728663)) (node (lf 1056887) (lf 129757942218856) (lf 1056887) (lf 1056887))) (node (node (lf 86321394720901) (lf 119853210615832) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299827) (lf 16107110512) (lf 64325524299827) (lf 64325524299827)) (node (lf 1925315) (lf 882782498147827724) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 945864778902536262) (lf 3195173) (lf 3195173))) (node (node (lf 99516339626117) (lf 8855211866882985787432) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416630952) (lf 891794096455729172) (lf 12416630952) (lf 12416630952)) (node (lf 1925323) (lf 91263491948580) (lf 1925323) (lf 1925323)) (lf 3162467)) (node (node (lf 1319055) (lf 9297978762848117375020) (lf 1319055) (lf 1319055)) (node (lf 1630343) (lf 127550328922172) (lf 1630343) (lf 1630343)) (node (lf 9224480056519836713138) (lf 127554489745446) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1597560))) (node (node (node (lf 11208302727) (lf 11274616856) (lf 11208302727) (lf 11208302727)) (node (lf 128654538801290) (lf 1080966172667019322) (lf 128654538801290) (lf 128654538801290)) (node (lf 1126020867820241098) (lf 129751499767816) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1958079) (lf 882806686598266936) (lf 1958079) (lf 1958079))) (node (node (lf 9731956871) (lf 774704904257503260) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025331) (lf 1135026961187274842) (lf 134702591025331) (lf 134702591025331)) (node (lf 15638241477) (lf 1062930883167944724) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 9003002015344788996178) (lf 3391803) (lf 3391803))) (node (node (lf 10330428900450345598996) (lf 819747499211669544) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064438813) (lf 108858027065380) (lf 33539064438813) (lf 33539064438813)) (node (lf 139104127590573) (lf 16375513124) (lf 139104127590573) (lf 139104127590573)) (lf 3482023)) (node (node (lf 6509830161) (lf 11543707692) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 990902975072010314) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135041812513980596) (lf 12348522552) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 79172890460176))) (node (node (node (lf 9740061028098951421956) (lf 11677319192) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16040452239) (lf 14630469696) (lf 16040452239) (lf 16040452239)) (node (lf 12839492374438441861204) (lf 990866690986868744) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3187075) (lf 8707908139066776682552) (lf 3187075) (lf 3187075))) (node (node (lf 720655664502898824) (lf 837755296893321244) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 100617327796375) (lf 945830694914506760) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040911047) (lf 801722102901522452) (lf 16040911047) (lf 16040911047)) (lf 3293509)) (node (node (lf 8043618171440365453450) (lf 138549740404776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 13288333382) (lf 516155) (lf 516155)) (node (lf 16040943791) (lf 127550328635428) (lf 16040943791) (lf 16040943791)) (lf 3359103)) (node (node (lf 88859811120682653817520134) (lf 11677630510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071970524325265550) (lf 76974940848136) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8255135803) (lf 15570108476) (lf 8255135803) (lf 8255135803)) (lf 756683910288834576)))) (node (node (node (node (lf 1597579) (lf 79171280175120) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 119858847760436) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995624981) (lf 828737101985251336) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067245789) (lf 14093533264) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1663115) (lf 138546787123224) (lf 1663115) (lf 1663115)) (node (lf 837769598330101906) (lf 13825409102) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 876647) (lf 9395732492) (lf 876647) (lf 876647)) (node (lf 3424531) (lf 945863679390908484) (lf 3424531) (lf 3424531))) (node (node (lf 7748434236364146507923) (lf 927827291588378652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 1062954524816015372) (lf 31339638497305) (lf 31339638497305)) (node (lf 1080992019110461608) (lf 990873288056635412) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424597)) (node (node (lf 990879889489084556) (lf 6862999537914772619308) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1459221259480481796) (lf 1044940128856637490) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852679251) (lf 1098993765584617508) (lf 7852679251) (lf 7852679251)) (lf 107214866743354))) (node (node (node (lf 13221568645) (lf 819740897712504856) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 12214501430) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16577618119) (lf 8560036922513145774088) (lf 16577618119) (lf 16577618119)) (node (lf 974943) (lf 828760193340211250) (lf 974943) (lf 974943))) (node (node (lf 6346382602072256233604) (lf 6641584557038233780252) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538930286629) (lf 113256140800078) (lf 33538930286629) (lf 33538930286629)) (node (lf 7315726437) (lf 8707854071681992327180) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 1098987168514834502) (lf 3326245) (lf 3326245))) (node (node (lf 98966046916740) (lf 95668786282536) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550665754) (lf 1044940126843371540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13429788193594314408036) (lf 1062940778772611108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506535)) (node (node (lf 1564827) (lf 837764095133827116) (lf 1564827) (lf 1564827)) (node (lf 13356277897) (lf 945863680263340100) (lf 13356277897) (lf 13356277897)) (node (lf 68727597867061) (lf 8560118003799113007142) (lf 68727597867061) (lf 68727597867061)) (lf 13087014996))) (node (node (node (lf 11208417415) (lf 92367030124568) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 12482936890) (lf 33538124849165) (lf 33538124849165)) (node (lf 1126020317460381850) (lf 828737102253850632) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658067569) (lf 7305793459875714990136) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892706443) (lf 7600842270470639566876) (lf 13892706443) (lf 13892706443)) (node (lf 134152768102578) (lf 630578720997998600) (lf 134152768102578) (lf 134152768102578)) (node (lf 1099008067021611204) (lf 101165002326036) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3350935)) (node (node (lf 1269787) (lf 11274813480) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 127556167467044) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135039063399415980) (lf 909824986230177828) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3309941)) (node (node (lf 303139) (lf 927836089292013612) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 1044950575089516626) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023667) (lf 12348686392) (lf 2023667) (lf 2023667)) (lf 6862891436130552741904))) (node (node (node (lf 92918464454789) (lf 927840484519739416) (lf 92918464454789) (lf 92918464454789)) (node (lf 32439284441139) (lf 16912449600) (lf 32439284441139) (lf 32439284441139)) (node (lf 139103053766813) (lf 8117513223126915891208) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178761) (lf 1098986069003108412) (lf 3178761) (lf 3178761))) (node (node (lf 87970662170760) (lf 8855274910680699322396) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651826838) (lf 1098983321566609416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076870068535266164902) (lf 7231952420594004721684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975)) (node (node (lf 51131384569877) (lf 92365419872296) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 778320) (lf 1564855) (lf 1564855)) (node (lf 8855513644349823500462) (lf 1044942872669356068) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 13086752792)) (node (node (lf 127005338443943) (lf 819754096281436212) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192721) (lf 8117197971152999383048) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980598971) (lf 111063828348996) (lf 16980598971) (lf 16980598971)) (lf 94567664025616))))))
set_option maxRecDepth 524288 in
private def p30983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15cc2cc4ff981fe016c1074ff782ae3fd639686ab8ed21aaa225c44b03893fce6b48d6d006e041c7f8c13118fe0e82361c7690d851b3e3b486ce9fdf016c0e24fed8ae6164a7f5c5c51fd30e843afc6f70ebd3f9e352875e9fcb016c7ed820e9fc7136c1d24fe18a96154425d4fdf82e6050a13cc65904f207127eec5ff0bf20a9a7edc0e101ba008a1d0c38907413f66259801b041d3f5e246866f09293f566768df502f632a27e9c5fd08fe18ba7e8c3631f9f11c44b34fcd870203647944fcb83960d340b081869d4b1094752496783b2259a24cc48d09313f262b7856d09753f1e39687678ed21d9a609c48d039a11c424a4887910e304c42a831110a1304e194831712a1221e1958315064e221a608cc110efa0ca43c64c1186560c9c3bf4c01817606825fcc7870f1a1e3c5fc878a97ff31a4600817b18252fe61a6896697e72fe45ff817f03022fca5ffcc1102f62ffa605c4f50a3d2fe66058bf902fa319a7e2c057007a021a76bc6c90ddd3ab66968ead08463b5a447c389006e04bc63f83a090bf223c42f4fc382ce02d40cd4fc18ce215543164e939a223a4c2118e7e9f7f382c67984231c5d28ee3388f6b1f6612ea3c2c7910f560c943c24967891a19bc24a8f731e01255e1ca853709750d1e1be8346911f223c192830f12ad223e4b383131475217e447885f061a22727dec11308313eee7d98fb49f7300640434fb7854e09340114fb580ae08427d9c4fb09f21962143c1e3050d3ec61328c929f5f17fc1a34a6594fa246c1a68a649ed719c47b54fad8e8e1a1639386849f5713d41064fa982d2067a7d3c537013e09627d2c1db1f4702ec07e427b870209ea77dc4c30a1532162bd857709750e761c4839c942f130c1d049ff988a03ac64e48799df621e444289fd065227fa442c30f062e285a43ccefb110a21e4188887a874713241d146f78e4e1bda352c7270d4931fe37c86a78dbe1a9a637cc7f190a10846374f0389fa3c0a7d0c4d309ea3e02363c7290ef21b1c7cfc56906f603341374f9d81b203f21c2c66106ea07641b283849f37198c1c14f99891a19ac1ff84968c6b02ec05a863500b6008a7cbc38909920e7a7cac0eb10513d66263802b1eb13e4e26386110a8d1b263b786c88203274c29e8ab481f704040db80fa9d673e4c26784cb1d653e4e6c084c71b053e466a382191b5d0ba61bc82e89f1f1a043784f7186ea3dc27c6c02d073d3e2e1768f029f13008c784829b05f90f7e0b5816707bd20961ff83f910493e1e3708f858ef21b1a7c1ccc30432336a357c7750d5d3e062fd85f9097503266a68db50432313a062c0c5002203227bfc09507c13df626a851e9e1f03947874f7b812a0f8a7bcc47f0c653dde06c80fa9eeb12340ec8f71092e3dce37487318e661cc27b8c1d9070d3dbe0208f1700453db61be86071ed715b432c4f698b6a047415141a38b4a17520d0c1a10366068a7b3c4c503d93d96275805107593d8e10c8f6183d63d7e0388f5d8d6e1a063b886809eb715cc2cb4f5983be3d5e166826103dd3d560bc84430c1612227a9c5ff0cb13d46338862a9e9f1d3c35c4f4d844e07aa7a5c02701d602a27a4c6770ddd3d1e0ef803104c607ba7a2c0bf031a064c0e24f43873e151c7a0c6f30e9f1d843a7467b8cf61d742e34f3f8bce054417e47078e0e1dbc3774f3d899a00dc21683a29e7712e425583a49e73163c2c686589e6f109408381309e6b133c16881ee9e6704c4798c6bb0d471d4c3514f2f8d5a1ccc3b54f2d8ae2165a795c1b7036a09ec32982fe9e5315cc13d4f2786f2051c2ee82eb0bde3c9636687790ec5050e2fe845a827b050c009813c9e47024c05f4f1d872a3c72790c4f504621526179854580be084224ec549093a15122cdcf17027116562ca86490b353c7e29285469e3b14dc04f83e09e3712ec2bf85a70cb13c6624f85089e2f043c08681c49e1f15f41f94ee58afa0fda31ac18d032602d40e2810d1dc918ce31986450c693b960608023031a064c7724ef785b23bda003c00700063c3a381c7270e051bee3b787068cef19dc37d4f158df61dbc3a14f0d87223c32789c6fd0e111c7633d871c9e23001c000874589ce0eaa33cc6790e891bf633c86fc9e1f14941ea4f0d89ba0e92360c76f0d813c2e39786998eae1a622b1c14b029e008a2afc5630952157a784c14d0292008a783c5fd1e0b05ac22d4f0380c60842780c37507093bfe16a8efd82220a8a2ecc07900fe008a2e9c5d90956174a183c307063a0c1418c8956860f3bf451d830712cd3bf6185832112a13bee77d8efd06460c2c4434efd9df628ec184889c9df70c74182831b111d3be61a88a529def044477ac5ab05453bce0da81bb033d3bc60b3816b07c5390e0db81bd033d3906176833283d7077c0f54d6589620a6410942b19aca0ac472e4e3f9c7e390415582bf1ac1390672182ad1ae50ac61588d79055a39126b2ce4105860aac15f8d649dd73bac16182bf1aad3bbe325864502d20d1a158c2b1058e356a776cd450576373272ece5d1c83390415b82cd1ab139066b882b31c813bae6a182cd1bd139766b38e3d05763972774cdf90b0637da71fce3f1ad60acc72c4ee780b63b9602f81c49dc7010c1d24ee180820502644cee11dc6009c0158c889dc73b84602803117e53b86014802f006a2fd276fc1d90705) (ReplayFast.packedGroup 6 0x56a08dc14720a5045e08d81170389438645684731085414e33381d320a5437e0078017018d42661be81690389423607185712119424612b8575213141568488ab320aa43761fc8a9ea0ab415455b50db8afa03941fa43bf877e0ef411d46d78dae1b8a86cc09320ad424682a90d503b640f282bc52d04ad415684881db0ce2415482b90290a9643627c3cf8704dd436612b8097012603f27f5c1d91fd542463388ab3105a0fec3c28a9ea0af424482b90d5a1aa20b286bc1691f5d435655983ff156d434e2d585d49f3f07547cf866d1f0a1b841bd4f0b9e1603ba868c0e1040a09ea078c1d7209a03c2867c4d90ba1078602681e0a18b15f486250cd83820c02865cab308e6246a864c111053d3d0e8038f430c31431e7ed827aa18b039413d50c382d20672860cfa71e1d42fe15282fca17b191432490bb88ba06f41f950b98c8e192485a4f2380823c8a05fc041017d42de0de845ca16b07ec859c27b03820bfa858c6790de142b603381f10a0208fa07cc1a11c86067c85680f8a15f194431850ad807a01ec83a50ab879a1662854c0431fc541961be9064a14f00f47938022a14b0ebc1f750a39e4e021a850cf43200d427e0de80fea13b1aac84dc6e506f5426629b83f2a12f15542cb509587660fc27fac1cd024a3fd46094fb183b23ec2849c175068d42462aa9028a11f12a425a85d4a05b095c1298537205941ee124907aa11b0ecc1fa508b824a0612844cf010312421e35986e8a10b033c0775083a09e0e82840ce2504c2353283fc6710aaa3d6a83ec20520f70a5c011416782ca059c2ec50798242055a83bc06702b541d60b28167004541ce0b681c49feb3fd40ae507189ba1752837c6470c9a18c2836c6910ea141ae28e8592a0d317fc31850678bbe1962832c603068e16be2d78658a0c715ac13750618a16417e33c86b6a0bb14d412d505b8d6a07ba82cc52d04a941562b980d90b32415407f5057817640aa82ac2331e51414e24c8ff502b540be336902ea0a309ec2bb8258a09f1afc37c504d9e161262825cf850d25412603f80b901f5411e1c18f7502b5411678482fea087182422f50418ae640fe28e8598a07b0214813503b8aa612ea81cc0b90166008a81bc48b08b940d61ff8fb0a0670104060503181ae03fa817d0130eb61622816c17508b91e1628e8784a057021407d50298a3a1652813c0db01fd058e0b185f70681409606c8fa4a047015c10743c581b60fd42cc83c501fd408627a820ea03f05ac22e501d837a03e280dc4cb04c63d1c80ccf4f0a8d3e267c48588a02f05d4304845ca02b0ebc1f8501383964032808cfeb201f1ba43988498a01b19b4780500b8d361ba27f5c66f1e013ec63378f011ee60eb27cdc73d0b153e3604a80c68eb71bac3ad4f899ed612627bac6ad0dd13dae39887589ecf15ac1384f63885a301a7a2c71d0de93d0e39d872a9e6b08846a94f2b8dd21cc47eb4f2780a601540e24edf89a6147a608c57107e9285e00b8086910b13347f5485f89a6302a3c2c5710b311de623990068eef10846714775823a16d4152477398ae13246244771814203ea31ac0410c6909e61c082788edf01047a2476986fe3e223b0c3891e851d760158f62892b199c24a437586ea3dd23abc3171e4d1d560168a168bf717ec7b5475398221e123a2c2611f611d0618488848e7f221c42f473386ea3e6a1d1c38907451c9e1c48f8c8e4306e4795438b87161d1224bc0351e690e1e0ef8f6683cf077c0f3437b86ea0e1a137c37b04dd0eb62468496874f0e2c1d342eb87160eb20fbc37905d507860f081f683f307840fc427186f609c21eac38d07a90b9e1bc82e683db077c0f641e983be07a20f7c1df03dd0a260f18288850b078c14246ed86ea3b7a1c1c37507050e7e1c4839e87370e241cd440d871e10321d4c38b07510eae1c583aa88170e3c20546eb8dda1baa369c6ed0da5042e399810a8dbf1ccc39046b38e661aca34dc7330d351ab639986ac801b1b7c00646bf8dbe1afa348c6df0d211a1e36f86868e2b1c9c38a468f8e4e1a3a39ec7570ea91cde3b487368d131da4344471f8ed21c7a365c7690d951cee3ba87728daf1dd436b46c58eea1b12321c7790c8519f63bc867c8dab1de436a46cd8ef21b3239cc7530eb91c963a987248dbb1d4c36e47238ec21c8a388c7610e211c2e3b0870a8d1b1d84346470f8ee21c3a252c76f094919d63b786748e331dbc38c46438eee190a276c74109d91cde39e84ec8d431cfc27644a58e6e129234fc73b09491a7639c84a482171a8408546898d3e042a33ec69d02150236344808c801b19f400646758cea00327abc1df098e3d5a804c04507490cf61bb833c867f0ddc19f434186ee0d021e9c38d07a50f5e1c683d687a30e341e8440f871e103a803c48d0929124e24684929fc70e447f14fd783b23f5a771c3911dc53ebe1be8fae9f7b0e5c7de4f8b89fa3e2a7ccc1d71f3140163378f7087bf0e541ef4f7b872a3dea79ec3891e793d1e2658f469eff0e547bf4f6587163d9279dc0431e753ca61c08f289e0f11fc7835003872a3b8a1d2c39107490f961ca83e487bb0e541ee42fb86fe0bea17fc37f05fd0c061bf830085fb0dfc17e43e1872a0f821f1c39507c510661cb84189de30e547784f3f86fe3cfa800c0451e193ffe26a85d09ffb355c2168d469ff7)) (q (ReplayFast.packedGroup 6 0x17ac3b686eb06f54666334837aa2930d9c4e151059fd2171a864c4a9096a173a5e4c37d06fe28ce4788a35069a28ca5e3c4a1050d10365a5840d09a2132c5879195178d2ca600b80c29647004c00e80c09617013410c9104881b2c2c594840d16e24524591842317012c8e1408039042e0b145e4440d96e22c2c5948b0516460b442064b2386fa0dfc5c88b6b0b560b5c150440d8072452458b81ef081a2e0258bc25d228110362cf8425020e1ad438c840c96172dc401c837f06fa432416a82a91dee4524140919b162e2c8c58584212331466e84184b5232d466610b8bc8a32f0df41c08af0974f10845d3519586fa0e042968af0a327098c0f551918d6a1af435b86770d0a19e48c6518f8962084a8c6c4e7009e142403883fd075545d68bd81e8972f013c5cb4f1389ce3c462c18508976b01c47d68508972f0fa41d5400787d2001c7898f1096cf139c2844ae386fa0e048c1428196ce0dfc1c0917505023eac119918116e22e5c01c802d15c52e5e5a5918d05520afc1568bb5172d4636268837f07023eac10a823303da1af437b872715cd462e01683a11f1e01c28c4c4cd058e461e01c8bc8a30709ac296825aa3030dfc1c08fab04622daa34ec7030d3945fe18b8329135945c6257856097870df41bf8381231209525aac68517390a068ba8281178613142618b5497872f0c2688b5e85030a045c44aed895e1562575c2e321060b7a140cb6716960a041bf8215044a089c88c833715d90a061408aeaa2db13642e784b50ab12bae8ba8b7085032d9c8ba8b4b05022bac57f508386fa0dfc5f5c111054d2f7e7978156975b14ac7bf494189b218a42e7484f909e25025d2c03917be07b25cec04f00e52e662f48a2496a700d40aa822322092d3e25a85d095d70aa45da8aeb16aa2eb45cc4aeb95d60aa45da8b4f16a644dc5a84b5385562d4a575c2a917d62bac15982ad17392e7e0078019027d2e7689b8ba495d72ed45d18b9f173a0854113911915d52e765de8039173a07aa5dec25d22792e7626c86bd0dee0e842ea85d30b5218a45cd841b17390a061408bbd16962fae1548bb505762da25decbbd16e12f7e35b86791df52ef65a5837d06fe0e045de8afe9793420c0f64b65854e007412d4b3f86fa0dfc1c0820b041a00648b64aff8072460c0f6428186fa0dfc1c08281167e2f7c1548b6917d6006402b82a7096216ac1068bc915fe2d9410a802d230207b25f5cbdf17d62dc25f7c04f02aa01ca5f5c37f0702082c10a82a9169600e48c1838697bf2da45dac37d06fe0e0414fc2a1053e12c45bac01904252cfe1be837f17862d7c5f78beb173e00e48a485ab05420b645ef82a9167e2ed4211826122ad0a061408b8895e3024c12d428196ea2d2c5b88b8d050245fc5bc4283a30607aa140c03907122bc40f1852522e2461c14082830d392bc68b2837f07021384273821300ae2bc28b8c37d06fe0e0412e9171231312bc109801704a5461e01c918583de460e35e82838dee0e7a140c37d06fe0a0c1408a32a2e30df41c0825d04a92dd61be837f07022dd45dec2150416083400b917096eb2ef48b28b74977b2ef45aa802d09ce013c1cf82eb85d61bba8c0c6bd0dee1c9a5dec4e7009e00ac8c091830d6a1af435b86770d0a19e41c580710a120ff45de5183870e2eb61598baca3031c9c015837f0df21afc1c382a9055a0ccc5b5517f86fa0e048bec537013e096a8bacb6706fa0dfc1c09175094e12a4109801704b50bae33b82eaa2f71ae43a78542a2f3003c1d25177915645be8b78a42a2eb2d9c1be837f07020e94007801122e7084c8b8c4af04b545be187831714f945b625882a6a2d714847bf47018e3a1c02830c4c520c20e1a8b4c4cf057607b28b3cf5d00e51f3e3e783110fa145961bf838122c713f40318212a2c314ac7bd515f899607bc7a78f1ea2bb005c060515b8d6a1af435c86fb0d1e1d3c1ea80a907fa150a8acc08b0d7a1a3c0565157a10607ba8aac4e7074d454e2238f7aa2a3022c056514f89ba3b8a8a6c5a90b9d452e32e8756a2930df41bf9147823a16d4153514589ae3b8a8a1c74f0a8128e65488317147145061be8381225144fe4e5830f136944f61be838120b117160978fe70b8944ee1a68a0a8ec313243b051398c16175a346c68d0d7144de1bf8332a26b16a4899c4d50ba944c60cc8ee0a25f18a42e9512d89b64472895c8e311c20d3c47651298126094a893c4e7224b013c1755123806a04bc79881ec9df7139c77d5121822604fa88fc4dd223b00fc1d2511b8b523ef2427c84f061a0c4c43d484f909e0c3c4a2511986fe0e0488bc0570415445636686e0a22700e41cd904f03d516ce20a84408b5f16cc2d751118bea186a680cd011cde0b446b5510f848a008a886c27b048e07fc25d510b8a5a1562884c6470ca6164a883c02b0446133c163910580e63d740f6510382ea182422d4f438cc23d0a880c0d501ae008a805d00b06f543fe2f28300a10b075c1fd90848d3f1afc34f50fd84fa16e417050fb8446354a87cc4d1074143de6228de5044e350a87ac49921da1b4c39a50f39e12008c14682fca1e30a441a34f6f81263dba877c093018d046e18b811aa1db0c5c0a385dd03ed43ae65582631aa543a664e82631a8504060808ab0a1cf3e9c22f809b02de096425b8022a1cb054422050e383a6) (ReplayFast.packedGroup 6 0x3e746c547f58cd235723f8c7f50fe249de1fc87f2a08f0cac44d4d8ba4ee03f26aec1d1208d332e6c58ccb057a357294dc09501854a66553853d15554a5e031820ea52b14f44bb5293983a30b288ac66903a24452948c1d123b549ce4c4927312c94a3e35586cf0ece0ba40ab82bd0bd54a3632e85bf0bd54a2e02b805506014a2633381d309314a1e18d8930a22b43b488a8382a50b0c4443252838052308a8edc38323b61b92940c1d124e549fe0ab81a9030549f62748508a4f707649395279838203da93bc0db0afd49d67eb8f730dd949ce337900f0dd949c67d68070815f17742f740ab815e000c055526f85aa066a936c02d24d927761fd89dca4db01c47c7cf8f0e4d49ae0b48346973717745cd45858e5e1cf42c2526984ea15fa5f1cbe3138749a41b08349138549a64dc83551399499e06c926583b603fa931c093018549860cc8140a4bf27644dd834f13892f8e4d58be3133d49761e484dea4b700ec061525983b6066a92bd0b1073d23064b4836f118149562928760a4a7076c07b521d820a4872928c7630bd5493e04d8256a39f12ac25382ed234e00641535175899645d2144c5a305114436642910c8ed312e43b44f11897e3c4258fc2bb163d46d632e91cea233009c8da4ba589862e925a9c2c516a543ae8758e369f7744647dd50fb89de43ea066c1d70199455e2689156a413131490451938062464a908c03524213d4e1be8f52a397077c8e5524d80660e82789c4bf1e253c7e2648f1ea35b12fc8d6503583ae40d224ac48d0929492e33387569c970534725501386c6404a7a6c02b1e99469611091a4a30b00e48c245b38bbe16ca24bc1df092d1bb633786eca1b309a486c524981b63042923c1b3037a03f2922c4c30e4d490e0218f8ca483134421491569e6f109479b523f92d60fec4b8523d888e0f8a034c38d011601a433a523ba0a2094a07cc1db01f148e601e813ea46f13bc2788658a46b16ac16b85d485d3177417450fb8a4e134c25d4e5580ba0712725c20105fd34c611490fa9a3b076c06b81c499ef33dc15c82d11c9d33de69182bb19ed33d667a82bb0572347267accf505a2392a67ccd311caa0b4467c4d3185760ae46984ba98502086c10b8ba8a4670a0410c8ae6a463036c0e2522f83a2055a916c39309fa3e02915c349069a23a2914c537013e11fc1f152278b3208ec2b782129e1715d425d40cd819a0ffc7858f9886eb19bc1ba52258b56173a8abc03922ad488e0498258a4430c4418788b8a43f0fa454e4f37806a0b4479b521d8b420a1a90dc4651159486613480c2a42f0b5c1515215820a0ae44474f338b5617424c0c0351e6607b24bcc97912fe0fe44c0521398fe04c2908c2c503d92b0616b8332906f2b0456683fb106d483e8d5920d8e061af25f7c02917dd482e1768efea413089c0f652078de61d3c29f52058d8219fa901c4b509561582900c09304ad47fe3438704a387106c8e151fd8e8647ee33b8f64a3f3055c8fbcf75070547d6176820a8ebb01343ae51f384be0b348f54139822204e28f8c3e91fcd1d2e1f4874b0df646a27a6c4c51e9947be2ee86428eab14b412c438f871e10843aa4f2b83b219bc795837aa3db04441524f6b9ed616228f5c4c523d300c40f74b09888a2c228f3c5ab02220b6415251e585da3bda8cac4d123293f9e02884eb07553cde2cf8fe71e6d478e33d86f4a2e3129c8b851e1899a223a8efc4db20110f9604f853707c947761fc88a8a3b71d9c2f751d9808a04fa7f3cfe70b8d3e1e17e82ff051e080c25d4f7181a6418a2b5c66f1ee2034c2b58f869f373e6c1bd51d79ed6162a7cdcf9b0dcd4756176832ea3a70b440f651d18a560f728e7c48d08de16f424a8fc70bd53d4e3388f52a16342c4284501d836640726b2c2ed1aca0a8a8e6c4f5234d472e1318496983b307415d82bd1809307660482d11839456e045852522b547261e38240a38f0b3412f81eea38b17f422b51c3888a2a8a8e0c52d0ab946fe12f8c46a37b14ac1f051bb84ae12bc10751b98a6e0f8a8dbc4bf1e26417c0f5406980d202928dac0eb015d46ce240816b091546c6240848b235f05ac22f51ad8a4a160c2a151a9811646a28d5c4e7009e0eaa8d4c52507a92e5e2738b96a34f0bb410851a589d20782285c4e70a15468e17682a2a343193432391978b9a18b2872c5e721c9465601c81eea30b00c40158bfa851304241598289162e07ba89cc2d921a505060208141211300740634bf19e8a0e825d1c2db226d2e862238fbc9737190c3b185ee972b00740614b1f899e16840f68287162f1b2435a4b0f83964222358c1890bde1d9c3584b098212168c20745d796da2d2c20685d7161e2c2401c84d10566461412e8261227a2c7a2ebcb4b081a2dc458b85d6968f14ac2b04b17807213441548b1716871af437b8b2d89a200e41cf4b17962e07ba2ebc5d7168e2cb41598b42968f134401c837d05962814508834b22ad175e1bf8b470bae0ccc5ca45d7965a10b421182cb09a200e4140821703da1ae43a78ba3173616a48ca9141232e2e8412e85210952175c3058546968f0acc5a18423085a46542688039168e09848c24be3869e26825a3cbf117c616a48cb84a90ba92d0e2688039228246548cb825d1686148425484b503de1ae43a78f930a8e44e45a3519f8dd61db28cec6692337))) (q (q (ReplayFast.packedGroup 6 0x29be9848fae908f4d4c0e881cb108d23d647a834f06ce23f247aca6f069a249a424c8f5061e21229c7c57b14e2172c9bb50dd8c9e194c01193770b960a5417081130b6d29c632786490c5a06942e58c84949b48845264929a1ba2ada480c929069e0d9c480492992520d34538538d94124dea951c4f72545208e3f08822a6bf195c298825b26be025c0e2433f85d206a419f4f438b7a11bc7a15281869a4a029c5d19f0bd94e261fd88a0a6ff1dd4872481585da09023bcc65d0ef11f869bf87e106b620529c3c3af08814e162e582e0a7070d4c1aa890e8fbf0d7c1a487dea7030a54170418b8246062a67acc1719ea4a4c665537f869e0d9c3ef537d8596348a946c76325194dee2938558a59f075c9674cfd99fa38f415c8d66a6f304ec16e53778a4e4d562ab84ba9fdf195c9aa8fef04254dd622f8482a6e7193c9a28555034a3f22770cb231dc14b962ba83af25c94dc61e68236a65f047420c47cd8f9a4cbc41083230fa14cbe18d831d0fad1f36512880706521f328edc28b265e0d1a409c5dd0622476a407c3ff14f51f3e40987cf06520c5c407481390421f5c18788129e37195c32786490ca618b42e58f0b0a623c6a93fc1c7024649fa9b7c3b300c94576007915ca6db04d40cd52db8c9e194c96d483f90820c4441f536b8966491c9b58faea14311cc850526f82d249bc1a3536b84920a442ec536989b215629b2d36505c14d9e2e5828f05bd4d9632b92a1822a4a829b1c66d07054d8617e822f06014d7e04d934e89670e4c259535d921229541ad8a8ea6b34d6448e935b869e23e29acd2c3069a299a865d0cb1575393e72782b31b354d5e089813a89670e542598a5781b60fc225bc4b7142a295c1a9890a9517199c3348a8aa3b719a48ed4f6181ae0192527c64f068e4d3a44dc02b1ec122364468311113528e65278a38a52319a4948535580be4cf29a9c1d9039a074c42053519c9643ca9a7c53104b54d360ed80bb01ed4d2e00e82a4a4f306d493c534981ae05340324a09894e28229a3c23b04820cb499e53458b963f029a1c34906be0d844815307836a4c1a98dc899038e24220c5c35f2636421c0c5534189de13e411d533f94f629e4936c3f914e52826254857e91d71324936418383960d7c98d9087030512de25b88eb069a282225bc35f069223fa259c4b3096d4cf632b864f0c924cd299dc091011e071291fd23f0fdd4ce62988256a66f026c0e253359f66084a999c18d018d489e28e8649076e09041969226a13f06cc84f533185163ebc997c1bb05f94cb686f8212a65701040639329803a04ea982c1b526094c9e1948732a64b14c412a4bdf97be17ba991c5a902260b82990c29324d54c7e2e585b68ddb0c5c0e98667251e0d7437286ec82370c5c08d528f828e1774947531d85d21b4436687310d5a1d8c24a8157085617aa792cf2521ca0e4c6424f25872e3212057cf25015d4c6e0e5835f07054c663148560a62f10442db53158a3a0902989c1d707f61262988c3cd01f54c3e25884b50afd061e0e3818707051cce09281d106ce11d439981878dca1ba435586b3030d4b460a385dd25a14c3618d8a24a617193c324862ea1271044783499f8526424a467c8cf11960d344cf48cf86be0d2446742fb85fa0bec0a6820ea49f493c1a3530982e2095a983c1c101fd4c160e080fc8237074c9678fc702354c0e7a69301a41a449a08dc667023512de25b857ea36b074c8da52ff82d20a2c1a352fd810a08fa97dc53124014be67e385ec830f061c0ab52f789de147a97ac08504814bce293855c9e1715e478552f185260d1a977c65d0b7a17aa973c15125ce4392976c015003e031a975c6571e2e04ea8fcc31b23f14ba61b688d0a3f307448fc52e78b6a0c02972d0ad21c947e6091835f23f145fe020813aa27f193c324862ca1eb45fc89f50ad872e16d425d411ba1ea046c85680aea5c70a3c17e4ff783a604947fb8c128c6f104424145f18b5217522f6c5f10c6e17b2970c0e703894b7e04b8256a5bb2aec2e08a26a5b7117c0dd84408b87170c5125111801e005c0ed80c6a1434284888528186524a0296cd2d906520c7443152d990ce0c8c4d04981820e260296bc36711ad4b5628b85949ff3408c7fc52d388fe407a968cbdf0bd54b3e33384988d531aa40ab52cd85163cfa965c1510601414604990509ac7019c11d480187fe200267cc1fb047120061fc880099eb33e467a8d631b4d33de67b8d9b199e0af46b05293809e449c8ff8070982f305c9494d63857a0b446b152c98cc211bc80352c785160b82527c329061e293a962c1db24614b0e239836724e94b0619682e28b0b0fe40e98584a57f0c4405752bd83f60cb411c52bb85163eba95cc28b256f3ebc0dd8300a56b051c17452b386c623aa956c433255943d60e990f4a56319ac24c52af8cd6124a67accf919a9332e67a8ccaa55b117c241862ea557139c83052a980720e82938c04f24e22d9a953c34303894a962ee83170bdd1616335858509314a8e1d7857ea3ef0744091835f23ee0562950c11903894a7e0158f4d009e3d7a94ec15b1e5e17aa8cbc15105fd450e01c81ec98bb193c3248630850700e41414c1da2861ae260bcc1d182e0ae462e41a58c9e19248cb415d8be21dac356815982ba06940ac41878352061a6c5c2d1085a455a6aec4a9094e) (ReplayFast.packedGroup 6 0x17342e58f249b931a443a8849c9b8f0c9c45c4d3b8eb614145324c3d923230f40e88842987b1d6c282891a92bb19ac7b592ae8f57036407b47a9869a29823c8cc3d1a76089c10c8dc68f1f372419b478d89f208323adc75b27291dfe3d5877f0a0a1ea2225c3370ca62574806844b265d1e2e16b895c8f0f1e443c6878f0f0e4a043c5500da1ca0cda4aed2cb066d231e62088c712ba3e247958964988331044b94fd989f249a269acd3518893d76262804f1ebd372616b8300830f04940c34da59262213419489389a1338dc643cc57044e3552620c97107f225aa615cc2b1b92369410c8c8698573424615821b188134261138d08937f26fc910475b8eb64e4a2c4c589201925564b189550622262a463c8c724e516263ad85889e37271c46a834d137936f67ef91bc9903109c20d8c80918f36f47c488c69b7b3e248178962987b30f4613821b190506960d280fa9b4f136c9794d3b9b42088469d4d6f954e2a941fc8a96986330c419b4a09899a369a0d2cd5d0c9e28242b98d6f0aaa4d147e081a5213e4c1c6de8653016636fc17f82a901d21cfc9d44dbf85ae293a69fc85712ea0ca44af4d099a7e08846d24d0399fe34242108d02985f088c6174d6f941215cc97d4d3d9a3a437a5a1c301051e3f82538cb43232928266df864914e2193c6b7863108c235745048d3d25ee172c05d8f1b0966090c6e08bf997f21e3c0ec878c9e3714c405c83a5097613dc1e74dbf9ade357450484f904ea3f6478d4d6f84d229c269eca710c9e1924134862c98c70b8c9a382de987f0b8c618c2ed05c101be015806f1eba07ba614d14f0c59307e2678e3a983334f46188c291832087c60f4c319862089410b8c3e986330c46314d3d9a6a08a410e82231a7934d66df8d35044235ba6dfc227043236fa538ca091dc64eec53881911aba282497b83cf03b64bec32b80d908760712538d3b525da29c497d53bd8992130c6d24eaf898a132c2688eaea7774ed462e53b989f2083a9dbce3b085a33c29daca0925e530c610d8c30a723086c8304885805a2212504ca090aae069273ad391085a108c73a53919cd2109473153418846367a913c58318ad470e2d085c6941328240d24f3580824d5a504c5cd1aba136c2698a092721370679a8c551b82306a79ad1c31e6a34ca8e1c227043236da70dcc55044a306a673c6ef0df60f5a504c4a90afa3dfc327909f079e28240ed843326564d0422c92271c36339c9d98979276a089c6a88d471a96470c6a753b598a6312462691c318a14ece9d98fbe99cf339c6768ce3238633aa9d9c425085a380a9c8c4d309b612a49c85089802642226e0c227043630ba445c88b14f534de2cf85c6986734dc6348c21043630ca69bcdc11aee088469b4dc18432089c6e053b19af633242128d82a753379c6d58c451a8608649d453af9b56311410c8d42a75b14144e04e2b86020cda504d307213e195c07f923101b2282270dce1b1c0e38c48e18e2a98c317346304dbd8cae193c3298fd9147534e632786490c5a0694630c5cb1f9125764b188c7069a257261dcc611a7230ec6124d39843a088c69c4c619b7a35ac10c8c60a75715d47bd8a569877085c61d53a9809a4e929d3c27526714e962658f5f80563d7c0f653a3806e10b444253a1809e01346d8501984c640629cfc5b5265d303601a8c0ca6a7132c0f6526589923aca827c02d248a413c9045221a6a624226e1c04f009a370a6aed2211aba40a2910c6491aba193c91085770afa49941358a710c6202ec7bf8397010a4d023cfc34d0f3d49960429264a6eb35341318ca6a43f160c90f5341a13e4dd2932d22101b24994910857d0aee357407d909f25da3dfc62e864f0906117c20881a5190948860429340908f211c910539d8652229a9cdc0bb04d54e2e87a8866a6833574259938b14124d0478d538b89664e2c2e685cb1e154e2e6ae913ea6cb19ac8eb535394aa0d5c4e4531f88ce2a8a942d0f5250a21ba98dc125038e212618b92d0907f20fc4245221a6a64c6a526c34d06c626ea225c65702a2112c87249c18cd24e2c1bd48ff86ae2942445c9c111b20d2c47f483f865220fa3d3d221149a0ca444547a59a4a108468a477f8f4a1dfc3d485850f4d4ab63278653263d35762938d5d0ae603643278649255a076c04280f7269a02dc058855d095a1734269862f047606640fe936500454e56336837aa6d7134414152ada55a40aa444c31106522222956c26925590b9e2ee82e6a55b3574293857d1efe15cc2ae85cd09b6134c04286490c9e427c95683cea44f385c7008e1f2386388286ec105163d162633685889abb35742c6808501f642a491383ce8eef1ddc675500fa01e40126aec52721ba35742ae8fa50176035407d936b04b535760ed84b30cae193c3248a090b9a357406d862f016206440cc80ff038a176408a82e0a68f044409d50dd89661924293864f0ca64e548248085268e4c1c07d9341016615fc06d90fb21ba172c1d9862f07e2454c220539984d203ea9a3c527010a4d042bf80fb268e0ecc9cbd0a9079d4e56293855d09a6021411d824101f60cb486f933c9f1319ac7c4508b838e422a808c1d90cde40424dfc9bf11fa0d2c46b53938cda161a4e0c363069a27024dfc363069a26fa8cdc6690bba48848cd5391a5460f3a7c3c32d1f0d4c2619681511f0d)) (q (ReplayFast.packedGroup 6 0x111c04483d317b13d162108f44800303a4248848d27aa10849e193c508061c3438786770de23e5c00083a927bb2d5c2198b5aa78703a425e8491091a4f749e1839ea7ab03a425e93d49e8b0e847a2840b891e167c20553dd80724f6e5c584d316c54f56248848d08064d141cd43a3891e10842cf93d50745456e01c84ab095212f49ed8b1304c64f748ca915722b6109c2168bcb179e2e8459b53dd85520b4459b811324714f6e247848d27ae0e8c37786f50df61c949e88bcb22a62f3c9ecc60f08ed4f5e213842d179e3cd459b53d59e8a102a9dfc0eb277d4f4e047809507e54f46248848f0a4a0f429e7c0710d0e1c5a8aac49122a948461129210a79b022c1e953cb8226008a9e4c04f07514f1e35f8f4ca78b12442468b2d27874d14201535d892212349ae45a38b460a1a9e0c41b22ad4efe0138070875b19ac1d653bd8c22131c2a0503b8a9a40ea9ddc52d0ac146e604f91b8972b004c5ca53b59dce084a06ec01701ba084479445c38b7a170a2d8c5b10b5a19629d9c5df0cb216c42204d7b883a35ea9d4c4271b3b10846ce5377955628742df8aa8a6cb037412c535d965a4d14200535589ea08429a2c7110de54d062d385a50cb13c061b28f00a65f04d409b8fda9ecf07541a58f0081a7034c7b353218aaa1652976c66f03ae42740ab51f78a9e4d527bacf752729126633584988c7b0ebc86d458b8c7a162a24cc1d707fe1262836c329200902ae24e906d01550f162b8867103b60f12391c0a10bad01de20b845e80eb01dc000807488fb10ac79e872308f91d4e18d91f68aef15dc3a98225043e34ca975cde31bce183c6f44ed98836109c76c52e780463f6c02b827aa5c7402c0774f31806a07b4095cf3102553be60ea89c0940b3804710842919d126f677c8a05134a0d244de4a0586ba0d2c5024ef9938e3be450852d3a442381471a842d19d94ad62148e028aef37942bb8d42a5633814714842319d94a5e0db81bd017649649b6813722014a06294855aa4e7193c3228592a4d3193c32281330b25499628885171f01403e0ec900e8a33193c32285968267144c28c8f80825b134421181072245001609980050259487e26984af0a3d391e08381051c8d48260be818119c1465e26d855889670e4c25950f1813e45f4878802291eb23d49ae519384ea2572549c66b0cc22a4a79bc4cf1e6d3f662988fd8a01b13449de4f3583323cd27f4c53924c92a2e3328a8a9b7f17e49a24d5d8bc24b8a69fc317256934ee2f392e6933f18244cf4bf9805648225a1c4cb232529ae30193208f1f17f496947878bce465a2d9c4fd252d052e0a585b280d3009c034477da6ca4ac23a9cdb7042e354a2bbc21b1b5513de1928327116912ce27b84ba889734fc225877d14f9112e193832b112906960d2844b010201ec6ae8653096615dc39f875305fe43cc04993048aef12cc0d283cd0792112c53544b3834a12cc1e683c3089601ec6ae84f9277215dc2be878f0b9a172c25d83950ea61e1a3c7c64f0c9212cc31647878b2a379c6ef8de51bb6487c6ee44b389660694225807b1aba194c3c391970e7e35740d284b300f61e1c22580810f1e155c1d2855525ee29ae1548b428967112c3c782e305be04442aa81a5010204ec8128fa5096644023c7c1a5089602046ae82a90f1e15cc2c6855112ba29ac1d28b430ea63182535c78f0aa215bc0d285270896020432983c326160b7c1718111215a04ec0cc930508811e3e2938a6b0f1d2d0e6f28d431b5634ec6ec478f834a0f0c3c7808108964c1432984410c9e192497984ab0c5e2bfc171478f88964c2c171819926551df619288aa889735740d2877d0ae625743278653089615547e0826b0f1e024c0dd8dbe8897112c3be81a50f170f342ca444b834a35743be857312ba194c3c5844a937f3cac4e2444b8c9e19243178461034a35743be858d0ae625742b783030ca60cdc95c844b248e4c141808b4305aa49645fc8f6b137e3cac3d14fbfa29e09aa792c9cf13a60fe44ea4cd999b2230a531ca7b14c60d3448c4d3b8436222a66cc95b069a257a526c9c5149a234a3c3c64f0c921e1c7dd477d99b235740d2895d0efa193c32486530f1618b266cc64f0c921df46ae83371e4a18b2668cd4d22ae380261ec4d30ab92bfe7de847f26ad29ae2e6855c92bb015c9dc48c78c9e194c22081bb08b51c8e39186f29117134457f479f94ea0d8c48947879e4a4ee23bfc77f268233623bfc421085a33423becd5d0ca61e1c3c5877c8b93133401b842d1fd217223bbd3b30eee3efa3bec787034a112c9829247079a14e41818d5d0c9e19242b28653066e4ae418082d5051e4964317884708c21df425993250aae3c2c4638f6b205e4cfc7958917069a34ec535477d908e0a3c32992b90a7235742b2857b0afa222c9bb877d0efe3dac795879f1879222e2be8653257214e42b288c71ed626fc4458f2b24da25727b5cf6b1bed1e1e0d2844b260a491c1e1808100f6357432786490ca63eec9dc82ed04f23c940ed900c8efb1df46208786a01b0b849ab900ca4434884679842719c5488621584291c1540be6a68e23043636d27b5cd45043636b2225cd5d034a03cc07a807b07863dac19b81510ca60cdc3c5864f0c920c04147844b0c5d3dae01d86570c9e19247dd84f90a924ee417681c51e4a0b840c692ea9e4b) (q (ReplayFast.packedGroup 6 0x1244247870d0e1e19dc37d86f122aa0e7c3938f3d073600940018033084e10841e9847b0aba12942768f8d012a3dfc1e280c289db2c4c1e18ade894b2c545eb8bd51e6a2ce223dc52b17aa10cc5e54477972613040008491091e12342b0855f0a4214ac2c084010e1a1c3c33b86fb0de245541e8839b179610842198bd4880f1244247848d075e2b0a142c4af0ab909be0cc80c6800300045c9826f094a2d3425e828508ee11ec2c184ed044e101c5fc8f4d1eb20b4412e8bb124860664599440788ee160c2768285008612f4248848d0d6a1af435c86b70cee1c6438a874f0cf24554203850f0a1203a424f850707762f2a283c4a9097a02548a980c304ba15049de85bd08162eca23dc47b170d13b6248848d27a21004387870888f7160c248848f091a183c200870d0e261c3c38a86fb0e4a1d343a393d108f614fc24e8179093e09747889243044e2d62252c00107922ba223cc3bb15e511de26d8b8e8747006409d4389822204fa1a0c3c907762bf45e9802b044e4a4a142c4db050a160c5c7428589b612f4248848d08021c3433b9155050a0eec5e9428589221234200870d0cee4554142828306810a165818285059a2c321a0c3bb16ad0a161e48adf0056089c9a986b50cee45541dd8b1285071244246858304c6100438b870f0e2a1afc3a687471e8e150c24e849f0b7e141a137c00109ae2e2a0fcc48d13a507de1308f92811b0974062400180022dca002d20d22a900065c98001000a02320d8c6ef0de219dc387915502162f940d5c43317a5042e248848d0b061002046c4bd02161bbc33b91550119042e596839b084e2d72046cb77097a10cc08593a9011a2d6a085c0391e8a2e0a044c2d117f100160008b93097a001404480331e8a0e7c377867722aa4f72044cb93097a0224210808d88161c7437a839a811300040028b03095212f4248848f16b6454c5ac843316ae455437f86770e161bbc1e98003073d01ae1e18af6801b45541cd842108f1001600085011726137c0028461278a4d740748581001a12f401c839f0df21afc29c863b034e06c431c848d04ba155c7a6919501da0b3434a873b0c362ad2006c55f001a0314583400d891e123423f8aac800b12f401c8f45073e1bbc37c86770df61afc8aa91f3000a2dec248848f17662ebc22383af15310016248848f279900065c984ab095200045c584d304de1bbc37c81f90df61afc0028afd15ca4f4401c83a315ea2bdc22391531f7a2b7c8e58ae0800b1bc438786ef0df612a425e8491091a00b47a28b8f27a2100c20080eb000a2c0c5ad915316b1001607486ef0df64f4425e802d1e8a12ac254800500d60a0c445825d05a2003458c8693160100360858b3922a62cea002c02d0df21afc7ab84610d4e12f431f81ab034e18e400682d1092e2d4c445853d00da17243588004801b1bbc33b8491075203a437d93d1097a00b47a286f90d7e1a1c255800d0112441c0398215043202342d0858708ee097434b810b81261282046c6d90cee12441d486bf1eae077c3648389097a190431f863b035606bc04682bb232a14ec1a084a5050a13b436981f6811b19dc24883a90d7e1bec9e884bd1e8a0e2423b81df0c8218fc0d581af036214ec04684a50cea042c350408983be1bec9e8802d1e8a0e240d581a7035e06c4036888b058e0aec04686750cfa1aa2006c0e9034e06bc355800d00da222c1638156801b19dc24883a903be1bec9e884bd005a3d1435f8687071212ac320863f035606bc8838073042a086439b847704ba14ec25285a10d120034044858709421a5e58c869397422c522c3cb3716622cbc7c58b268943066405f4477897a3d148ca869b055211dc23ccb1908662c4a23bc1990279001621682d100090a162d082bb050909be25e872715fa2b94116c0391f2d07e637a8725045a2bf457c842703f108b63778677097a12440168f45045a109c5ee843327922f3a116c6f50e4a2e3c0fc8b8683131244247848d088e2f6439386ef0de21bec38793d107a6100c2008bed011603a42c08b1d04d2031423f855e80032e4c5c58479095612f4248800100920164116839b0dde1bd433b86fb0e321c941d493d1081607e45e68bcb179e2e840c4422d8002016402484790922109c2168421045a1bbc33b83a916ae456c5e6422d965a3e5c5ae8b2516b600cc79a8b02800311e4000826f0dde3e5c012822c84df00040c4803d045b146c043418983122d320fcc48f091a4f620c4c479278a4d7401c8b2d0df21afc7ab86f50e4a1ce435386c100ce12f4320848f0356069c0d8848d0b0e03b434b86930d2a1b0c3678f850d5e09bc34d853d0eb2222c595842d0b9211dc2e381890942168409880051a7e002c19581f904591d661688b2a8d372cb437c86bf092e2caa2c3d1cb165511e603384bd0c82069c0d8863927b600e47a293c5165a4d7437786f90df61afc33b847909a62f945db8bd1168a125c2c387590d3603b412f8bb897a312b4248848f007a044c011808907a6027c5ed4bb78922012402c83a917a511e69ed8b2d0dde19dc37c86bf00ce12445db8b4108f2012402c83a917a111e625e80391e8a2f8401e8b2d0dea1c9437786fb091e12349e18be7084e11e40bc9356976f19040d381b10c72125c2c387590d3603b412f8bb6a78712b42558491091e00f40898fbd0046) (ReplayFast.packedGroup 6 0xebc0d888b7273e0a0a23bc3c5000216e431f848f034e18e424685eb0eda1bac1bd8a8888a7003400085a9089b1924323843f875e06c60c483f4801b00340d843ed868212ec1ec845c8317169c2d48f0482eb05d4304834682030c6c0c5400d801a04041e2c48f091a2b52080c48d0c7206bc0d3848f0c7e000408080df01c600341d783c501b620ec00085b90c7e123c0d381af0c72123445b83ed1492466c54443ed8b7243942d4939f0baa3cfc181832d253a01b44c343c58f8216e426e84d5079e019c45b929d062e0c8c181832b149228bc4c385e7010643ca006c10107da113421a83ed0202113400683ef07b20e542f185e70c9a070c000934101b606f422d8941097600042dc863f034e06bc31c848d09ba13542c883cf21aa019c52083c5114d0036326843f001911360e181c10cb20ebc220845107dd0fb6329810103820fb42208413000216a41cb80e301be036c2b885750af2000431f81a7035e18e424690d5070716e445384bb0046137426a83cf00ce020c94e832b12e1040600085b90c7e18ec0d381af0c7212341dc8383075e0fc460883f5072a0f641ed8653114e2acc08085a90976137426a83cf00ce4a74181832b062e0c8c4b88a411442020c9a841018ca60e5487288c708822904230844d036a158c18b92d10bd604840928765122e1cec7838ab50c2e040405e819a87d706d40cd43c5862e4a721c1d01507d600042dc863f091e069c0d78639091a0e541d7838315aa22dc1fa939f1e16137426a83cf00ce0f1494e440789aa173a1dcc57907720fd21f5c0010b7218fc24781a70c7212342d48383875e22dc56a8c1121ca2b4c52483170bd61db43759395151107e61ca84d903f107d60b78022801b06f41f5845e8007421c1c1400180061244247848d001a000456181f508660fbc2b88ad3116e2b542008a8883eb0034248848f091a0004561840703570fbc1f88653031307042204001801a000c5c981ab000207d41f783f10c9e06f422f4001835600340c483ef03560e5c00084768313114c0018b9307820eec1e18bc515f61334213818917cd12962fe845e88f70fbc1f8864f216d06ae2298b93092212340d58ac70b7a2b12205c175208506ae001800d08a61234248878f123e123424888af024a2b140d5840a88a700340008491091e123455f8ac90f7e0ebc22992db08ef1044785445387de0fcc21983b9037a117c1a0c6010c0a12ea006c00d00062e4c246834117ce114c5e284271549114e006800306822f9c0008b93091a2a941d2842b008a2d021a0c3c700020e54246800d17262dcc1a0847b0922123454d848f155a0f6c006839500022e4c219841308a610445528f0b08ee109c1fa8b3d15ba2c6c0db80db1f2a429c57c43418922123454d848f155a1294219841308222a941a08477084e010459e44a5891a11ee5528421084e2f7223cc4cf083a184c1668d3688ef10b42158bc0881718fc0d381af0c722f7a200c63f034e18e419485ef233e4e521e9c0db07e907d61dd83c307822bec5e28be1005a13347a2400d83ea00321e8c09d07c50f161818283862e3cfc52441f582160f6c5c9800100060a0c0fa8447036210b42108b3b17c20f1458c839505d20f4c1d783cd07a10f4e2468f95079a2bda1e2c1990082122c06080db075e04f40d283f48753004499441f582160f145c980010006111c0fa83d305060e541ed83a887a740241e38be1084a2d021d4c3af000600045c98491178a2efc5dd83cd084a2bbc59a804f07521c1434382e9088207042b183f500824bdc5888215277d0f4693c8440878b00040858447075e30440e084410bbe178c4ab41f5888e07d2174c4f10bbe12ea0fac491091a2afc00180011726069c0d78639159e0ebc45890e521b629144fd8757254a0c5c0f981f50ed61d8c35686cd02ae056c17482bd078a3b8c1e38b61163a133c0758f5e878b2efc5dd840b0e023d92141c00d07b2042a0d5c3291501042e248848d15350036247848d15590016338862c800700145c98003001a2dca002c3bb1726000c00684c10002042c5dd800505062d5a085c0030b06124424691550dfe1c442004005a0124474771800480d7010c04a80c0801b1304085870d0e1e19dc37891551f2e1c9c01984ed07361084393800d086601aa006c42127ae2f32001c003035600321a0cf0b07de0fd404a80e3004507e629584ba835700045c990a923be44741dd81ab000b2c0456f8b131606001404441ab8776000488e8491091a06ac5728b5701d6455420187110dfd06ae8ef8001223a0e9401283bb03562e4c248848d05a207e48aa8479011203ac35e8715080507e638286bf17f22ba20d5cae1164a2cdc11380eb2525003600180011dc644745b18341164203ac57e4003972613045b98003001a00cc7a2839f17ca1bbc33b9155035500365b980031726130400684211e8a102c016871b15fa1bf48aa83c317a500365908be5001a2fa40d8842d1e6a2d120d8c48d15490036260842703620e6a001c003001a00e45a6400d97261304248848d073e1bbc37886770e1e45542018269160e2ddc07583c315d1000e0008b93092212340fc84770006100c20080e90b02157497985210a560f14062800d0146429448843c5891e12343c78aac801b1304248848f162a0f4438486fb0dfa1bbc00640038982))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc3c987ae895b177425292ee86ef1ebc3d986750f721e5433584b9095a173c3db8393072a0e5c2378ec307d206ac1bb46758ef612021bbc7bd0f7619d41bb87828cd712e425685cf0f6e0e441ca866b0f263a72335c01f072a0e5c39484b9095a173c1ca8795072e3b1c20d84810cd50dde2ee83768f2b1edc3c9c5bd0f711dee00f8395072e1ca6205879c8cd70e441ca83971d363b142108ec88bef17fc7e045f58bba0c442f544a586221e8a248c64d0c5d123619393ac82bf06942cb401f8f6e007c3d787b302be1e8a1bbc3172369057e2fa81d91625007e3dc849106ee2ccc23084a502be1edc246801f06ee491c252449186ee0e5c7838788803f0ddc1cb8f070f12007c1bb8015072e3c1c0608b3308c21edc3d787b30ef6199c60987350dd61e8c1a68f67206a1e4c3da855504d5123e0e89394830f19a41948186891b1e8c0508669069a2c3a1bbc7b1091a1ecc3d1866b0bee123c33883770f6e0e4c1cb90e50f2e1774188849124ea15541a587928cd7118c3d744918cce3f5c39687290ece190c95f85651671123633583770f6e0e4c1cb84910f5e1ecc3da87950f621dec24684630bee2d647cc4491966e1eb4248866b06ee1edc1c983970f5e1ecc3da87950f62118c1fc85f7255e2d66872872923de1e5a5abcf150a152d560d287be8f57076c05d87aa96a70c7c1958a248e3b036438e4799864e4b0a33ac393072e43943cc401b8042006c00f80150ce92d3e3338393072e17ac2ee879a969b0ca43d145898ace162258bcd4326d6376230cc25f22ad17ce2f986630c312c2601c84d117e22c22383c4d122851a7e1f48a090e0e46a21cdd1e30735077e0ef84cb0a4a1a7c0f74b15962e2c525a2c02b099645ec0f54b4189921c9a595c4d103d51e562b485670f2a2cac3d64b3d9f1e01ca59dc64d0c592ce628085928f3743943cd4b3787260e5452b44a5872a0e5c25247c983ae03ba3e3c2f504211f1633384928cd71f143e3866b0f911f1633286670f892cd661587910c2a30ca599c395072e4712598c5671f112cbe14582de965715f41c9839501ca0fda593c1bb036a0672592c57107dd2c86842904b1ee12c760728ee4878b13341e24b1b82ca04d40ce4b199a56394c15e8edc9187230c4b84b1786ce1c4a58ac713268644ea23ac475122d2c4e1a78f42962339bc6cd82bf1d1d2c3632c845115f52c1e31386210cb12c0e26c8adc96034d142024afd9a0a39942118e7095f716c420c4af9833605a48c148c391864b0c4bb495185160ce2184c31b0612254257bc5270a52196257ac147062e438a579c46f12ed1f6696187d895df4cec9704aed894e2bb2574c4d122252b962b9891e95c309cc839875495bf172c8b64add8a5a12ea569c2f7254d2b2626c8ac78b5200324f4c2db0671277683a81db038a03f40588f08917b24d449888bd258624ea402c80513ba27a24c4c4a9169d25f64be83fb13112b1609a82e0958716a420c4a999d5e40346c084bf1afd2a468628f1c95130db452d4a8184ae094c524c535068d28be16d813c941300cc1cf483b8a5a20ea4fed22505b927ee01b839e937700cc4c3c4c309d2495a48fc6710b31231e09a80c09177136491248b7812609aa457c6470ca6166241dc75504aa025c13d47d589a2461a3e0c62926d11efe06c827a8f0314b41349222862b0c544fe47458e8a355412f8cac8ecb179c965475f888e4e7a3acc3af07a51d365aa86bc8e6f111c20c47258e4a0ae41658e448e4b34441598cfa8e3b07ec13d471ba6fe3cfa38bc227253d1c568a7819a8e2744ac9a1938311ed09fe13f8e3c8e2316bc153470d895615622c4c3fd0b110cf60b0833c8e1705442f38f3f060207ec19c45c58b3e041c2e24709899e471a382ca3911751c062758071240a07822f7c03d2795162e33286e50dce1d9c39e858b0bdd1bfe45386fda3ba228236cc5e105fe0c0414783388da7180c97846b18ba637ea354c2bd1aad0d563c68fab0b310cfe1aa833e8d4f094c04b93368d430c9c8024217842e0864622469b985e36aa34bc5690cd612641ff91d68d2b341c2118e668d2739d4681468da6ee170c96e4689a73e439233ec2d5067119d63c080228c83190498688aa8c830c74194887c82b305642d1c1d12139042608485a28c7f042458b85a28c77194c4ae82fe8c7318e44ec834f137518e61b2834b14cd186e9cf911b05bd185e942938a8c0b130c50440a5806207bc34680a48c03134c2c385588bbf0c9c82345c991760c945484587895e12a428f4541938a275c1948868805f00bc0bd80ac8a77132c8bd8b428a0f0d6c52844ed9e2e48e223bc1d103aa1f52229d1f70c5911369048c8b02fe327a200c913155611cc55243c5884249343af8d36870713141138f4d20be142a19fc30b04fe17742fa928d0d9a1b5419f428389323dcc9ca41f5a1ae05a47d4819d00820e220d8c3810af619620d7c1db0176067a0d3cfc90b3105ce94b8fa4821705cc0fa40018002042a006c6710b9d0006000800d0362114c32486470b72069c24687b315660a0c21983ef07b206bc2e785d50ce229e455888a7233610045208505261225c20d7c00d0c921234141843307ea038c0d883ef07b60f64209800115661ecc229863f034e06bc31c84a707050a0e226800c836300341e28477091e123418186490c8e) (ReplayFast.packedGroup 6 0xb141648d9a8e0b28e444687048e4b0b443924f99899e00d48e94f95a1d2379a685d10322f924a61688d0a88ab11544944f93868211727c7c2cb059a33ca7c6cf811f0f375c1658cde9f030afc1568dcc9eeb05b40114a43861e0ca452141498292047a7b9c36314313dbe9448f7320d93d9e26d8adc9de3134495443df837a0f7c778857507e934b608e85b523450a1e2168035042e1bd439c86ef0d9204142d08d2d1cca452c1434f5d844e1f52764cec90e8d34b626892149a4f10b43ea4d17857a4872689c01d027d166e01e859a8f4b1e9468b8d27084e344a68bc41b083a345a3d2c7a51a593d162ff862e9e5f03946084af58cce4a947978af497630cb45d84f4384ea4d3a5acc4d316b24a0270dc4cb03d1213e183884e9a6334c470d400383960d340018fca9e670c9c7954f0b87d2013c9e784048b5b12c42d6830126c2408a1eac49f07a93c267a491f09dcb484c87c4edd80ae08cc8104a9f953e20b41fd8ab2814b05ec12f80a492f70ffc4bd4a2f833228ba67dc59f19f53b2601c86f721f13b1e35b867916cd3b16255851e9d5f00ac8304e9d81d61f0a585c02b16151f5e3eb83270fa1082610480229d37302c1804e7585ca0cd2738c26326d5214611891cc860b214418288549ccf00f409c4c7f85aa47521cec037026231fc1ce4e65899e0aec8e14e55859a09840f486bb0d721ce43a78acd8b8e128c7c94abf959a2afa397c03527211a6639786990f91394e0e888a68c83190453e889506462832722ca7708ca29fa4b7c97708ca25ba71ecaaf155a2ad42348aa4955f38f42378463155d38f655584651545229690d88a4922b119c55a8aad08da245a233c467123a119448a446788ce11cc5574d819b0211c498f4d81922a118c4894d63896a12ac2ae4d3989b61572692c00f1651033e06790628f8b07443da8813028e07c42808d630f892ea63389096843f2ea410f4a178022285a566c3fb07fa2b3268ac03b214534467fc9111041d340e3388555176e165a5abd12704522d5a2e2c2c902aa171267dc4d1007210848824cb189aa3cca642c765066531866e88e2705763532619ccf319ba0aec661406180c23952617c09f0a6e095a615c34b20212fc6071802297db02dc92c4be997b6092c8d084ba97cf02f405a856297cb0ff493b4be1812648625efc4d50b520b6c2ea4bdd8072088c8b38706881f041c207450f89ea13cc03280228a1b17f4316409181224cca24dc50f0936143200ac01521e12b7600a8adc93bb00544ee4b03802a2c0a5edc01523ed2f6600a90c697af00549c745ef802a17ba229c01508a50fb600a83ec868300541a042e9802a0ba2085c0150215069e00a81a697ab00549734bd3802a49a25e8c01520e904ce00a8132979f00549974bcd802a41125e5c01524c92f1600a903a978300546304bbf802a34e25ddc0151f0d2ee600a9308976f00549b94bb3802a41ea0b3c01502cd2ec600a9350975f005478540f9802a03e25c9c01521f52e3e00a910e971700548804b87802a44325c1c01521e52dfe00a8f6e96f700546424b77802a41f25b9c015214d2d8e00a903896c300547f24b5f802a3f825aec0151f9128ee00a8a3a96b700547db4635802a18d25acc0151f412d3e00a8f80969b00547844563802a158a2ecc0150bb1008e00a80228977005425d46a98d5235022c5c5050b152cf6387840496731d9419b421f85022d7c10f8b50966f193c2cc4929837e19620e6c1cd125117ce1b385f287270c9c1c94b0988362c2234fc4c90d3d0a0e0ec8282949f024c5274b2b80722caa599d23316951c2601887088c0b13443024b13898a484223bc1d908ed01de0b78076952719bc549400180022dfa587c0151fb524a633090a086170c2c94748c5a7560f4a080c1d10201212619492908feb15e497245858ace16123e2c3290fe91da62f087688f87089c7ae4779838e1de23dec34927051eee27c8fee8f7305949b647b781c64dba3dac30f2229087633492be803f007c6998d43043a306a3d9c0db07e506be23f81ae8f634a2418b879b0e5909fe1a4830504fd1ebe1e18dec8f3b19a43ce47ad8a3a08ea3d1c219188d16260ea85888be711b42f943938a0a0e4a3d0c125024e23920b9c01502e51e7684d879b8bba051c35586cf0ece055c69f85eb024243f23cbc92915651e5627a82331f691e4e1a3853524010e4e0ec83f90ace0e4a3c4c199012a40ca3c1c49f240d1dee26884c31aa504ae1688497006a04aa394c3ff0ffd1a6e0db81bd033919d61b0891c8cd73bb46fd44b9889a3f52256ccb11d1605f468541c9839a072c0e4881e872f117c22c85fd09150e564bf88c512c24b0c4c243938cda3e6a1c8c4d30ab10dde0e88f75245d085e26683a0804319bc807401f842e1a6a00dc36712cd00563db801b169a00543c487af003e0ddc86b827d00361ecc3db8391072a12e40108393072e43941514395803e0ddc2ff92ff0f2d0e460e986670bba051c98e401f803e1e7200ac01f0f3a008400d801502f204ec3d981d30f6e199c1c88393072a0e5c20587af090604942388d251a2a108487288490f2d12960168b3c86ef1ecc1bb8393072e43921bbc7b706ee1ebc252846f0f8a1cb43b384ad0f2d129633587b706ee1ebc1cb8395003e1e8420587c308c61f143968767169e0e4c252879a8cd7)) (q (ReplayFast.packedGroup 6 0xc4c51e4b5394ea40445524aad83e6034a235cd81155a2a942358916932334c487b489d96a621ec18c8321113921ee43d8a248b870b1c512887b1322170c8c4487b86560c9c43d4417882e050a1cdc605073542de2b9895c961337646ee8de31b9637845848d42937732746f28dd90aee26ec6d5421b9b5637946a1821b1bb1230e461895e872b2aac1ca8a7512262aa43cc8aa4a01f2eb42c0873f1f6a0cdc6f28c9d1bb637642bb8dab09d6403a785cf5f1a8d3c261be81c49daf3e446244315a1be4d52183c30706290f2e1e58594985319c42c8864f185130e60148bb492a307cc3da468b85fe2544180421b807213a410d40a78d16029a10dc21b20712c06262802b160130d65a68336976b08845da4b3d894e12c42e74b01844e49c22e2c0290b890f2e1e083cb1c2649241e383cb1aaa38942c080e91c122cb4378870f080a0fa478e8e1c87970f0458083cb2622010c59e809318712c069248f1d160235342c080e9186a0f3460d4db39dae0422580cb3d16024c4404983cb2622010c61cc51104ba2eb461b80c69603492478e826112060f342c080e9160237b46f790b71bd530de9338d10960331346258b0118912cf61e38b3d12060f3460d83c104ba3f34617858101d230d66a38d49216e352a59ec903167a0f047e6825d185e1604074802b186a243c10c8dfd1e1637fa61acdaf1b6242dc6d94b3d92060f341e08fcd04ba30bc2c080e9167a31246268c4b00723c247cb4b3d986a30dc61c8039167a3e5a580c3e916022cb2487c04d043223aa481cd4d1be2098471248f7a422240c47b8359121d495e5108f2b141949362d08d9aa16f0fa485b456b92be25c44b5856b127d48ce29a86589b8f371c44c521d9bae350c1308de6909f0dfc4274991929e21841918990909f05449538f3e862b213c51283270629486e42b897112ea3dbc4af52199a8a37dc1138c46a42b05442f3828b06012f5604d825904ae05b42b98bd492070d2c1b28902a42738c46f185e91c6918e612e863914a20d6453f521186c60dbc1ab8a5aa25f080c9024bada05640a485480850a3a0f3c11d8433166e427c5d69029239a40ac3c090d9068e07ec9338ae51c820a4c77f82d70eee421a5d6c51d010a03a42c0821524220eec10a808520561474814858101d248448e68bad0ae21d62830cce105a237ea5d6cdeb0476351410a8bad1bde10cc830888b1be60cb41768dcd1dda2c246fd912f1be948466a28df7188e37b4262802b24e1473604293149fcb427c0f8828103b6499c8e64ae195c23f927b9c36f1ee548269a085af05c10da61ae836906d6243a903cdd7193a097c6a152058a9615445a791c48e8b1d146a28c9f04c637e28fbcd4323e7222c6ec415f8ce2057a8bbc671034a16628b7c6710aa2069a7f4c4c3097e3822691c0371985307e552837514e928d62658c1e911345dc51a8889112928d651a916e986303d47f4488d986222341638d22a3df134c2b051dd83823c8413d50cda19a3ca28ebd1cd046d474e04d8258a06301ec8184fe981e63c5c2ec4da9899a13447f48da8a39b13d49da455d95ee1572048c041012104b60aa812ca1f709d411b4f6d8bce2ec24c4cf6d21f5164e33885928ab713644c4855aa3974cec0634b378c8a2cda5bacb750545471e5e181b725be12bc9da4f31898a3cc28e2d15b0cb1431e00b90c6a387076c07e51b58702196413d915b09f6084264acc950faa32da4acc30f12b146a67d98210a33f17bc220519b88720f3a8c3c4290f4945ee3d2842d1d5914a629490fb8c0612ea863c00f218d178e83385e3097520d623988e4903b43ec54a47e58fca207441a92c3107144ae1fd8a72946f28dc8958a8c8fa3074c3e8516788ce49d2418c83107f220d2521c341262d28d6521831714690f9686d83e4a2b717942f084baa2ab042c22e51538a6619628a5c07f018d450e00e8754a277026c3aa512b862e226288dc36f113d44560dc81c301fd444e04b80e6a22304d45c5510f88760f3a886c433079d4416049879304a544063388bcb0c5943ee51e8317113d1f1e27d87c6a1f319c45df8592873b10a41ce50f383e20a042d782f915ee12ea878c43321d30e5c24150c780322f5285bc4c916021c9a858c1b70339429602180932149429e0cb8191038942868508adca14b030c93380c6a10f421c1b28363124942862b9909f20ca1e0284ec52d1a71426e9598a14a12f036405b85632131421e543836f120d1dbe1188c0a817f024c3b780be95c315cc049803b17aa0e043c08ae102da2d3408a8795068e19142cc4c31911a333a464cc3106712306460836306ca2322842c82d104e16f4417507d8aba2b942b0476f81261dbc0c9805f16fd41ee26c9318a0eb10b416887d4967b1bc41f48b3ca0e70a7425d492992523a3a831c62326814186445904b85520cca823c04324c541161e083eea08708ec4b9503b845e408a81cc4c324ad403e26190b1141140361769162976b01342748bb4a013180c1a34fe58076015c9008093095e3f941294fefa676030a7f2c023042605b414b87929fc3044401147258c1e18546fd46a98e4a1aa27edcfdb193212fc64b4fdb898a132c6604fd5969e18aa7e5c2c50592355a7e4c2c51a99094614b825100453ede9ba8e249f433534653825f1be13e6e1a084569473191c3298596911b) (ReplayFast.packedGroup 6 0x4bd44ef48bd8aa219c45af8b4f20cd16ee2dd8fcd01a60f2c45e861703f6369245ec5bb1f9a034c1e588bd03f624ca45ec5bb12763f343ca85bb01a60f2c28e9267117924ee2dd8fcd01b20e0406983cb0b2a480c8b88f67127607ec1028ae1117924ee2dd8fcd03e624ec1e780851f6924ee1e182411e05236e5ae86588b7727b40f992f50b2a16ec46d80fb22e2344246dc5950b7645c481145bb83e64bf406983cb1262213449d893913de0f2c0f980d312620ca40e888af0b0203a46d5837b1bca1b94355876711b60bfc2dd892c91b7051483b93068b770ca40e881470bea056c0ab85bb187120f633881f1050244ba2f1c5e30cb107ce46d883d03e608c4117902915ca27ae86c80fa907b07cc19c917702be0cda0f9c8db03e60ce4117902901f60ccc0fd90d883e7236c18183cb158e08bc1968af524ce20f44f58303079607ca57ac8db046208bc07d9029065a458c9cb4ac791b607c4140830301a60f2c19b88bd03b640c456380d915c3499c04089dc958f236c8108ff922e216524f6c51d13bd236e46d851d13d9232e4d588cb13411aa609086a893db27b419c415f86fe06943388511240a057a4f6c3cb01a627b446d851d066d20f641e886c955b008449849ed865a24ca46dc9ed0476277a438c8db25d2273241ec86710e24b0c41e49ed810a277a4f5c9c913d626cc46087c493bf0f2c0698932937f19c431847a39a8a1e8c6d6411f8b52047a460c9ed139121962b9878c84573b9c10740d38456085406988c101f626fc2b9856f1a22034c11588c1260e21944dfc67106fe16642cb85112409230610a822b118206942b9895d079a085419c8576918308ac33890aa90cb15bc2b682150db237043ccc51709751de6872813b158e30fa368c28d06711b0e05880b7004508ae36883cb0456499c361422b8ef228e411585110da24c1c07d80d306fe427c69e8215041e1a2c89447798456145c069822b0b1e0dfc2b085e715ed15ae2b58d448da30f3411546c393ae274c4e289d90f32234a115c22b0b2a03ec6e083cb12a243dc06982ed213e2cdc04983470ea908ae2ca9171045515ae8ab8dea84572cdc2ca80d3042a020411590230a5a2f542b58781042a408c2ca80d3166e02042968bd50ad601ec1bf80d913ba41f42ca84ab09b24c1445785950eaa00743618339217d1b0e040813b187d0d564ef8866862b054499d422b810201ec45780d306fe08ac07a80f324ca05448e5422b842a15dc19c83cb12a222bc0699305248e1a2c18082d524b23dac47a89bf089a234a0f9c9c513b24b0c46940dd9dd6375c7e58ce081a7037410a873f01a60f2c43389ad066e272c28083cb1a86272457a82192495037606982150796219c4d68337139607cc2bb89cd03e2037487688d10da21cc43bc89c881a7034c10a8337079621940f982150a220f3407d93af186e0c520f9c671042a2b941aa857681a70f2c4328aad042a0cdc4f7884701a63f340f883cb06f61b9436181f315c214041e388c104552b861e58d4321ee0f24460ca711bb107ce46d8dd681a707cc5568847079627bc10a833710ca0dec79586e50dc21d9c7c28ae12492034c4604ae1842a3c0c1e0857683e72ab41e589ed03e52ab610a83370796219406e8577132f0f349d740dd83b640c410589970b2a45c40ed80d91f9a03742a290990ea9265e3ca8fe490cb0c94186886483e70f2c43689eb13661ed40f881f31f9a265a4dcc35b137127869a09132936f16cc1e749b586320c9c512499b869a4522465c367119526661928020919b00844f540d381a623344cd89e1155a26da466c3670c2617d446640d3933226d40f980d28b5b4e7c2d6841893db4b5c4f64a3d826a04dc01149ef8cd2198c4f749df90e20d9c41e48db86c20d7c46d49af935e277c6bb822318d1277e1128229184126be72d8d67044e317a4cac42d084a39ea4a8c95113960c944374951864e0cac43340d39332034c4ef48c1932a27144eb89af12a221a23d7d117078613fa2e1c1f1041a10161408fb283bf16841c681de87971ebc1e584050b86230486c45c3880a0f2c2e186711ff64362460c58f09a63f3427a90a08b870f2c2e187af0b1e134c2028511214243622e1c7af080a0f2c5d6825d166e427c29690d924463f3493390a5068e0f3c78184fd1f16480c1458b030b86264446045c39a8a37ac6eb85c31bf51ebe20280f50796097486c8ae11f99101607d84050ce20f2c5de8bad0f5e16342889205201d1ebe92383cb175a0974572916f166e41641a382990f5e28f2202c3cb0a5a09748f78404a01f0cdc51ec73f240d282634583368f5f0a4c3a0c299065d101659b9247010210141e5852d04ba15848b884db078618e41a387411f9a09345bb900e8e830f2c12e852d25be03f40ed8a3c8ad70d1c1268b76880b0f341e584050aa219c42968bad04ba45dc7fd8599034e41642b8919314de3dac14c895310ae1d042b54405879614b412e8561097a136c6f58c9f0b0203a46f88a090de21c3c20283e71e3a37bc1f487ae91db35d463382271d29238e1b488e306ca23b21abc35711c549a61a5836311f1499605880b71b0125be4b78970a42313642e748e186960d8c4704d8186fe2d3401181c502320c0203bc023237a01da51eca3d1a630d8c1b2891c947b29fc1b7890487a3042c1e8431392d2))) (q (q (ReplayFast.packedGroup 6 0x81c61f852d17592f5624592d2850b129c1424bb9977237625e1c20709752ef66ec8a711a852ee61548d43240e29c25d6d3690b962c0a386c4b50e192ca60098fb895eb20ac282882c95c3456c61f82e105160a3c8c184bb0af613fa569ca6514c6141466c48e193aa24cc28289d68cfb3f1450b803d010e2f3433e928a817f2f0c05f40a585960292467c2271d5d171621285c490e32384467436986d221c2470c35d11c12b2613991c68beb19a42fa4ac78bce2ee2544c5ab242d29563338c12888f0b5c65843e3888e12a41f1801d0956106251bc08300fa008a202c1f1080926ee1bf8ad28a77098c29d498399be37646a18d8b1bd11e2e0af8081142e496c0af8081142e1e2c2b993388f1726ec4c1833706720f34457878b02be020450b9057219a0a2c41d49bb93060f343c5815f01023f1485b85990ce2480c8b889ba940f206c8958a7893770cdc19c8b03187d260e1e483cd0b02260c85b844b1375260e3c5815f079a1664338917101020f0c4c1844b240e27be4e987ff138a273c1fd8020930722bc2c0908d18223cbc0e0820f130527b655a8a79069e2982397c4e90e5d26d60cb81911a29057e04083cd02be00ec04380570f16015402c88af13161b6419b85770e7e423491f8dde9317154c5e28b5d09fd07365138a0314420734472415f8102262c1e6833706722cdc181878b0aaa285c03389b523064bfc0af49b581020f3445783c30f1615cc2cc90c7010e00f42a9854d21ca2b2461f82e109fe42b24c5c3c91315265e14782dc931702041e6825d0b02112c4dd8d431bb23f147c38a7090430cac410498385fe1cfc4dd495b9a8e38241318ca092a300ec5948086927325446d2488d804621ee0b6893890272a9454b83fb104d1de629b83d10029144e8a3824b21590a767058d4705a2338a08fc88d1a01034e2d5811e8103256c06982690b2a0a74069895b017202cc5a6808114720c04288851325aa260c84f85191026083c00c85b312a60ce405d8a4f0ef2165a409c513053a0204069895b017202cc4a98339102615cc8688b8f10f612ea239ca7f08e624124a9cb4d05f9216e4a9885a9307256c06982690f15256e07d93110102144c14e80d3260a22bc99082fd067205cc181806702bf1ccc0f98f2b02bd21ee99185b713d20522190c87b06420c744da89748643257c1908a7c90f721ec4a347a7883e461c75440818a26256c06980bb053a1e9c0408d030516112c4f74081853a020406985110a2e260c14c824b0975260e14e87a701020f0438d47a781a6256c14e82ed0102260c3d3828d16c60f049a44983853a0bb417880d3016602e407a80f320623602040c0810b29258e4c18961065221624adc08104d6034a3d3c51306710206069826901010a6e4c889588103034c14e808105161e9c28981730896375c06985550b7502063d380d30aa60a742a6915b0a264c1407d82ff00ae02045d9895b171e081c14d8adc92b7408c12d84b12695256622588c292a7371c192832b1519216e4b1898b0652216a44fcd6b15d239823d3c29d01a60dfc3d3858d0b1e16bc4f647a7853a0bb417780d30aa615348ad85130db22f145ae84ff078603ea289c29d01a640ac05c80b3169a02ec8e6832d0a3a0214814909f115e144c180820304022f145b18415027a0522289c0d30aa615348ad80b301720cb41bf8e410f4e08ec289858d0b1e16bc5e247a781ea03cc03c8d808f2b0c8c5424661863a0c6c45a429d853a147414e866125e9119e3d38a36867f0c3c522429d81a6119c19f829d0f2a3eac05c80b30aaa144496a83cd07822ea4983856d1ec212ec0a580228f2b41fc069446781f60f3419fc0d326420a7639f829d113e3f343ca909f01a6090c19f87811e06492478e84f50176198496a848b1f26378c23388f51bad227e39f889f053a3eac3308996913f034c19f80bb12b10cfe19f80fa9027091c06947afa7662f1219fc3cd053b165440980fb01a609ac19f80d304922cdc9238347115e034c2a9824300f60204011829d178a2d743d7433f81a60cfc1348594867f03ec44f8307067e165222ec01123050cfe44f80d30cc20cfc2a983c3166e491c9248f1d12b2122c2bb845d1f6a12c415085d1056228345108b1522cd0cfe44f80d30cc2409488b8577128e25dc4a9895b067e25d244fc89f0b2927be6eb85bb91ea4d642dd489f81f6227c06985530cc20f0c03d88af166e4c144ac8577222e3ed47dd82450962467c00682e292b31cfc461489f82e6034a189c313113d21864ac886091fb23f44f78a1306a629524f7d22b06be281a47ec909245623f24f6c51117891cce4538a79156a245c3998aa4800719a400149df8c66143628684829277175c9044661866e19848144939849641cc1a346618cc2204e13480d28f7b1ef454446cd83e649d2330c66101f51ab60e988948cc3021419b409b8136096a2ddca51120a0d6c53f43cb9d5a45ec75287a4843b158c219806483e7100423784711239057e53f8895120a29d43308ff481a7034c1e5893b02be14746d2415f9276147406983cb043a24b4426893903e624c40e8893b0a0216ec0af892b1a8627042e083c715d2376210ec3cb01a6213449c81f31262074449d8501028e0874409876b0ec61ab436681571a7e048413e82b505ba24aa437d2d910de4c344e5493b83e6) (ReplayFast.packedGroup 6 0xe84377867715ea0f9c7f34315862a0dfc1728055005e15dc03d80f501e602ec2cd8339064237946ec8cdf098600dc6eb8b63022e4a8473d8de11b960e8415a8db28aef01542bb83149e1337c41658d4c93bb3fec6614577805e00ec043825d06fe0ce41908dd922ba00bc01d808700ae1c844da8cdf1bc610a42bb8ae91a850c5618a805512a201ec01783211a86379407980f501020dfc01d89dd0b36337c6eb8ceb859628946a18dd911162ef4282909a862b0ce402ac31500aa01ec6758f090e7e00bc07a80f316d63c5c01d86c302753c2619b831599d600bc02a80f301ea01ec01d837f1e2e0c540114ef5806e3fc26d8c56307861102675c02f00aa03cc07a807b055233ac12e8db11b222d8c08b8ef50e7e376473d91571a853bd65b1828d05b936c602a802f19d603cc07a807b066e0dfc5b181171abd33ae02a807b19d600bc01d90ee9abf0f0c8724965810225942af4ceb805e03cc07a803b016233ac6c8802317a2071408a82dc99d70cdc1bf89dc80ab0154017803b010e357c6758d9186fe1cfc5b54d5f80aa00bc01d8087066e0dfc675d15d0e4300ec0c68193214501566af82a912a2097402a863b8e7e2ef202ac02f0076021c02c8ceb1abe2544029805700aa1c8431d83f502be20942258dde9abf33ac4a8815f04ba0cdc0dc802f0076021c02b81dd0eca26d416b92d31cb63e1a675c02f0076021c02b8ceb0f0e1cfc017803b010e015c02c8dab19be37946ed8dd9006e130c1cf91fb0ddd33ae017803b010e014c02a833706fe071402b80590eca43949cf816b22b925464a8802e8f4f1f546a647a59e2e04fa1e5c3cb0f4a10ac3d3431f8bfe48da184c31f061133366668d91057a357a1eec52f07b9317e4a2802112952a76671841b19d51cde91e84b50e6d25764d08863064a24aa08ccef50b56046408a8f0905411e2e2748db08bbf0b2c2ef4319863e0c6443345df857237322accd450a1b2ba46f5402f879200ba1c5c50d091500be1e6838b005e38046a68e23044a3e849b5438b805e156419c8dde805f0f241e6802f07162a742ef93050786436c1e9863b0e7d177e017838b153a0f0c1f390db07a6257462f438b9e3a177a017ca9d0f160f0c1f385590642376464e8de51bb600cc261839f0dde1be433b869107163f9c0048dab1f8a337c903802f1bad1e2e3c5882498bf37646a18ddb1b56317c59650239a86337c15c8dca9ecf4c3c9a0452f8a5e454a412c8251ecd403e5158f2b14212a762ac8338904b209441583fb1539286e50d8a2307f228827fdc2cf1aad2136943884c9fcb0adc1668d608bbf0f342ef4fc99f9233a22efc3c90bbd3ed67da8d529f9b3e847c3ce011a9a389c6c58ce8965306c42a482788bbf15641908339165203a46ec8d43193a37742ef808b165a1be4348920701512ca62ac8339142e2ca41e18fcd07e20fbc86d81bd036e07040e1895d0c762dcc2bb873f23ee3e1c6a14fcd8ab20ce43c58af586422bd27e5d0611a893eee1f883ef21b606dc0e0935e9f7333a41688e269f6b33bc1688e389f671f4c45483ff114d30ce511880907fe2882354c6a918653dae7b58c2e997b0dfc8e248919d1632f40bd8d1e861b0c941868890802b3c741e990db0c9e0052751ca911d5d3a7e9068f649a0314dc12d8bc382ea46e24c6ce9f083a3a8a4b2c1a5160d218623f81a090bb21841894615848e2f0a2efc0391a0102ae30a8181015517262e4885d131a25922e4c5df0b912bd66ef8af51bc93dae86d8f1c9ecf20a454d83fd15613d260b4809a8e53275439489d29d8b3edc6c04eafa37205d48be48e193ae21a44e28f6f13a515661e4855904d62382756cdfb19c210b46f54c5f9e923f9a470c55905521e2c1e6874511c243ac62f4ea989623b12752cde919be10b46ec4e7b9bb2337c2118de09cb72a9441383ff154d371e0d2937a97cb04748a38249004524962968390920f23ec492834f120d25f60dc819a92f7487c61e48bb91760b723f8c7f112fa1fc45f2897a9b4b2dec13d4d819a9a29c47004d119956354c12f8df69a0300cc6494cb19a8a222c6f54c6992e61fbc1ff897095eb435491f8af50a0a2a741fd8ab09773246448883f9122d2636194898c95c343445c745598ab22b8233ec91914f62ac49618ab88ab30cdc2ac8bb904ba19f4154878b07920f3462f8c37248e4c140b98ad318730a2c1a3864d0d152ee62ac83370cfa1e2c923855f034a4aec41d4559866e19f43c583c9177215642ab8c0b04ba0aa462f8c37248e05cc95d8ad28ab32ee419b82f305ea156261bcd4514e237aa2acc3c30a5a015c3c5855922da129c61f9023048a467a5dcc33705ea0dfc5dc867d034a2c1c3c580f9066e491c95d82f506fe157461f83a90ea930867d08cd08abb1364311855c97731e2c2af467d8cfa2b861e4844b17712376554896d0a0a2a9a33ec8dd066e0f0c1e68a17184214b461b855722b619f457082d70ec930de15483cd0792308412e8c5f0f16237461c90d507860cdc1818a1722da179c0a8867d0d16460c86d8c41186e14149108aa698bf381c5388d52987340bc90d4c37a1aa281c6208f2b0a0a2ac2610c8dd066e285c3c5855f0bce4ae43aa4bad840e2c0a46ec33705ea3f141bf83030f162eb481d895d094e12bc2ac8b07034212e448c87e3120a3e7c46e4bad866e)) (q (ReplayFast.packedGroup 6 0x6dc0cd4833957a20cc541858915953aae6a68e23044e313a58acd5126d638123decd511c62089c62947139a2604fc5a6811106010d6e1ad8713162a1ef26bccc611af1242e2d9820b0f1a016c1fb480f901e206a33ac021121619d47c44e799cf219625f8c0df17e107361ad81cc91fb2834482835314a11f7e0c08eaa896f30cc47e84b707fe1f7c40d4eab9d422ba46ca44918c8e124266ac17b19a917762ee919c9d23172c1da8bda9cfb3a4468684231cf936f66de91d09d4f10145ed4e9b89b21d9487285a9229a2f6c2a784f907d539fe0ca818f038924a64948c709a2700446894e79880a15fa727c2d51671368e21c8433076a16dc5ed4d9fa46e3b7a53bc88114223dbc515446394f2118c53b4d9d969a0c02638c68d18e1050e2fe8fdf0286115c5a6810b0f6e46f26bdc605099e13147584d799ae6455c73c4c719af24dac73f4c6f920e1004476499d98e226746bd4a8f844e2a3a636cc6f18e2089c6364d7d8032469a476c8ed1aea2ba473e4c819db232026bdcd7b1b053206753841d1d6131c66d18d9d1af931b676d8eab08423b52598d15b1d352bce6ba8a711cf92a3e6408c6d083a31c250fca1f08c628824faca2108e223924f8ca7b166229ca22cc16b08b125fe4bf8aa482ef3c5c0e28a4302ed0e8e00783a292ff2a9c53a8283104d25864bf802112c1263641289508daf254436b898c938f193432985e2933b109c20d8d9e86b7289c472835b140524a67f28e4e8cab193432986550bc50b3e49489c71b360b3c66747a994f21ea448b494f8d123cfa299c5331efd21fe512887f0652283a43ac9f113ea0c8c43a494383263fba431c19703222bba2a1c94f0a85046e51289a7133a046c43148bf928622fc1a6894492e30d0422f492792e22bcc4b648ffa4d223fc48248c19cc21084735436f86de2302484c8290146245a1b7c927151e0dbc484492786ca0d8c493447583e611d455a4ad788de118c56b4f759bce37646a18e7119393d3e8a38609273d39de1ec84829b972d3c3164bbf8ce22efc2cb48b588e23caa44bc49d1e9e386a425caaf1549210644b884b1081225e1b1911a8b8b17a426085c4863b22d444b831d11011f5e4e2886911a627644e8932713ad1f2e3eb87ca961b10d45864aad96ba165a49aca7f00422ad2425c365109523be55689348ff337ec6fc860f1be908fe0a787b68437313c6a68e231eba3802055c21b047e112c055421b815605c628e844a815702ac2c0821a8157147428880ab09a614b425d817119ae02049d787ee82e3163c2c68269107641940de81711e52415a3f9cdcb16cd1fb60cc9032815702ac2ca47d98fda1fcc3ec87f8815739dc66b88ef04ba02042c08dd7103620a46f38c9d01563caa73bc8ef04ba16041e08dd9188a36ac6f38ddf1bb6132401693a11f2e13ac37786f30cee1d3c1d591f10a860f9c8b58ddc921b4504919922291df14749d7921d126520fe41f88ef10820c5c48649698ffa0084401494f9e820e7a2c8c6710b2120761b78363103922e673b896906ba253a441c8831eea22e444c4f7586460c6c5464eeb94f24e7455949cf93a6273c1fd87fe910728945098329110522e618e88b89dcb18e492f4e7786d60d944a24783873e1e0c81c4e5992c23cac4bf4e579cc2222c6b54dcba78e1d226b3c0bd016a2f32542c91314ea0d3452f496392c613dc44b832b1509000e50e891311462aa453a8a5f0246000a410d341080d1f5e3eb832510412b862b98ae097d70b7c5f582e2983b04d431a4bd98ae62f62543c3fb145524c660e81ea9203395c9b58d668b3724042cd485d8ffe24cc03688688627255c8328fa6861b0c4c186885c925f139c467492d880a08aa13fc931125a24ac13f892e909b3bac543884d1bf536ce1fa80e3204133ae6a68c4f0446377a66bc9ff1bbd1fde91b84ba8f971f2c3fb83290fd92bde3ea8c1a95eb315c60d826317ed130e26184c91ced2b7e78b917e86130b3472c430586120c1254dcee720412a562b48f8892bb036496f484d858e351218cc95d06322132543ceeb1bad29a694a897294cf2ebc1f74a59993205ec66b4a53868e09347ba4a17a72a0dec5458ad88b37166c52c835b152916b60a885ad1abd26d656f8a16923b299c53f834d1239241e4da8907150e0d6c5294a1789b22dec2e7854f07d527e691f895f004225c24e3c2cd26f924a64948d72936b241c1b3834d14d1033e23b80ce8eff1dfc9d845918aaa2edc2c849519d4229c46ca48df807a06540c790a291ab49346b047218cee3f9a36bca711b2610846cd46758ad2159c46f412994ea2aac1b08a1c824f04a4093884286db0db450688e506ce289a0b1c6d702c50db633a8a7f06da241233ac35f0ce91b0e84389e7138e0d9c46a459b920224322bbc28f27090fae311861d19790c569b4867315ed057e4708a75154a30ac52f411783760faa067c37b1e561b847c2882913f2033c54d402f879a00ba043c10b08bd01ee95082e080b320945be405585964652017c3c900aa0c840178059062a0cd46f28b6b01e603d403d80810076350c6eb80870b3633ac66f40879bb200e45b5817917a21b0c0e28103021a045c9508cdf1cf63e34772405980aa0c8418a83351bb225440af8de5098600bc01d808700ae36ac02c8ddb16d6285c0608721136a337c6f180370852) (q (ReplayFast.packedGroup 6 0x2aa44518a750f8a28fa77fc48108264b6a4e3c673138e1102638cbf107e92b2e5658003066605b4386802f20963bfc867808300fa08bc10a825d04d22ecc152801d230609ec541835b18e13bfe041807d1dfe2ecc8f6504b9596000c017822f19092b2e0b6916d000600bc196822f02da1c3485282e115962d96296904b16c92b2e770825d218a2b2a852c003005e0aa41178edf1dc2097485283ef028542c67038ae91aa54296751809f022228da84dc4231a9d42362118e008217042c4b848c78106231c51b504b84920a4451b4ffb9c0e4dac6a9495188d625427cfc4ed033505b60b68edf000600bc03e80831dc2193c2ab825d1f3e0ba4412857901360fc47dd887b17e13e7e017855716f617be0a583d1848a28da0b6cedf00060974770802f05d205b441242e9805e08bc10a8e011b6a38346a68e9f165505b603e80831dc2153c2ab83ef07ea05b41e881b701322fc459191611e0e11fc2f7819c82db08bc17485ff049228dc43d816d09fe0d1c2f2829106653b86042802e9dbf0f0c0014ed59986455c6714d3b9f1208ea67dc26924de460a646cd571b76086462c4adb9c4e380467d8e1e911b3fec6a846d1875e20922acd17d1f750c5669d833280070c54001892487bf05fc0c08c8c813745f404f888c80070f7c0018315013602cc05c885f1dbe30d42798f6116c60cdc36890fe87bf0c5428a809b17b608c400183c1260e3d840a58b62813703ec001c3150006026c13483df21ae0df4269885f1dbe4bdc75484f1160e0684779868b1dfd0f7e04d8003062a08c42a784d30a2a2f6c53585590665026e18a8adb1dbe13c475484d325ee217c1e0800304ba026c77090cd07be20946a680c91da90f7e53383f507be42c2770c0a1160e3a460cc85d681372b6c04d833885d343148c1807705d13a0e2e5829515892b6e18a80030462097403b878f07823eec41287f5133f0aa46c047f586661a2464240038fea000c18a8edf09e2217c19c92b9066d1dd63ba8df08feb0c54269854f000608c428a8bdb0ab209741e0833305521b4c4cf81bd23720fc40a147759c4e0b346a64559a2b60a6495b400380060ce4001826901370c5476f84f30552097404d8143904a360204dc4d310be4bdc03b90c521360fda03bca9122f9000e56d80770552000c770831504620854269825d0136050c25bd2351909050e15486a9059e1dd425b83cb0ab1026e2a784d322b60dfc3148b070d520b3c3fa882480072b6c03b831503ba0aa428a8bdb0462153c2698303027a011c7418143096e2094862917d01363e4c2358003024e34320a1c2a9027a3884167846b0b52050a741c54f09a6456c1bf82310c522c1c35482ef26be0b3c862882495b7412c03b498d88d6388203bc077065a30cc4fa813d1c4230cc12e86291f0d01de03b833285d3025c1fb407784d20c5428a8bdb0b9608c4269825d060601dc985849107820ba49c2914721410ba616a8a431d4611ac1f7898c80ef0c5428a8bdb0b96134c5a782310a9e120c1e082e90822290c56d844105aa4314122814f008e01da56dd17d01360e5a4fac9f514392b5e0fe802288d32b5c56d846915a92a567818b3d0b9e45342a285a508811ec60e987b093e727cc51046999a66455c6d744938d32124a4f9ca23152a27ca6c3cc070572310a197c37f065d309e134908c927f1c5c74149359c06382c20e8e04883f4ac420f92b4925300b401b8c04862b4e6418a47f19b0e309a18ac315125112ce2358abc862b0c5413a8dc1047615f43f884b30a5a09749b4823b214a0ce218ac315125312cc296825d079e0c0c9b489290b66370449f89730fde3e7c4af4929879e0c0c10a823b1f1240341d788251252421a18ac3151d220f3a18acf0f079e12cc296826904ba0c0c9b48825217e0c5449a8abd1be2184c713431589160c5413d8a83219b393c19c431595da0e047818f8b04e615243858e7f062942fe7878825079e0974181823b04e610cc21d8fef055242fc863c6d712fd42fe1c0825d091639fc7c3508da11a068285bcd471c0e089c6244da394e2382a259c52d079e12cc6d18339047609d49514da389660ce41e785570476459491684fd17b6418c7f7900d1b4512ce1e784b31d230ebc78e44b3879e155c296825d1d2212cc2e590670476370463490a5847642da833c2751f113a4615483cf04d2097474890671f1237046348d80a0cf09a474883cf0aae14b412e8381214a419c7878825216f2ce416a8f86a14b155c9168ea71f16368a748c3cf0aae08ec7488063245a13f47c48da317b60b5414a8047171d42861e5897ea13706f404b91831f5e0a4416a804717e1423609a8137171d421e511880920ff28341418a20a0fb370490d44fb89f6110283bc303118541ce05a80bd00450c560f8828105ea0c5461f50678c3a188c2f14ea78c3a188c2e58ea6983b07c41408c1ca0cb2c8c8bf4f899f1216ca14fc2ed053d418615a85df1a8119ae3358c36a06337ac6708dfb085a15627b3c23b067139f63118f670ba923b673e88eca05f35146fb8c471bda483c7a64d879b0e4a4c6d0502585ea0cca7fdcae91c093fc61f883ef01c64ee27f7c1fb06653f968b183ce9fbf4dac6fe4fc59dce0bcc9704f8d87e620927c4c32d22c53b666a68ed5a6d63802758c1fb04752b2e4128f86957b1ef458a4a83837a) (ReplayFast.packedGroup 6 0x10cc850439188722c1a152c2e302370a9408d813c854b050c15283908af719d46dd435790e228041ab89a0854b0a945dd8143054a046c29c857b03f6470426982390606421a2bdcc33108e27ca152c11b02861aa406e8e410666037435482ef1ac607748e084d30af6450c152457b86fe0d0c14b81c5012e28dc11d43c584ee4b7a184ca1f1439046e08d830900822f82184c14306120e464bd802f06720c8406e8991128a1fac4a6828312950c2608d81430abe0c2486b878086132e546b182a321b22f848e080830721046e0a1811b12f600bc19c83211bae327442689911a86097c495411b8286046c1848d710abe435c2488ef305620ccc18081fb20b10ade15b8d4082370c2472181430236470426983c5005e0ce442689911866317a1e2c1432382134c6b18efd23da157c98583c5002200f47589056878b15ec1e28d708af730bc04f8b7715210f161f988250ee90c260a1855f0236182c6b191df031e065423f8fbd1a260c241e290d70ea90f166b181111dfa420c5b991c120ae0e462698eb086130ce4190884d1bb237846f483c519390bee4f88a7882370bec19982fb02860374619830901ba30cc43c8143240e046a17dc2fb06720bec0a1855f10c2470426d839103f643144128fcc8723050c8e084d31ac6157c82b9059003a435c20c91a31abe08ea17dc1430abe218406e8c3305f60c264bd8d7a85f7050c8e084d3048208e40fd9057003a16b20a1c371028508fe25885e105f5050e5de8d7f047e050c2ab802f1a0231a48ef82a904ba360211fcbbd05be050c6bf857b026a04dc11f84b1051e29ac1c88309048a21d451b82368723307405a88c7046d0c268c180170426206211fc2df17b614541208239040607fc5b2420d913e230473741438e1a15ec5de8d7f026a04dc0a182450486008c5f590d1040a194c5e641438a5a0e440a1802f132231a490d4143841a15ec5de8d7f0e1a2bac296839105be477c09a82a904ba20cc588823916ca025c17b8e7f028608fc80f864f07e508fe18482de841b2ef416f8aed1afe15ec09a813722fa3c7404f828b00462c44106802f047d35fe1718bbd86e22ef26b8c641210d18d60f882810c692ef63208bbc962328dc4194af98d1a35c49b58e68904707c440cd37104711f9e3f38a248cab3f0c57c463b8642206443c46018c8e1952184c3af0d110b0e1848b1105860b1c6b9457b86e22134411863b0c020dc42bd82e3186635ee62f8d75805e26424fac9f50916484a31dc57b1046155c1b882e3064200bc6808c690c75317e1908c5e8af715ec411837106422ef231dc84d18bd15ee41183711aea0dc42bd882306e2477c12e82a90c7535d6300802f053534064c88c0b003d0c2658883091ad533e603e8201029a1eda411c82306e22132411c84710460dc46808819186614e44f94819903233e485c864d0ca614b428d8cbc9a1b209443c8dde9a03208c43c8371177b21346198dde977721e48434873878e0f24120482386e221cc1b88bbb26ce2f6c28a882297770dc417191df11122b5e154825d177924968ad8bba90eb091456b487385c6318c01e8833924a09022bdc5570a9e456c99882e326ce318c1d48bdb0082460c2bd82072165208e1018238903307ec122823705fe020c5a647e790ea0ca443947e1879e458c11e444590461f8440c834d0fcd10767458e8f1d0e3a2420e8445106533b66868d7505a23a622bcc3b10af20fba58ec14b02763bcc9d981bf0372067a565cf371c3d26364fa898c86e3000c1e3837092173c0c58e890a958b3c3c2d98ff0931b32a47188d5118a63a74707467599b60b4469944ff80524372256c3c904750f7e1ef84ac88a7333c6c984251b350dc61b8800309b6037c8858339066e4b1c26d83a5002242a42a7857722b630fc8c18bdb16f60eec27f437186e2000c26d83a5007e08ec008800f2152037c22982ed03f6442c86b918288a7000c19981a10a5a465c310862708a50dc600184db074a00fc11d8371066607ec101910b06660bd4720800301be0c0c33a495198a603ac65446758a721aa426d8b4f0a9e07c414083a5002242a48c18d011f5e06f480a8e790c4e12e44238a21186619d21b8c00309b60dc488546db9c5233b42128e3486e30cb4154800309b60e9401f823b042a0094009800f2152037c12e860b0a9e0b847ee84530c4e25448a390ad273e0cec27084fd202e3c741f384b9205e0dc436d86dd0cee1aec1d381e71a91254600180df09b60e9401f832d001e08ec00982e11fba114c32386270c9210fc6de882508ae2632229c1f105024cd4202845304ea48223fac2d507111ee6139820a8c0b0f1c001447b971e084a1edcc4f1a9a38349818e2281bf477c001c00301be05b611a802e823b35ec3028d83098235fa06fc003005e0474565816d1dbe3bfc576903b010601f49c6852726d242fc06f43d187b628da06fc003005e020c10a825d07e211ec0db8bf101be2c540178ee1060625fc3fa846b25a6231c3dc411d800605b45658eff005e0f442be852726d2194c001801d005e020c1178ee104ba20946d88113023a104c67b8c85158a254277fcacb000600bc117807d01063bfc85fca910c9e1de4751809f269e42965d983329dff000c017808302da2b2c76f90a5271a0fc477f8bf0a14b000c017816d15963b7c77f83d0a097)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x451c08e83bb08822cdc0dd845b08d642a4245817792a21b6c3f2411d89160f2c63740cf8a8a08ec04b92c105c20b8c181811b0a9a154c12e811d0866451c7a790ad0486092467d840504d206dc32d81a1182211841ed80cf140d04762a9854d0c0209a408b811d0776110208ec1a1022e011c240938708823c741da83b70215025e08d80970a222f142c6858f0a3a15142a68553023a090c2948293197a0b7c7d58b38823b047408d80970a222f142c683c10b1e14748ef85450aa60ea48198ae3029616bc3d781770a922ce208ec11b012e14445e2858d0782163c28e91df0a8a154c09b813518e204720bbc2df01562cfc8798710823b04dc08e8c1d219a02aa08ecb1d1e3a46cc240841112e1025e04b90650236025c24591df0a8a15342a9811d02ee090c8ef83a303ba0b540ba846b1365077605592cd041505de08e83a903ba1804571918302ee0cdc14d41778752054410482d5167209cc10381770c2908260558d5d0c290476245825d047609041d482d50c0204740ba84b2823b122c12e918303fe09cc5c38a430965025e8ef825d135e025c19b873f0419025e4d7811b0aa615342a28601012e30747278d66812f046c2a98545026e04d404b92ff242a09241048528812f15140a88137023604d4570837f135e05e48ef82a904ba460c8be80971cfe01cc16a8e4f1f1204742bf839a9367097455e49af8236151409b81350aa615348ef823b158e21d4402499d876a2f121b6c36d1bad26360d0846124ad25464a88e208a8b15144c683388f5f14441e0858d0f5d263608d851d0a8a22bc4c6822f07860c544c5498d823615142a989af2152477c1d283bb0022046c28e823b166e15141998e4104063ac487286a9178a460c4ce8411068e12040b4898d1c4126be28e823b166e22bc27e83cf178a10cc72085b68a8b046c4d78321005e26cc0178544936742a48ef83c719ae03744c887ea8a8b154c2a6860104ba02ac0f88281041a3ce4288858f078216345e285290e3615149d9420d93220f3c21983af247e083217dc13f22420bea4d7c269023626bc28e8241010604e44fa8a24935f046c28e88af0482020c11c8873083a085412e89ad0342045c240844108222f14101887915f126b668991211b61267e71484211c6926765108a1d08de289a4bfc273222525ae19c89b5066d25164fe82e2925726bc48041a389b217540d18e7d0b524e1a039c3cf0b6602aa005c685001601ca1c1ceb918ee36541c18ece918f0dfc46348ff9a7a349241bc611106d23ee0408dc6835f05ac0d7435186a2270a20bc0e3212905be0b784168f73016c3dc48df8cc63c0246cc1bd15910f1629883c491af0cb40174287857a0a1a3cdc3170f350876007821c91a302c484b48c78ce2481241bc4c71ca920c68b7859488c7118c53a4705906e1c1441848c189a6224628a84ba8273037409c82b0907f037477e82b089fb14541e784fd0475185e30b881d903a20fa402cfe50475200e1d98c7090032014400880307fa276a436c3cf1e0637023f0c3cf1f1237023efcd8121b23e82368cea1111636522d6c39b0b5a1b4468847db869623ea3e7c27b107606f47d7470587fe2afa36bc3b708662f44011828d026a0522368c227237e2fda2bfca71216e32846ff808b0afd19d66a6888b1c0116b61cd888b1bd6097c650439b9a8a351c6ab8d511a82184c21385a1073515fe8c28a7103d21ad435e86770d1e02b45fd8cb5224e32e2233c4670f9e0ffc382441d87860a921b5c99d111624d21a8c35d06a20dac52d43df87be224217dc10d08810a961e0824082bf35ac5388e608287237c8878e7e82370a948ef814302be25ec08d82a90abe182c01783cf08661b44174cadb1a9906ae47f8a4c82bf057c152803d0286157c0d5849105d24d5c1d48db085d3050c2af81ab0922057c1e182a5007a358c1748fbd08822f8477942e99ed61e3a0d5c15f054a00f403e81431ac6157c3108aff0356120c9a3817521cd06ae0a1855f1ac60a940af803d15fe357c1e1807d23be046c1428135033228dc7b581ab104a44f429680971cfe10f4583857f16b60ba416f415f828619d40af88470286031415291df042a046c154855f0a720f3c2d684330dae10749858491111210fc4bf882505f62674010888b121232da36bc143054a10cc06291df02360aa43948617041a0b543ed87e10dae32543ef8d788fc3050c152841d8866120c1d4841d08161d523edc8d111ae236414187da883b0ea41d791bc82bf050c33a88c102360a9409a81370286157c8ef82150552358c29c83cf0b5a443c21983af08720edc783882523a22f4401187e105aa21b486b841d17c2057c4ce825f111632da3f0cbeb049a1f82460c1430cea050c394811b054a04dc2af91df042a0aa41e785ad221e10cc21c83b70c2e08345e890c710db189c3108195047609e47c44867933a31b45478c808b1333644af896b12e616243f748618a5a29bc82c483390ce0084436470d935a00844d945ad865a0902152c11b028616b4152897b066e00bc3868c3f104a41f2386c2e1066e30fc14590c520b116b6152811b028616b4117808307920f0c2968be11ed61c34412883285d33e8417448339f42267a386d0c525be0fc22d6c1430b5a19d626991c08b5b050c84e811b054a0c0c0a1855f227a08ec1e790670722) (ReplayFast.packedGroup 6 0x81e02381a70ce2154428e832d0476166428e8573040d069e01f9203008e14740d38645079e0dac867823b075e10cc1998e411d62082c689905686d70f3c01f9203008e085415483af08663c7490891b108ae0dac42583731c090ed657b8c48834f00fc90180470a3a1e141e781a70b3213642b9823b201a10cc7c4820b1a264e9a105c6a90eee28941058a76874f0d9453a439b818a01044a143738faa3542198c427083638ba14dc9a11e56269a112c8071e562032105ca29150e202a0a9cb370c5d050e6b185d4808f050c02381528287067c023c339008e050c01f852709b22f042b04143808e00fc105814309b2480c2e8420b808e082c33885cb0b3214445af420d989203ac650420b808e00fc104d2032421011e0238338828719c42cc8511118e0cc2023c02f008e050c288858d118e0cda0a1c0470ce20c0c57285990ae2050a023c02f008d077647388e907f61f720d8c777201d050e3f089f881db14b48f74047808e14b401f91ee808f0ce41e78303007e0aa419b837f008e050c0d882d5026e2ce417985b300c60ebc5e78bd1038a064c07641b1808e050c19b81a105c20a2c3c04143808e0c0c1e78433072a219c4ac4047866e00fc8b8848b02860b8461f828b051a00fc3c0804717b241620a1c33706fe04d409b8e4f16c2050a0d1c5e50361067e01f855e82a700fc19b837f0236179c2ae40ed8b5a27ba04bce231a9a08946ef403f812e136407681530702068c0cf82090baa418c0ee83a504ea00fc11b41dd8346025c26c80ed02a6067c104863b07021754831857d0b5208542aa862904ba20940ee889e833f03b40d18153012e155426c819f136a0e6c2ea413f808204fa0cfc02f012e03b430e86230aaa054c1c08d9f034618a426c873f033e17542d582430416400485489910342375c81188be8417025c076861d0c4615540a983811b3e068c12e820a83bb20940ee420b805e264414d419f8aaa18a426c85391d4e172c12190c51b4a34d40de81b704d2067c2c441a381da025c2aa800302a613640d1820d066607ec25b41a38aaa25aa0a9c09701da082c0a9854f03460dcc460839b8b563cfa1b9c4d9041209042ea85a91abd068e04b80ed02a61874311820b068a145410488790aaa0f3411b91810426017c0d14345848208e403e8343880a084a104c54f1d4e172c460823882a703b410580970c4618742a785550c52182c26c85b904ba00bc6808d911b3e0d0c800815322b608241908d431bae337c165894682a700bc39f85c31a86375c6f18de5188a337c6d584c51e9a0b2c0bf872f0d6a1aec58586c10dba054c8d285dd06e50d0e2aa802f09b23404314825d05360d0c1908d431bc63764574841b0be237821a1cea70f0d0a6e39f8b16841703b404b855500061364105820d06660dfc85483a5246a39f40088eaf23063ebc0de83bb07e109266a68df1059633a2106c54f09b23a9c2e583a51182020c11d420b81da155400180970a9e136419b915b0672082626c8ea7257242a422e83a483bb39b4730841b1cd505de00e887b04b5042e20e894e81db03b48b6809681db025c26c80ed021614742c7858d0ba64894410817707020dfc7d5814b879a02aa085c0970ba6042c076854d012e13641208083047201f420e85cf167a2b1c0a5847a8217025c08585d282ef477c16e410b81da025c08584d923be27f2085c0ed012e042c16c802f0156136479f8a94821703b445d809681db025c0ee8177012e042c2e984d90b9e1694154914d0a3a0c0c12e80ed0476020c1e183c91b6211041248b2703ce16ec57940ed8216025c2e9817709b2173c2d2914d0a3a0854181825d045e03b41dd83a52152110401281a10376079c3698951088a1fc474a893f18cd03b6085822f012e174c0bb84d9065a453459e851d060620140fe82430c7a3c747cd8c2704ba24540764177812e042c26c914d0a3a05da103c22f267a45e4402417782ee122a085c0970216077616d85d282170ce404b810b0a22163c2c68bc5268216a42d38381037e06e40ee86550e2a028449d41dd837e122c22d89151709042e017810b012e0b5c26c914d02ee068405a90a9017a0f3c59c86d71e0505de59b88af090246bc78e8571087d04761bf83368217025c16b8303021605d4243891504d225443de87d88217025c16b8b390916025c16b830309b2097454a81e7229a3a6c1dd80ed8b7623b204bc0970aaa046a067c1d5201603b204bc11b012e0f342a2854d0aa600bc03e8083019e0b7c171823902223f841248875158e463c5f540cf812e1514017808300fa085408d83cd166e22bc1e183c90aa6097446b822f131612c4134814b0bde28dc3bc8249019e1fd4521848102162c542318aaf08d2229c4f687c51481042e2408aa3154a2aac232888c819f12c417085b50882042c08b848108d60f2c44640978a8a025c17082e30236033c28e8511178a0a3c19b40cf8a8a025c08d80cf05c20b8c2a68553066e180461f828f133a262a067c545012e0b8417183030236160410a80cf023a0a4c5e284e1076a079c9cb848b05c60c0c17082a904ba32241a1834502ee07749cf83e71e3a40da0f3c1f30e6507764a887f103ce1ad435b86770cf20e9c7608ec3098214220bbc48b220611ac0bb411d8236033c24585530a9a1514300809725820b8c18182e104ba)) (q (ReplayFast.packedGroup 6 0x37e4623890f1a89052606d90c502910c4e10a80811e4a40f40ed83692061012604d8007046208540248633227e1efc84f9307078e061c18980b70dba429a189c2a901020c4c61787b3267e32c41b18bb8862702043ac8f24830f35347128df104c23e1a024c0070552026c1188215010219cc84f9307078e1b5c024838b016e429c93386dc809303a496980488137001c28a851b014208c412e80b3017602e418981870c6644fc6e58b4f066611843df865b169a0f1c7c381011e3a1edc04d410181021ecc50d933f0dfe04045dc4187830e0c4e00385150a3608c410a832d05c2144c189404987820122189c2a904ba03a41e386d70eee0ed42a286990eba01344758d46830f001c98380b904620ccc0c38ea31e3a01dc3db8bb2830f0ccc1e385150a3608c410a9307213e02e405d80810782122c7b08a571f26061c189891506b633b2189c24b1766402425d42039c02385c7138ce91c4a14942324163951a2b645368ad502c64d8a0c3c58f14361b42024c3b527420edc785400781f6001c05d804924ce427c11d8e412209001e0038313009208ec84f8e4106663ebc3548357072105260499090800f0c4c024823b213e412410a83331c820b94100820316c6052420a8bdb221a040c07483bb074a12a420988c5090611ac7bd81870f462c6467b8c1719ea332c015800719990c4e024823b1c820c4a1b7c4a709562dd2189c0490d520c4c1b7836907230b9410a8dcd188e33846fd84ff1a890dbe824823b1d62427c5278eaf04021ecc5b1814908660f3c1d284a915e205d4244858f030d0c4e0248332830f02040748a1b07761b6a024c081065a0b84024818703b605cc05d83131636430c3198d63054d0c4e05880b7065a064423f939f0ac6347411d92671f1213ec1094187830e03ea142c363267d061e1708049030e0dbc0d2832d0606020411d8553050a4cb484e83cf07224b4c31e879f0625154e04090a900050dbe0d2832d0c660dbc8448fdd0c5a191c84f90ef00860f3c88690f106e710fc78e436f908e18cc23081a5065a0aa410a8303010203a412e909f07161d6432d8f1d21e21f3c1ed878b267e1bfc2c18f2b06f62adc1b98a4a830f0124154818706de020410a909d19610dbe04090490aae0e9400141878092069431984610eb2061a189c0811e4a1c320c3c0811be24cfc37f8967030d05ce0ed836e80930b84189804902e50dbe80e819a82e70cb411d80fb213e4c1c47f8213095e4802024c3031a7603ec13480fb02e60aa410a808101d219cc1b785bb05222d8c02485530716079c6298d510f86383a1b7c08101d219f431d43138606020411d80fb213e499c0ff86730fba157c18987e106de4cfc6988f2486df0dbc3ec848b1c411f86040855f1be219f6774867c86273c3c2be924309be0c4a3eec0fb047607f493380d9042a0c0c040904916c60a4414a8b870fba137c00ac5bb04ba427c15487df077600523efcdf11bf237bc6a28ee90a4a45d23eec4db00051f6623990e11ede432a0c3c797154a061c48b47d18fa2388a3e2ca4715a21f14459478b8f1635523e8cd4d189e1f0c70647cf98aa384402785528f37007414887548e1b020438687cf151620cc3d8879b03a227223cdc7cf15161ec43cd89c90dca285a3e7c8cd13951ebe55d853d156d1e8e76d8e51190634a46d08029163d1e2e62b87c31c251c9630987251c751dee71986111c691de64dc89cc8e8f3aa489947439e56278a399d2df14921a9a397c4cb20322d0a38ad13b0e891c466708df3084637aa383d09b1a8d1c0e8eb82408dbb2e2c882829122511b6e7678c771d721f0c6ca4311947e2aa41888a748daf36a4759465592f2258231dcd731d1a31943e18e808bdf2e9c5d545df8f3e2d4a04ec09d07c1177630084408a8f192c8574465898e151c7a08f3c86d30da423245ad9a8a37ac3d187d48b1f289c41a8a2088cb1194465458985922e622bfc4cd23c51586267889a8aa7315471b93a51aa5153651a8d55097e354a1baca1506ea28c21b5c47706d5117623b845d039e207a2a2ce090faa3552294cbcb24e513f628e8338896f2d347e2830089673ac4199445d88ee0dac44c423590363cac41441f98e8a23820a1c047007e12cc08d8047808e050c0418235115e15344d682350a8a160411782150786117429481f909b212da0fcc4fd007215ec0fc87430e8e19dc37b8f65074238542168ce48a9b011c0a182350a8a08bc2c0821505520f0c22e45458ef6351c2628e0688bb14a427e87070d6a1adc33b867908ba38447b28db689fb13f46a945299bfa36bc7b287030e8e2d9c70345279d3e1c1a27ecd4909fa34ca284cd530faa381a27ed1fd16cd1386314811a896713648e0445d8a122d9c3c541f98af649f47da41a7856633720a1c03f034e117426c81f90285121e0fd90c488f728441ba8a2a88cb3dcc4714315862a0ccc1798440876f4e848c541f9808e117426c83b70b9613f40fc846508d30ebc5334465808e069c22e84d9076e188c30e85cb08ca149c16b82a9007e20943ef83810f9e1964118919a88cb230425d8405047511760d3811a883b430441243b7834e067a1b9c79b0dc90dae0eb87d084172e5409f420799c2177c6a241a7808e147411d80470a3a081c1e78573034e00fc8068860840f011c28e823b008e069c103883d0665) (ReplayFast.packedGroup 6 0xaa410a8053153209dc1c6803515fa108c34a8241078639848db8e5e871b331c6b484231ad909de13b8ff3198d09de5748cff1302398a101c0530456057c0d080bd016a41bc1018bb105ba1a6c31985cd0b962e1c59382410472015c8b18be50881080e115805321f2080a11ec4291de9080e0af8c0100a60aa4095855318d2112c72b41df8aa62c5a0afc05304560aa4095825d026a077c837854706b602ec05a8c1d032606346b38b730156306411e8c690e7e057a0efc22b0add04ae09591df025600fc05d8a83225a4d32095c12b04d6137408e416f8b56435a095c26b0c66176c7bc913f00a6066408e8f3b097a12a47bd8c2907760f241f780bb104a0b3c12e817917ce11049cf841905c2040c5128a230256365c6c68d99184a23546c28d610a060e34292912703c61a72095c12b18f231cc6078c5b18fa31ec281803503bd04ae015905b0d9219dc332816f1da6348475d8e4d0256345c7b2875682df00ac28191271d7e3af475a81df1c91039e89f859280a70d6c02984d70239014e11580e70c660d6c05d913f00a648a40b79045104905be11580e70c660d6c0cc922904ba182c101416584623212073c35b02ca039c26a822b04ee02f405a906f02de367419982db1d46435c05d805304ba182c08e83f50bf113ce97c928887eb20941d78fba81df03bc3e4845c81cf059440c80e68403203c53c416f82ca135407392351031059626a80e70a2a08ac13b8c5d20de02d405e80bb0142014c118816f0b5612ec4ab824b048e479c100801902ca084c0ce8bb1036e0fcc41283f31bbe220c3e68fc90fce2c8443f420180460804153416f81ce08ac118851504ee317483780b5017a02ec029895302de458c1098eaf0032016c31a83f705ba34320b7c0e7046202d4115827720de02f44a984d50a2a317405d821500a6091c43a8273097605bc741811d237221e41f988251c7e395a13bd14f033202ec26a822b00a60974305922904ee12d41fa447788ee0dea1fac5f908d2209213bc1990142453c2eb80e70322145426a84bb0b6e16ac527827717ce429a1adc26b045700fc0d7c0bb08c9039e07380bb007e039c115818d0326014c1e380bb017a0d6c2f780b5033231741fa8b7309aa147c2798c0b20de44e43a382a905b62f343028825035d18165f88ea307ed0fd609a87468457014c1e380e7017602f41ad85ef09aa02d4305858725ee147c2db83cd07822c9c115819d036e0fd47bf882504ba17e67008e2519d2385c01b92548bdf028474885468bb7191c59d435b81ce18cc0cc805301763de42c38f7b227e0f1c12e860b07820fbc4128202835f1cfc19b8c3b1cad03e619c92bb066d039e07384d304d5039e13580530a3e13c497b8ea90b0e176c1e3825d01ce00fc0d78fbd01f218843e08b070c4e0d6c65e8aeb107e2dc45a885ef22ad176e0d081bf00a6147c97b84f1160e09aa0dfc1bf12f916ee312861f246e147a2dbc6250c3e4d043fb411d817a0e92029c55517963f047df85b717963f0428b85110a3a014c25a908f079a047416e80ab167e28ec17c82471f55047628e8337179619c428e85110a2e014c2b6811d0bce1962029c555097636fc02945b78ce215545e586310adf0664135450f86fe2e8c2e180aa860f1464002422b837a0594287405386720c1c32b857318ba15bc029826b0102065c0c8822b1a2a02aa029d13f0ada31742b88573010209ac45b825b032e064486b85ab2266090411c805313761eea183c67120d6164c28b85930ce214445a785b7197a0c1a2dbc6710b2614448478dca860f19c46e589e1060e46040a5458f899624c2198c9350662267a2bdc03122b20a722a9c2151ae914d65f582df05222d6a299c4ab094e35f48d144ff8ce2135430e854b0b1a418c3fb44fb807e09aa26fc19915bd03c60d680f088cb40ac20ac02f01f50ede01780fe876b2e2c07f4397800609aa192c0810dfe0c9499f439186fe1cfa1c5c38b1ca629e21c5c1d90d590d6e04087c1160e0dfc575887886af48047db431fa29600ba189cee1204d08be117802e853b00c40f5418784e602fa0b1c4bb063e488a0a4c0810285039e2aa800280a7014c07341419ba6310c1138d408203324c5fb82271955037e534893281374edc704409180e23eb42854007800e03ea024c25704a614d493540158a6a095a003c015000e010402481410122076c058930724ce03fc47f8fe10e65012600a8007017604f200ac0150462012426988fb0f7e4362024c00701360054983909f0462001c16a82a90082085418180bb1d46146c9ab83a5072e11ac24186d10c66211c28080810782295c4e384410dfe4cfc12585db0b7621243668162802b001c00a80df0202076c0244101800e010400a90ef01bf020406f4015800e005404dc04903b64caa024c041260e03fc88891ca802b001c16a832d0552010410a830304ba02ec11d83a326ae005440284df01b2090c1238b8704ea18042db87590bf214cc0244015a13e0e942538213048609d400a86332342120c1b98396809316ec3ef400781f6001c040851b0092470404086048093001c28a851b014208c404d8049029218cc89f8dcb066611843df865b0c8e427c98388ff06020f1c0c39201225230bc12880b702010526024809b000e08c404080e9078e061c189814914364cfc2bd829d06ba))) (q (q (ReplayFast.packedGroup 6 0x184c0ed88d10f01184e0ed8f9c8c0b13642e191c08bdf209433a45d7808e25ea2e3d0a908ca00fa2e1c03f1dc24e622dbcc5501d6388a2c8c4db168d14ee0158035181d03be0eb904d01dd1296252866d0cc62ae2252ca7b0cbe29fa191c3230949143e01581eb0eba1ad41fe872089d33b8401f440d85520ce21f4c22700564c040f543d5898a160c78c853a83134b6c8d783f70c9a06221dbc1f10502457402d805f214d0cbe338851d02a50c1637d8677009e0fa41ea83aa843f1fe4392877a838706643194059838601645b8821f060a2e442108f3517010c165a5821f1722028402c840d16d2070c0cc805916e200e40dc91690d761ce4732860b0915070e0508059081a2dc410f81b9169600e45c88b69170a109c8b486bb0e7239943098b6c837308540178b3280b30cbc182821f0502194432583c7215206e402c802f16fa2e345c88ae7171206641108583170a18ac5b68613131d06e619781c303720eda02cc3050cae40cc9e98058865f0f1c14081f109590c1632b864b0b32147414081f106fe0f341e383370155087e2878591065e087c140837f16d600bc5a58b8915ce221c18284e9119d0cbe16d832e8a1f1644328837d0c960e041e683c70a1e161c57845919746208c1404585a152050a2b3d01720ba407a2abcd511952098c71943599b3a0c0405c9278847b05fc11e435181b20eda0cdd22323a6066a1a5c35106b228644d5834b14150d663058be306b20d94500454f80864a6a295c3ef078a0fc2283cd19084a3afa279c00704810fe6620921a877f13342e3439381021bfc1bbd33f06521e5a1a9d115000d0d3619c9137000d0c962958d38835746848ad4161864a31020aeca39088103363f5894b129a033449e408587f205741a6808511290576449808587f202141a681aa810b02141a48161065a05742c28a62835706ac1a98085069205841818507123a294440b87a9050616dc5314353810a0d240b0832d146629942eb83f90102298c2c2834d0f52051c1818ff714bd058666c8a6502c21ea41fc834d0bae021418183490a0e24741a988170102069453183930eb229721a9c06d02b205fc79541618a0e24741a48161034a05741df8ad314ca1ea43ac933f09e616e41a94161810a29942eb8cd906060fe440d806d0f523fd454240858356058404283f9069a297c5328507123a06ac0b0855514c60fe40e3837719b212342dc856686ef0fe40928a650652141c48e81ab02c2155453183770356141c48e854f0aae0d240a28147124a28ca0b0ca650bae0fe40e383490a0e24742c885b90b9a2a14092931b179228cc2e1816106522b1c2f38f3f0bf6479c5318d070f5227042c18f6e82c306ac1fc8a65150a175c09281c714a205843d4847118261cac3578185014209aa2ebc6650cd2057453145c399b20fe4283891d069229942e685b9038e06ac1bf85c3091a298c3388bb70bce3cfc0a887870cb217ec14685fd245a2b0c2ee45c388960fe4283891d06922a1409285cd02ba2b4c79f878723ce302c682456787f20d342b34591869216440d54567869206ac2b3859185c60b7c135811122fd159e2b381ab007e3b84120899119b1159e5328a51065206ac01f85010a0e24741a481a50aaa298c29c8a5107f2071c1e083d314ba159c3ad43f98692141c48e81ab1a062414531891714ca210c1a48507123a0ca414187e3034a3dbc19482830fc60fe43ac8910869323f42c888f9069223922c8c34d06be280a1a9c38b0f52141c48e863308c2299424a87350dd61cac357835320da210c1a6889286a7141c48e863308c22a145288905112a058484580a104d606aa0aeca65150a241409280811036141c48e8671035615545288353141a1ea44ef86670b8616442dc8cd908961404036815c8b0b28cc5328665028e222448287a91fee2a121dfc1ab010b00fc5328507123a06ac2aa8a630cca24145288353141a069444a85d7000616141968a330f521ec4936808507a60efc0f88ea70502001a2ebc585010a29940d588950a0e24742aa8a630cca153c2ab890514a20d4c5068241046e4c1c28081f1124a1d5c51945858a0e24740d5855515a622544828a5106a628340d28a630a721ea42c2875914e5170e0d58507123a24145288353141a16de2aa856f8a3a43e2279c895089613ca283c50726b62412283c3670a0d0f5e7a386bd0d1e1ad437d80310a4a022c1eb901b1eaa02b2193ca9f140e0c9c91f4547909a251a096c223058a04b20f6c4cf00560b1c11181ec8a87131411387f28a071a3c7a543f5810200fa1c6c4c90a850c767e58f8f13b9011e04083c7008d057e029855302be04ac12e8b1684ef20942fc415f82be1902116c0bb10c5080e18e82030cc21e52101ca25065228420afc15f05ba08b4101847f02be014c095939f05c6172c312861f071a09dc1fa835b0142103423080bb017a06440cb90a3183239ec72c43f5967e46a42e1801904860a9a13bc37f04ed0e3639f839104ef1a243c385e70b662f5c32c422d80a608b4101847f02be0b749cf82411abe2222116c20308fe057c16e939f045604ac0298a99042a0aa412e817904ee0e340f486bd0dee0fd4683822d19fd0fd610a82a90256014c54c825d08fe0b749cf817904ee0e340f486bd0dee00d41fa8e631f2e39ca1fac12b08fe0b749cf817904ba) (ReplayFast.packedGroup 6 0x77a030c033031a28f40c9806082ef090401984070b4a169c2e984d5244a432459e851f012614740d98237128a010460e937902ee43ec3398658836700cc91186d314d606cc0de8adf1289147e049851f0ba24514301451f89aa3b8c28f80930ba64324203860314d62bc228fc4d50caa02f42e98b3d128a147c09a8c1d17b11956049860389aa174c59e8945080e147c02083a30ed24d5405545d1880e174c25a8a6b24450fa66618ce519de301c0df83e88b474d946d2455d806615722c4c8f711a6266c3bc4161810205821c1ce6d1da20e0c2f48ece8a7f354c1308e368a571ddc72c44fb8952134c900874489d719344c444e7912a01b44af44c98462175a256c1d3038e245a20dcd3f21fa17d21c8c0f50721060e77090fa824f00fc81441238b96173425d40f582f203d4451812710f903d60918125143903ce09191f90ea606a40338771030501ee019865501e603d403d85d887ab020428e803f22110e86338906a872304f4670438180260a5c4a942b38c46189462b8c4705660e4462487730702314c6038429006e0e8437c86bf188e015460d4391872218946298c470566301c0bf862318ae0f541c088d287ab137477181a0872318946298c470566301c0bf862318ae19c409583c718aa313c2c189188567311c3118c5707024004159438184c2306a159c62518a631241c08c470c8e306c1c88c1b189212ac26a83d518a2044c5388c1b057e0acc6228c431512479c8d182ef04761a2a1eacc1b08364f0457482b3042a26441a891d518850e462ea91390b52310c62882b327810e06623862318ae0aa460d8261200229c4624437f811614946734351842a00bc6e042eb8b2a2092160c215005d01de019819322fa01dc1398f170c690aae15991e88503436c617852a84a715c486d8db284a30f5482f8b4280a313ac02882eb165905de25d825b0c0605da06bc583126d035615f82ab05823312038ce231bbe389c2c48ce8809b388c2738e0c800f00cc12e80d701e6036c06c80d50102257412980710a02161c10a804d050208dc181800706a20b5c1998251016e211c1e082e50b720204074837f267e27043cb435184ba036406a835104a50dfe6278dc31c1a36d4015870086a306f43c9404d80e23554140808104ba25742c380f3183634cc02680e9042a23ac1e38d46850300cc06c81bd04ba0354540807104a606dc54d88d904620a2c320921c80e309744ae84af01b2035c07980d5036e06f414080711a9a35546a9858315020dfc1a8881511b10dfe0798081208501c60df80f300e2315c1308c46837f132c2628e3680e309744ae84af01e6036406a81b7037a0dfc1c08071009a36e41a888d904822a041968e4080e30dfc1c08e250056035406c80f301ae097414080e900e206fc33f438181e609846f88261005609744ae84af01b203540db81bd01d2160c5da8b01150237b46d68351201a09021bfce3704c237da140c215237637020dfc677005609744ae84b50952148406c8c2f01d2089c0388f5f0d061a1c3a786f90e9206fc1408e1d172e0df61dd8e128503089c015825d12ba12d4254852101b2035c07980d501d2160c5da849b0a7e00cc154825d0c1616fc2e884f3237636ea0dfc2a9165a38242c1853f0936182c2df85d11c1506e683883ce80b3168c917400b85a2002a019c1b900b22dac019828103e20dfc256833680b301645c481b9878e00ca056c31f09f501661408501060607c411c839080672dc41be838116da45f45bc803320b2450412a8b8d160a1484264826506fa06e45a5857b0e5e0d9c4dc403387020df48be8b7916e209740df8059160a00cc045867d02f202b434786bd16e206e439241bf96da0df40428723037d1c965958b4a8e432d742b9823f10c91c362da920a8a1717a4114850a8593055416446fb995a03ac712417d82fa343c64881811a551b760828dd486f30de45cd46d197863e9a366c96900da23ba356c037085a15fa34ec5831b924462110c221130d05f60be817f02f632fa0beccb302fa3a5a34cc9951d25072e0e591988d2b18442638acc8cfb0df40428b6c8aff15fc10b4091809e02421f2cfa7185e05d41f2453b8a76333c0148c2484e315a413842d382460d7c169466985da2a221f1c3e3074a004400987368cc70eec86d46619e4a02044e7409981322fc41f0400b806a3e64891800b0d79197e06088b70189195e23f939e843b10dc8534017802e087232ac059186119460ed88d086a30d447fc439b80b20e6a22ec05916fd005600a902c86d70dac22e464b80b625fa31dcbe100070204001463183e20a0433888da8c5708544364613897e1e0a302d005142d14e610a8d00882b003c401435590820d521f5c4d907d50b2616491e087f3059c80e431f8102000c13542958a362242134c01d0f363ebc3aa41cd852a0b7a03fcdeb1a8a311c8278df6800718ac1c086130c0a14b403f846501260c7c0018007187a0902001c62b00fe47043028465000618ac309807f0f02024c84e831f213e134c86f932b039a43146e083f8839b129c10892bb221a0c8419c87770c7a154c32a407f84d23b847bb40038c56184c302852d0abe09a41219197082a3ddc03f8003109a14e463181cc8c573b844f546138a5a076c115913d0c2643647a4825720b24b7c92c81c51f52344c21e89648c27)) (q (ReplayFast.packedGroup 6 0x152c2a8860123be02ac0a98671032a063c31086830ae61cba178c01305c50936009802f000a19c41e382df015613d4880858d0b5e2d7a002c013000a001c0a687450e5224e46ef414d800e046a009c14d0456175c009814d045600bc16a8303000a09341788ae510c109367d0824c85e3004c0a6800704560b5486b841d10c109366a68c4f1c46089c477414d802600bc09b813506060014003863304d61d1489f814d049a20cc477896900da313a0a6c0050e8a09ac017800722021ca442e8c4e8027004c18380130aaa152c023808f90622b9402eca6b04a9004e17080050342195c003860b02f2004c1b8897b033a2094634835105da48a4485401385c200140d08657000e182c0bc826b0e8a1ca40ce4005800e023c021804105c20b8c00281430c66195c003877708c20c0c72d8c1e800b0174047801300820b847ee82e30086001c0a18004811f0174047814d05c20bc4003830324c604ac02980b50cae118461a87330f720d4429542f18c7618ca0cecd4d19d22b2c713414d811e001c1ae408f80ba001c1718199026a070c16f8fdd0c5e19c408d405d829a0bc402e82e3011e066451e849100b62f3202ec2f1029a023c0db81bd000e01740cc813505aa2f3c2488bf1096d0176178814d011e06dc0de82e1033a0a3423f802300ba1a22178c14d038206dc0de8007008601041708c3f033a0b8c178865708fe0c6c1a883c10d110c6e17182a902864e1c5df85ee829b0c6c0a6804105c505360a6831b17a205440e2819305c50c6e003831b06bb16140e1431b85c215dc17787330c66001c08d867110622f2c317414d800e0534399863304563492189c41f153a4ac207fc9a310d2274c4e2831b0041001e23280ff01b202dc1ae80bb06262e2c305800312ba44a478e80070952435c0888ee30bf103fe0ed8ee101fd0c4e0ed831286bb076c18981db08ca02dc05d8081077a3b8433080ff000e2e2c1ae8a1b026a2c6c3148fe31ade0b841f9c6570eed0d7605d80811ac6198437f8ee105520d7418d8dd71a8a0794620835309b217521dec313267d0dee7758a07153e0ca49c487d286c7391453c423f8ae608fc3c680aa86c3135432c84ba8693010408990330c6a030a02ac26100a90cfe61e91ef0a2219c45af858d0b610c462d88fbd086a11242d3422d807608b4241915d010d08b60cb81910bf608b20fec02f03b607f2182cf9519ae379c6228d431eea132c1de889b009e376a173c08b060909362c9882517e248a41f942458f8e2ca2057c2e70cba02ba0b3c1d525c5052e1e083c704a6052a03dc615066d01e603c896d14ea01e40b3807b0102258c3028aa90b16020412689f683fb03ec040855f0307001c07f416781022a9a03dc1d903a222c203cca7513ee01ec03c8ee102ce060c0fe8003046207ec10a808106660aa4284854524ce086c2c189e50f3e1f120fec18303f607fc77080d909ba07f425d824f1dc6494c122904a83fb059c0c181fb010216ac0fe8659066619cc16d938483fb060c040857d1fb1060e0b38ee101b21efc327823b09aa48d407d909f068e41420b3cee102ce09041e38d43042a37643ea877315d1059e181831103f6060a03cca7513ee01ec770807906a607f40fd81670102093631e8d6e82cf059c6ef41fd86a6060a0b3d011067d01e606c81fd0ea61b0c1b08349049a059c0c1807906a50d2636180d920a2470a0fec0d903e207ec0fe834906c626f40b380b12385059e51e837b05c6059c1a9436383e207ec1a481fd01b209340b4836306f60d861b0835d06ca28b21b0c9e706c226921bdc1db147a2fb4170872500450d8e0ed80d90ca2435c92987250bb10d26361834906c626c4435830f000618cc230874286930204490884511e619b40e8830f06f61b9436790ed1245091678d83630fb501ee4fb824500f60d223a9c7bf000644fa03dc24301b206bc483831f16aa02cc05c83f918c601ec11884f287f317342e58b868693090c1a480d903b61eac05d83f90ea50d6607a8912848b1dc453a820313ee09140f881fb06b2020431e8d6f24f50d663bc88b0848b27dc3b887bf048a194c3bd83331dc23ac41ac83530a3648d23bdc7710406375a3bcca450f6a2b3a3b8c77113ed0cfe19f88b08ee31dc4825477386ba375a380c6a70e011dc60fd832d0307060c3df47478e8e19c439a45439bb6379c6ef8c451bca350c2c185428b4707fc2d1474d97f200ac3a6476984763e2412044b38966090210ecc9719aa35da019c03304391d7601992c48eaf00cc3d244f3806613ca26fc03309bd08b6019822c89ff00cc27f45bb806616ea0b1c03302c51c0e0198702896f00cc25b47558066367a3a9c0331f3d1d260198e7e8e6f00cc586473580662782399c033214d1cbe019892c8e4b00cc950452f806614ba1eec03307b91c8e01988bc8bc700cc2f14701806646a2353c0331dcd1a2e0198aee8d0f00cc57d468380662c1a33fc0330d4d13b601984ec8cfb00cc99d45b1806616c232cc0332681195601992308c0700cc91b45af806616ba2ffc03316e517ee0198f268ba300cc2fd45a7806619620e2c0330389147e1ff901083bf147c05580811a4a169c90191710422083c04980c30082154c6eb81df11722eb417145a78ce215442a580930f02436413993a70bfe46d228fc0032382136408d41b3a43a) (q (ReplayFast.packedGroup 6 0x42d49989128809b377c674804d189e383489291ff17dd039e07380ff029b004c3a2813281ff15bc07f4133800e054a07fc007002601ec00286250e6a164c073874506b9039e03d80050c4a187c2d38013000e039c39a80ff0076498a07fc241204a08ea073c0e700f6001c00993d3018600ec91482811e1e0f043b440e7800a001c009914f01ce498c01d823b0c96443c39940e78552453c10a851d0bdd01ee002807b09aa13bc07385cb0a6212ea073cc5d01ce001403d84d5002603fc0cb81990217004c00292fb0a62066c0b78b7a81ff1d1433080fe81cf01ec00284d5002615f45d785ab0265038e003835c80f701ec071857d002604cc32b8c5c81c7042c002807b01ce004c10a814d0b562ebc26e81671c821d140714167800a01ec073823b0472357c199414d80f615f40098133a1ae4c92085c07b002615f497d40e78b9617345d740e390de2c5a03dc0e30ca6004c03d85d10ae6480203dc07b1fb208e203dc07b01c7001c175801303f101ee1818013000a001c62e846108fe28bc8a78b9515864bec2b988251c02387c6748423183d01c60388d231a8d01c601c803519c501761039061034e330a009c0050456057c009826b017a48a48dc818b00ba173416d82d70d363abc75183f900f5017678e83390666121c8be8eaf19f22eca009c05d02be001400982db066608ac1358199017a41bc389405d82be001400982db066627a411591e504d607ec071401384560d6c05a80bd0f1e057c029812b000a001c02e807101ce172c2e682d721ae004c19b8c3505ea18547c48af1095e083c00c8ac30881004e117825d0c160cb413b801301ca0fe2009cf430ed245cc00983f681cf057c02e822f06b6014c00283391c8212cc071d0d7211e2bc2038c15f0456014c87c85931c82435c7a1405d86b602d405e815f0456014c003805d0ce23fb487c91090b2649cc19c83331b3a1e1462e823b169a195c116405d8c16001c12e812b00a608ac1ad835104ee431405a80bd02be17e4634823b082e28dc5e883c307de3eec52782912149004e0718276800b04cc0a68071033200143a280070236053431386210026059c2a8854b0bc601745ae4005829a001400380e70c4e042c3c2818f8cc22382085c007000a046c073c0e702a5004e085814d00e2063c0ca816700260014003819d0386435c79f870309da070433f41c3a3da3bf4427878705f2016c1e2843f222506760388167096a344c12b410b829a01c423f81671f7a195c25a90d704a901c60a681670026001c305817902160a6c03880dd1866067432b886080e30a6c003810b002603746198071000e00140098167029a042c14d82df01ba30cc2808a2505e61d140c88ee3220a070c53b42df81ba0b7c28084fb05e7269c4c987fb0d2e26a216fd25d04810a6e00982e28217004c0028671029a11fc0b380e70c42147411c824100ae042c1a1414d829a18ca14ccfe112a505360a6832f0009059e0b3930b02ce001414c829b17a63d4214dc1670026057c14c86711e8a001441d81ff0e450a66179816782ce0aa4914847f00260014003860b1e1e06c44128299227e0b8c30d91df05d10a669148f0f000e00140d8882502ce004c17182990332189c7d0826b11c10a6617182df179e04dc3a485af04f6017c0fd853482cf00140b381b18ce241020b3d2291e1e04cc23f8013000e182c0bc8825058637c46a689a31f4209849308b951c4a06746b184188267004c0af408f836e3fbc13d4013800a023c00980e78a3a039a009c133011e1d1413580130342001c30581790e52059c17086570339059e0998013011e09ac3a283030361023e003811b0266004c0d08627000a155428e808f0b3220c4572833310c20a64992408f800a14742a58555011d04ce0998167000e004c14d82f305c2195c30581791cb60672179c00706110a6e0b3800705360bca184c11b0c650bce00981c305c10a6e095904683870fcc9694167838618cc04981670e660ccc1778b4d05e6435c05e923a82cf032c0e1863308c204cc05080130606001c18e8a2518662a2c112849302ce284a0e1c007023604ce09980070b0904ce338800501ce04cc31640138026070c135801303860014003829b0a3a1d140a9429b800e004c07381c305361d14394429b8026070c0fc41538e522382009c00723be050a002c29b0026477c14d8005000e050a002c309000a054c42689a286130c2400281530026001c18d81c107360c620b4c18d02d21c5218dc013000a0c6c020837183261d5a18dc309000a0c66190920684f309e43974309800a0ce214dc0050672004c0e1800502a61d1431984610632213414d424da446155a11fc6a7042106c60d084610635004e0028321049a00140d8831d000e004c854830924423f4c4408949142228ac3388e5b1331004e1268153000e2e54017800503620c748548013047e4b4c807423fa15211fc313939f08321a1c6b18339047d004e8548012849b001418e898c836306c4126435d8e5203fa0d8c63308fe11840a98005000e024c0d880c300862e543198461060e0c745128c3318be22741ba847b0a0a1ddc756853f1d521062126c00502a618cc230824c86370c7414d42f18e5223ba126c74503630c7418c829a82a7001419c815e80270c740d840058026057c1268013005e0bc4002867101ce) (ReplayFast.packedGroup 6 0x24c02180c3007e0f1c0328f0d07761654061825d0182001410f82bd07b501960328043078e0eec771823b094e12a41db80930182008c2b18005032e06443998481019a09cc20981890426035c75740cd838a09cc3454065878e42a477184a90522001406680431e1a0eec19b8339022a23241708351051a0a2c0ef81b7032e01944939073049a24ca0efc67d004601940708af0822b06340c9839b183a04d40e28c39161e2bc2066c291000a07040da830300863c341e380a107763b8c85484a7097a12a425585950a9210dc1a882ef09be033404a8ea30a9e0f845a6811504ba0f9c1518c6905520adc0ef40cd88c20d440e0843707e20acc8d888250c9e0b3c13d80cc856707040da84370566102c24042ef800a070459387f51d4611641f8835105de0bc64938e2085df48fc3c88b35155e2ad2175cd1f1cda3b2c63b8ecf0b8a3b42161cc610fea0b0a16fd23f164a31a215ec82f15720ffc55a42b78a76114c0f786b50cee0adc15e8507084a3f9c6e242bd9d9a3adc8d58c74856f348460791ab1a310ace17182e10e4a0bbc153429d84c608b214dc4e1033d0a5e0428df48523010c06280c1007e22da141d0db0ab1078636086c9178e078213fcf950cc109e626582630af509de0e1855e84a3089c128425b859a0ada122c5a1057a4e8a116c0eb09960a7444d86bd0012140a115c229024e112a114c22902e2112c44480050456091411642579c7617a471b4245a57a41642ca422d86060d2c6fd8df70bd22134512422b911205c459b92ff0c8108a6444820b04520c0c16c8f3e845305c4181820b000a265c9088594841700142e942078102206a0f9c0470295049e04081268373246c0dc87e3122e241442183291ede0a0c79583fb123224441d78b25040e07cc4784207875e15c42f390e508d6079c22886710b4d07ce0dc87e3122e241448d884320da1b943b383291e56051c2fa92ed0856244a0dcc2071236020448c866510863b8448b84ad17721d641d78905065207cc795906d034a1b94472830b11e24394489846b027a17043d0841119e644cc0dc42079086246c48b8f6f120907ce0e88329272a1ba4398891703e6401a0ffc9410c5200fc90141fb8e9646b2005c4c1044e002a0fcce230452313a0facfff09aa19c427f8aac825b377c6278ce91c0204b470f41df9b8225820e1c005018906ce35d84a30cf5069e0158c0c8347059c76a419d8e6e1a1c7c9843508a9066e06e8dd91a8637a46938cde832b09846f8416f84ba0d5a0b1c34108b610441f641539c3e33a4840908d19a103c61ff866700da0cac078905281cf0b5c91a84d51dc2039a0a6c8b701722ecc12d40e79c823d9a06bc01d052e096a03dcf7b0f65009e12089b6802710141074007a6d63552002c00500f6009c19c802f01ce004c0038321243a31140a680d709aa0f1c89985ab1d521d1c39080aa81af379c4c88de50b2a035a073c02700f60ce4002862901ce068403d801309b2009c0a983212272154c9038f3f21ae09fa073c07b005e0014013801301ce054c19090a903bd039e03d8339004f001c002807b01ce054c01390a90c3a00bc2e685cb002616140ef873f0f0e179c318855c82a7187431184ff0ea9039e03d802f004e00142e68013000e039c0cc89e905b23cfc39f921d021614e4178410b8a5226fa073c07b002600bc0a982dd021641bc62e8027000a173415480070c16058c90e81670e7e216c3e580e7051619c415985390b9205541ff88551856214a0b1c02f127231146f38de31a86337c014924122be37648018ddc82a7042c8378c5d004e004c073800505ae042c593906f00f60cdc18090d70606317401780270b9a004c003867105663b8c605802f02a63e9c0b14167998633c41308ce082c72b14412890282a70534400910d087d05363668832821701ec01380050026001c312861f032e0644692810b05ae0cdc3b282450e5d042e0138191032e001430f862500f6042c0a687870bce09e20a6c027032200148a781970c3e189403d802f0b9a1cfc38081b3026702ac2dd410b800a009c0cb861f0c4a173421e810b0b4d009e00285cd0b9601ec0098007004e18a4311861d034227a416c8f3f0e7e481c0998baf17262f04400855311dd04ce29685e2804f01ec01780050552004c0bc8745127204cc4f482d921ae1d1464e8d431bce31140138f470d7a3e9c34791511bb904ce0d08461002601ec3a2893313ae271479989d281ff0e6c34d407b800a01ec26c8629000e03fc0d08ef30a5a04cc2d58ef705b2044456e83eb22b6476427c814305fd04ce03d852d000a136430e86230026435c43082590266169c5bd85cb1a2504ce29684d90b4a168c56e40ff800a01ec26c861d0c46004c86c87810a5a435c2d58add02c607fc0d18ac10471039e834890c81c737546aa82b919e100060008378811f0004321407b80f60e84071813301ce023c04981a0811f03fc0478013000a423c12c408f81ce01ec009800520d207d43a28093211e095c04790b910f24872099c0ff01ce01ec00980051a2604cc847825904ae023c0fa40e3802603fc071413381fe04cc009800704161d12099c01301fe08544378873162d03fe07f8013026503fe0a680e7000a173403d8013000e240c07f923505b6435c34d8fa71f1903fe073906f00f6004c003921d08ce))))) (q (q (q (ReplayFast.packedGroup 6 0x52442f40699c3e05bc62780691c4e167c6a6802b099e037c6748fb9020e109405786b50d7a1aec38c86a50e72103c0988d37088605e4236860b09123882057c0df19d235340348e2702de3e640578eaa81bf05bc6278d4d00d2037c71181190eea2fe208cc0df1c4601a47138e1f02de313c35e86f702320e3c700411981be05bc8ef8df121020eec1ed40df82de35340348e271c3e0f1c70084210232318406f80c90fa9037e0b78e1f00d2389c1e38119027e3c841188e010842318409680411a9a0ba48ab860b04ba132406f81fd073504fe7008421027e3532096c3c71841046670f80691c4e0f1c700842102de04b408c821518fe33aa09fcddf19d64622096ce27078e3804210816f01920f1c08cce011a9a1dd43ea40af878e02ba034c0691bbe387c0b78ceb023233a409683c702a63802096c16f189e35340158ceb1bbe388c04b8e0109ba0eec70691391ba20ab41c392ab03f21d3208cc16f189e3534015806919d6377c0908155025a0f1c7118b130d7a1a145ce811880d304fc70f816f189e062467480290846041c70084dd078e3b8c91a8e231be2329c0a68fa11ba241846a68eab1e9a078c79884c50d6a1af4144868f067601a470b8f1d0cc645f209fc16f032e079c0c48ce91d560f1c09f41e7832e05bc6754197832e079c67441f9862e18fa0f3d00103bf38043d381891bbe0aa410141979e12065a0ddc4dd036f04846a68fc90572377c91a8dd0832f387c3d38e01032e06d61e38e22832f1e9c7008d4d098a26048a7814c8323025c700416f9dc205ba0c4c2db041604f20b7c3cd079238040178215012e050c4818ed8812f377c04b81539a9a222c15f8df082a3050c712414f834206e20a6cca702f637c209fc3cd015e13547008e1f084604846a68f090faa08540648c0b008e04fa057c1211c4e353416880af09a604fe0a98df0815f389c70f83cd189e3804266813f1a9a0b44181859f0846041c28087d505d222144478215043201b4064828718163744057808105da204209fce011c3e108c0838c4f0592377a08cc3bb1c1904560d08bf3037103de07b80270c4e18842a8854b197a2d749b3864081df167c35640278c5203bc04086290c423f0400280c5022a009c8968cd710e6481c4c887e8804f045441880810c5218847e08005018a152c08a81190ae6375c64e81b9010a05ec9278cdf0526399c0138c19023f481c58b4119822a189c2cc41158c4e1884314860b0c0603dc1e38fc10b1a152c5af83cd067e16742d78c451bb237a46f08e5d005a10842bf40f78c5203be001811a81bf43bc7db40d79aaa0aec6ea40d38d8e1262066c1bd161e034c9c040cb811e4942061c05f09ea147406140c180be030427a80c382a20842060c0c11e42350c10a83c723e5030606182f71e42030411983c7078206d40e08725055206ec38181191ed21474065930721b604fc3498705023d032e07b81190a3a085408d830481870304119851d042a0aa479081c1036a06ec06580f701860f1c066830519ae156c5ac9207068e00143fe88711201033610a803f0609032e79080cb021a408a065cf2120460aa409f40c189ea030402f821105ee3c8481140c39e420ac2060c4f50552017c10882f71e4204f400285d31cb9021e01c8928806b00dc01a928280d7421440985bd15420fec55a4065807e0c946d383ee809b005c1e480fa8067068400bc3c900ca005c0218f0d078e013485480cd048226442ca8c69006601ac3c480de806701941e3804d2152165400b8241132231a40218f0d05220284002819900660b8c06e80cb0fd6252c54980ee80d709044c88c6900d6113c874819901bd01ae04391af22b9013602183c7009a3f8c2ca404d802e0f1c1208065009a153c12e806b000a0eec00b80431e1a0f1c4c88c69124e0e0a026c065002e010c1e383bb01ae04544c882df01820e94255804d22aa407c8ae404d93223ef402640c18776019400b83c713220b7c0218f0d018605341d480c0829b26440028927058639b47678eb91b2a31dc76885e9125d045600b91c881af005c1e3824101ad037e6748ddf1c46313c71385c51c3d035e03283bb0c9e0fbc4128017078e035c0fc8dde81af01941dd80431e1a005c06b8ee3095212ac32682fb01be4d5c7de8437202e04545f540df888206d40e0814f08b9035e327806507760fbc4128017078e0132061d0a90c66249c175409188ae3c140354065a152005c0218f0d078e0eec2798065000a024412e8c630642150a048c04321dd019600b83c71322010c78684f32152020407483bb00ca037c2a68de704ae355471b8e1318ae00ac0484065802e0f1c4c880431e1a13cc05d8958802f010c786806506a603a41e383bb01ae4c1c84f8017091602ec0cc875d03fa0c7433087d0802f01940218f0d06a60ce40218065018617f40028ee30952427c8548f0d06a6020418183c7077606941e98f7f066e117c209935717160b8461f83510ea6005c620816f029a23ba06bc0431e1a035c0c480431e1a01941a98303078e230c0f387bc8313030c0218f0d00ca0d4c1e380bb02d64c1c0fe875d0cc23aac17840c380ca0eec1e380431e1a0d4c06180cd118a0aa406b818912de245475580bb03fa19820c4c08101d21b6c3de8c4081af42a431940cd8906001424040c380ca010c786834c80cb) (ReplayFast.packedGroup 6 0x22b444a80f506ca21a401f8fb303b6036c7d140f581d222544538075115a00fc4548feb206a3ec437187d30dfa1b140ed80db01fa028405d88690a7a099a074c075115a054c45340d3817a30741b840b9830603ea03ac8ab000a06e4453807510d2225401f88a920261ba4398816a80eb02e42dc803f115201d442b88ab112a0e2c24640b98b8601d422588950c66118479588a6816706e409e80f480eb01d401f88a70fa605bc0af88951152147c042824301a621da03ac0750c82222418f80b301723db203ac0e902de057c0dc8215112a170c7708de7188a01d434086b7032221f41af8dd68323085412e82a91c36350a0b7c303112a229c80286e90e6200140dc88ab02d729544514163872206e20a8c011028500fe0b188a7112a228c01f88ad08de259c1b3822b037100fe45188a702a22254040800503723f447e7886906be00fc87c887c82c72254453866f02a202043e990050dd21cc498988a10ae2247c45388951e5622b40a9c46f1145054644a88a70cde147442b80810fa622ac35086e90e62054498988a082a3225428e80810fa6229c455844b0a02144428b81f302a63be479581510b7211847ea41538ce2054645388951e56118487088a502d6058a0a7c3c7009904c67d990d50652203c775404d802200342ca804d079209040984149975e0f4a083c475080103d607a8cde8027001425c81b88023004c074801103fe40041e4801712a211340a74011820e004c074803f078e160400684db0792005c1dd83a5002205242b883ef0b3219c42c8414981d22a7c8de89cf0292028c07581b918b200140354149994a2fdc6558ca3195e04042608b671e2a2e5a083c01301d2046a057c1a1020d004e00984db0b8e4702009c013024e004c05781b1029102be0408581015e20bc4148151040d004e0408013105e0fd42c883c70b0202bc04087ef001a0d445628a07105205460ec83850dd21cc49648826802702043f7867109b60f1c59b835115ca45e4009414d800a08a42af414989b6415c00883a4811b0204046413f89ba48d2099c2c5057e3382098c99118d102b602080ac825f14443cc412d8102140428e83270233270454f410787be06e206fc005037102be4ea80810ffd025e29f8df680d309747b5404599c233f416282af1ab500360068215015e0f1c700804502a6377a022c16f012e02bc1e3800d008a01a45ef83531e6a1dd40a18ec4815f041c04b800d02de09040c48775015d025e0b78c4f00d233a406f8ddf0866383402781551a9a3f2404b8bdd1c01037e6748069008a003410a8d4d01be0f8c70b81191c4e16a44a0914f1c4a329c0a682788233353416883c7077602ba06fcce91a9a037c784800d042a08c46da83c10259037e1248107015d0116022800d042a037c7008a0504921e9a06fc045012f0f1c1dd8096808b3884006806902de0114120823b03121c347138c61015e0eec7008427023101161e38069008a0aa489a8774808b003410a8674801b01a40b7800b008a0f041e38e0101be04bc71084271c4e062489a800d1a9a33ac154812d1b6904be06f80691e6a011406f81311a9a05bc03483c7025e389c07d81431bbe33ac1638674826304cc02281311d5104ce71280df008a0f1c700806902de313c7de8ba10886385c79a8b4106fe329a098c16f00d201141e380df025e044c09885b5026644c46308ec482670aa406f8045078e01a479a8ec48263011428b85110b0238940b78069078e037c6278e01005a12ec2908f351f6e0e32097c5a909aa0624203800d0265037e02283c71c02002c0348ce9140a10b471385a909aa037a096ce0d0a4e3802022c107008a025e12480ae808b388c0058069081205bc62781211a9a3aac01584c5008a377c04b8e01077638340968e27085e13742f8871f086a10dc16c872d16ae4a4c17e92cf12a904b616385e9255501166a6816f1d5604b40208045194e03ec7008e7102a104b60349121055210cc057c16f189e388c6a68bf90d6a19dc8938e0c8017002c67480af0232388c034816f1a9a3aac0968ddf025e389c26e85f1086a10dc16c82fd0e7d04be262806902de313c0f686b70cf2142c2198e0c825b002c67480af0232011403481130312389c09d8df1000a26143088fe31c4904660b7821b032206243ba40af815e002c67483c71bbe38040b78d4d19d6077c8c48e26815f05bc0058ce9078e38040348bdf1c4e353477886f90d7e02bc6f887750c321f548ab8ca70192097486c8003030d02be0b78c4f1c0200b47128f571be1002e0b78c4f001605546ef81191a9a0f1c7008f090faa03240578d4d1206455a006c4f50b52101c7be84d5001a2d7c556411982de313c7118d4d020e383408c812d26022fe2096c12103763ee208cc16f079d041e2198068801705bc6278d4d0232389c083800b1c45041e096806902de313c01481070d46353409081191f7204bc0828dd1020621642da80c919d613d417684bb054e093c7d5412d8232389c6a6816f189e002c71184d309ae389470081951b1504660b781210232137426a82490435046608386a302de313c01481b7025e04146e8923519d62162083c6f50d7605bc6278d4d020e389c08c84dd036e2fe40da41199de23802083cd4d0dea1aec0b78c4f00523e6475583c7042e380206fd1330b9e25045df85ba815f)) (q (ReplayFast.packedGroup 6 0x86552806b001601e40488021024e396a041c08303e229d4552806b0b86002c10a80bf200a00843748731024e2a9c72d849904e23b8406880fb1bce311400b88eb1bb102fe0488a74810729d40418787147d02461948aa881072a94005830f028e401437286ab21c6019c11b406b80d6024472d809100d6204c2b88a75154a19bc41381d50106053c005851d13a2033459b86711556237c3748731200e11840838e3d1e0a42ec20983d12219020e0058083143a02444138303065a006c53a8aa9147e073c3ce40838122002c05f8aa70a3a020c0a88594810702fc553814f001601ac048881314ea2a9428e82a913a2006c55486ed075e28fc60883cf0e36179c086808317e102fe048806b0b02396a048c9d101022a9c00d8aa9017e06e423280a114ea1e7c19490130dca1ba435586b324fe02040358a1d01e206840d2809081e3020455389d1017e06e4035846514ea404c373873d00f215a477093930a02067c1d78d6e817f000c77089d103b602e2035ca7513a2177c0028aab06ca2d4a005c00b017e01ac066c081102615c4796810f0b3102fe554896d154e19940668e5b1ade02fc0179307213e006c3ae832b03720e5453a80f3034a2872066caa711ba03c44b6406b92da01ac55388dd019a03c65528aa9003603c40e9877d034e209a066c06b0c9202fe72d80918eb235ba035c65b155225b40408671104e2a9453a81d50d42024437487310042204c017801b00da401c62284611c7a054485e806b0b2902f61ac813d180d00fe092803e813b489c62a409189ee25b2035c06b0a2e144428e83c102963cbc608809103820cdc36c895680d728e428c851700d6165c29783dd16ba0274208845a80d7020454f867106d6281c035812c812314742d98156811b020418185010b720dac0068119140d01260428c36808f010c02480470486041c2458296808f02340218047048e04bc135857323ba147405e806111923ca40668338811b011c28e83390102010c123812f0b5209ac024857309aa477416d80ff011a04740c58f7b1e1e00341898812811b0c0c02180490ae647740408511017e09ac16d80ff048e04bc15485a90c8a090c2dc825d0a02023448a80910626241c2b5408d811a37d207fc247025e03fc245408d888a166c47a81d7011903fe05e80cd0e6502fe1238360811b06442f64043808e00ec02480430fad0126023850102160c1a021c0470a3200ec1e3851d000a0cdc19c92ff0086062416a8ee50cd5010e28e8339066e0f0428b80050086011c01d83c1001a0014097866118222c941ec84810d35010e14782e1229a439201dc51d010209743a2803b2402488c2b98a3900863d4c2238049030e2322024c74504ba00ec09d812e80871d1412e803b244648042b980810b2e3bbc062403b8e8a097428e80810ada14dc0c1803b00923c842cb8ac50c9602fc0c2816704ba031493181791dde1ccc0218ee51b9a37ac6fa8105073900ee0468a3904ba1d140c18447095e14740408061030a349493191a70076010c07f87771d5a10dc504863881ff2aac1d385ac811b02343a2404984ba1d14049808101fe012406240ff84ba1d140c1856d23ba3ca412e8745010206d407f80c4836b09743a2813b0126147404084a10672101c170413b8a3a12c425a84ab2402488c794813b037a0d1c36987408003042c0c284470a3a160426a8143060645340388c37036a351c6718dcf1c8e38246248ed71b5e225c70d8b4512ea197430686b50a4600040f041b594e235541c685251d46352a085c143021619c40028081028616e423081b50312003479681f50b5601740ee8a25060607244e0822514260fec50741b5977e050e0088003028506c6602842d185906be5f582a0835319841428bb8834f15a403c407b80f603ea0d0d29913a1067e00b83ce832f161c59840b59a1646e2030c06100821fd405a818d220902d602087f5031a064c05a8bcf038a024c2b140b58e160cca030c0bb032606345f381c500821fd405a80610bce0ccc19b813507aa2fc40cac825001902d600280bb032606345f381c5016a06640208113069217fc58787651d46293c19b85670f5a19cc34340618176064c0c68be7038a02d40208db1270e110432583c100c21d9411d833483233f1c24a418580ba111c18e41838102070a01cc02d0072306a0b7c25b1dd905ae12e822882af1474129415384be0aaa09dc64509d501de03b8fa6823f00b4110411b8072069a087c51d03e5043600e838081fb006420a407d850e091202bc4e900ae00f403e80050276043c134407d821a13a408d80fd07860a04896807c821b13a41044057827a0f34689802f007a046c11c80570786008c0869121000a067c4578440823744b40a140fd81fa4e9c40c802e81fb00bc1e4814301fa09d440c40fd8a5a09541e48143079a007432786490ca600bc1a291db247101f601780fd0c8a046c03e81431032192c05f8153003a050c017821502ae08ac08f4157807a04ea0a9c52d007a415c12c8fe114a503f6855811a81eb1ebc4eb40e986060c8439f8075a66217942f08be8807f1cb439586ab0d5e055c0d48184803701d445688a7112a00fc0dc90e1003500fe453803f01d203f437e40e980ea22b444a80f506ca21a41a78893048621dc074838b114e00fc45483ad0d8e06bc3e940fd80ea) (q (ReplayFast.packedGroup 6 0x39dc3d940c7911202ca02bcee100ae311c059801b02aa338403a8ee1265603ea05fc641016501ee06680b280af01d40068081035202bc03a80b300f6015c32987b30c2e02fc617407b80ea1624770864f0c0e182403d40b39dc202bc12083c7000648740578215162d02be03a80b307820a0405780c700064872063cee101f601d408180b3078200343308a5701fe00041e38095018e01044c1410383b601d4770800d204e198207fc075127103f691185311219036e6ec8d4704463122059cee101f602042a98ee1001a3104046c3af033d01d6046864108ca02ec046807506d9023677080fb002e023456b40af82c20032046cee108964c1c97a851b019a22246ae83c1029101d603a8641019a112c0d287b301fa036c1dc92f5063e146c5b1853712ae048c0e6407582be02cc0578a7902be06e455981cb0dc21b5437287670d9e1aac00d808d14823cfc03a827d010a0cf453040af834a057c0dc800d010202bc3ac933e815f22d400540338066122c00b83bb2002045c0814033806606e426e914d001603fc00b8001223a400408a817d015e049400d40af815e3384082891522060212082cd29191e09446694033a00200ca081c4dd229a43242ee40ff802245b207cc14301f238ec77886f50e720aa42688461043e37e41df8d3702fe08f42ce8e2d08fa040c221841881f30aa43ea821509a2455c0a182d70002068c04b8f5d01f2098436e823c81f300bc62340f780020b8207ac02712e503ce1e480f304a2311a079c063079231ac07580f30e2e0eec74240f380c602843a240f180c23c8a076c76b0bd902a60548c0281ab3b840cf40cd87260032039c04104dd01ae51e932a80cb354c6998d551a8e160c4c340638022000c03240578b120da41aa91db103a43d2013c0110b29004e2af80118022004c2e180630102050c013806b0a2e0f3c06a8057042a05340cd406b8b86004c00293ba804f170c00980050411004e0088081001a018c013858d079e015c32480cd0b8615b4062806b240601cc83d801280e71ddc31b92d280d702040068063004e16341e780570c920334418921117a9009e0068027207e19c4040806b153e14742e181430412122c0839212804f01ac0068081028600bc0138991247d009e2e180ed001a170c0358081028619c42a58599078e04bc19f85af1e3a0c9c0138b0880d7170c14080638b8600340a1806300d60f0c1dd80f1091611849019211087610cc04088130cc21ddc0b5839b00e503c6031920300d60eec908843301020034198881280d70f0c035407399ae08d2035c5c300c6480c1d88073160601aa039c143054901ae0a183bb01560f042e180731e0643044c88b2f0a8d018e1dd814300c60f0c05540638776152c33885510286018c21c922d0c6210cc2f1843b0ae600142d9933d124a3cfc07b813d0b5601aa06ac02f079d019641283bb00c9011602280d519be0b2c15a8d5881d3098c1eb40e78d323382068c0d101ce08641608c4881cf034410c81f105823d8c64640d1858203440f88f911aae0b0406881f1085a3e0a068c1b1184502fe2be871c817b00041a940a99932089c6604091897e3c642c7408d83a2051c83c841a80db046c0f740218286008201dc009015100d601a8cc880030f341e0800d000200ec036801b0a3a1354320888906ee0f4c2ba9307124901b601d80010a3a00341e084d50b7214041c5806d14fa29e499f85ed07a605243b586530b5216ac3988495011a4ab418a8463212602ca046c46114f211cc0c5836280db00ec1c580010a3a00341e084d50b72140430289c10dd22adc3cb8ab30e620f4c0a480db1fae15942d485ab0eb601b48658fa501e901b682a92ad02ca02ca01dc0010a3a00342dc8501007643542f6876d0dd6080477c9005105100ee000851d02620032000c44b001a0f0426a85b90a02000404092f707a600ec3cb400180020f3462285b90a02006c1c5808d00da139c4e08974811b20b44e0881a80770e2c4e0933e80030f1c28080910312050c1e683c1007600040ab808c812300341e683c109aa302c7be84f106720b5c0488825260e38aa048d0db1d5e15e2041c7770015014e28d809109a618cc2ed913f00a609ac45b83cd01060b8479a87ed213e120c2fe837308bd020e269826b227e2ea445b809100a6020c1e6834d20661aa46b840838106024426b805304ba0ac4024409189a6176c04184d7095612a412e91cf035e09ac45b8af1040a02448f683211305024661f80ad1705020e2698243095212ac14a9021001e3eac76e913f0bee135c02980fd0106427c07492bb01f204e450d8ceb1cad020e2698243095212ac14a902104d60edc319406b8796002a010c26b0085002e53a804b03aa0084181800b00d60cb400d8aa90f3a28fa035c06b000a04a434686b080d729d450e81b906be058a025c00b00d6209c041800503720084770835301ce29d4181801b01022a9c24786e11f0a1b9436585b900f2170c12e82150122287405e8359027a0ccc1698cf10eca132c44d81f1009609c2048c08314ea0084181801b01022a9c24786e11f0a01e40d287591ee22a5a041ca7500420c0c00d8081154e123c371873b00163b841a985b900f209b403585c315564e6c0dc85f31546174c864831f05ae05d45784021803629d4552802101063e14370906d1551) (ReplayFast.packedGroup 6 0xdc62b8029004e008471b80011c76382467883031aaa41d410c8db90182362c12e8215013601f46ea876f10a214cc02d90df0e6602c203cce75234900866788d55004200a47048d55006e321c4454029806e35541e38d09037e38dc6788c57005201e41c386b50d7a1adc00686770d0a19e48c6837c80f335540138cf105a2038c09f8e3a804f33c401b8c571bce05546aa82c5015638dc58980791c260eec01b802718ad02ae01b8c5719e205540008e3b220e013c1e08e12806f0f3467883c91c1200dc0558d551c6e00bc10a8cf10df21afc0108386815f0f2470440ad879a38da055ce0919e200dc79e8e3b000238dc7f4839e804f1af437b92451c1100861658df8803b38dc0008e3b1c12355444582cd1bf1004600e802700220082054cd551a8a18446ab40a780c2010408540a5842a3fea051cdd90792311202fc60f05a210ac02f40578482264407a403380ae29e4006912b0066031a048c0d500661982046c06122fd022e0088104810f0864287408184ba05a203cc2270e99017e2658f470366406a023c5c30026011c00285c30102017c03c80df001611c47e88ca90146015a03cc0050b86020402380c502863bac64e405f802203fa023c5c3002203540064043987e3eaa00ec027078e05c40008011003a00cc0068ea501b100ce00880270a3a052c010c001078e0f0428b851102da007428e800d004213f417090ad008e010c125917d0506232408180d901a23b5c66d842d1b75008628e83370782439200ec01d00420096030808d22fd00761e683c70156017c00e8a3900f100761e3805f02e214740a583cd01561444000800d0066191c338801d13fe016c01292eb009100ce28e85110a2e0f341e380ab00660f040458086806700cc5ae408b82260c440ce40878186057202fc51d079a0f1c055851100be0e8c7ad820e80bf0f1c043851d02960f3405583c10a220034323801d001e017c9ab8440803b083c108801d021a09fa00ec0ad171e007414c40878a3a0f341e380ab0a2201040438647015e08440498298810f14741e683c701563d6c057902080f3010427a851d03260634061823f0cfa1a9c14c403390ca15cc39082f71aba2e7c107402581861d22004c017078e0024655900100c6005c1e383bb09ba44740048025191200cc03c8af517fa2fd408091b680f3324c2c1860b0e8a01a61138f4d20be0242012cfdb191232646488cbb1982300c65980a9059646445fc400989ba447400b8063200201a40048af5188e01e460a4009810e01a41dd8063200203ac012822701e6131412f889b0e2e00240528d1a810f01a41e3801700c640046fb8d2f21d601e60bd811480d3137488e83c7002e018c80083990b72002c0348df721d6021c0dc821d02f606045ff822d086203ac11186df01da01e2034c0330c160f1c031858300d203ac128806b1a8a164c132805717821a741af807480d3160c25f80330c16137488e801700c6400457a8c47010e12740dc875102f61afc60291eb02a60aa48698c08804b0eec0318d8901d63c34012914f200235140348a591b1e022c17380a680d30eec03190011a8a01a452c81158372021e01983bb200204ac54180d51822198201ac087023600d2087c005010103c66b2829e800f001c7044003800603c2086c00306f5042e001865e820f000c92d4105800609da081c00305bd03fe001829a81fb000c1a440fb80060d7207cc00308ed0366001881281ab000c39440cd8006192a063c003101d03160018908817f000c41240bd800631a205dc003208d02e60019262816f000c3c440b3800640ca057c00322b902360018b22810b000c86a40818006031203dc003107101e6001882c80eb000c404406b800620aa02bc0031035014e00187fe8093000c417403f832a000e77080fb0006076c05d80568007000c0a18303001a3b84040846500920d4c05e85b9007e014c25681b91562453c005806b024a2acc1d7866526364cfc52089c1065a160c09e8cf080a7020400686ff1dc2000c02480bd011a119201fc0031dc2012405e835308ca0284181800d0102453c03583af17721bfc3cb8d6f038e2954238803e809301d4232804900f60124770909f260e000c19b833908ca0204000858715e230e496383a320410126770909f00060cdc19c826d01660bb40248faf02ea1b4c0298001078e23247de8485066201e2029c003066e02cc1768049048601d405b800d01021b4478781a88093000c19b80b300ea11940248053010a02da029c00305da3b8498380810002065c02980ae8093000c19b80b305ea1194040867301fa01d412e8085016e0f1c02440b79dc24862024c00306720aa402440b381b23b8484f930700060ce4154833700ea11941a88c39078e414412e80488163050c6aa8e0901f238ca057c0810b0e488a03dc3510b66035202bc00302860034770805680eb00340408075188225dc0018339034a1d6203ac60b20ee000a035cee1079d015e983909f017219543304003816601d4770800303b6001402b801b002602e487a4057817e02cc00180af1dc2015c0b980b701622ec45a680cd0ca61d741e983b317a1015e0ed8ee1026e04d41da400380ae02fc0638003266202bc72581a5016601d477080cd00360214623815508ca33849e9806a8007015c05f81a50006031c0d5906f00f6)))) (q (q (ReplayFast.packedGroup 6 0x1c3c0d68429092a033c201401384ba00ec009804f002a1d1412e80b9008200040058745002e44340b380030e22098438340158e8a024c12e8015003a01cc00580bb0661007600a8055010500563a2825d002a02ec02f40158e8a024c12e804b008200740399121022602040c980230ac6186c00a80e10389017e001803b04ba01840b380031d5a09847fe4055802e1d12027c74504ba024c083404b84ba4cac3a24007879a001a01dc0470e8a09740874039805a011c001800d0022160c6a98e07012e4daa016c009048100962e1808a8013050c001800d001200b40128c1b1a8e354c01c8583023e34cc01d804b042a3e2c0b782151f16355c0c4805c8097354c0a180031a8e3e5c37886790b06184c025849b0b7e06246ab403b804a00340a180030012351c6a9858300723e5c37886790076184c81c849b09ca138c02785b90151013e32e8b490286000c18185eb0ec6023c3068d44807700b4012800d0286000c0048d471836354c2c1811f1a6600e47cb86ef0d9208543158f8b05ca050408484331a9d009600481430006009401a803b009e0154130807e80ab050c001800d0b062a6418181ef0d7a1adc37b86791f2e31245b790b700d2126c788865d09ca138c6f5860d0c22032a027c03b004a00b4004804f00aa4dac10a8351044e3e2c6c34055804a338c1658dea809f050c001800d00760024012803504c207946f5804b8552050c00185830c26182c2e9831c8077002401280350286000c7038cef1f2e1be435f80551bed00b61e78009801a002400683bb0286000c00b802d18aa2fdc60d8af518963164005802103f6017c6038c4d084a0f8c628402d8286005c00683bb005a00946498d5301d600ea016c54d002e00340258c931956328c0808caf191600b4763808880970034075804b1aa600ee016803a80970034075854d0006098c1288e111c723ed4677804f092e01bc35e868f22320494025405f980e314c60d805f17ed0046008897280c300440d0405b8022275202cc01101f5014e00880be80a3004405e404980222a2a01fc011010900f60088c0a8077004403540378022288a018c14315320d440f586b50d822ba411d90b1189201e46d7402f9fbe3522016c0630057160c0014005800a0c74154813c800b00ac1358745000a2762015c31d109a00940544029802200fa003c047078e00040158007265606640148d511aae351c213800a800f0974015800d0782011c1e38001005a00944268006805b000c60d8d571a8e3524054802d1f2e013c3b086ef0de6127c29286770e9e0eac6a5849d07fa02dc3198d51084e01ea015c04707820f1c010826b001a324c6a380031a921a7c7b58d4a800f09746d1800309960974003802f042a07a435b8679078600345388dfd1e260f347034029808202e40128041116e042c002818d005200340158bf101ca044c0888135149e02d4584800b07de0c8419883c302ed00ae00880cd103200bc00f8c40805300440208005094a00cc0c681930036048422e81c501a617ec0a28b4d046e1cfc02c402580520f24012822f0786050c001802b04c6256c6518051193500ae01482c1079200940b683c30286000c9b58ca11c0e37f401891b7001900a60a180a700431d140158021059a327c015874500420b34623800d0e8a03ac014402b8e8a000c265802b006e316401d8e0b001a1c9c37c8a710d220aa488c8179027900ee62c83c71c7209440064037831200440008991048225cc001800d053a0272015c011000632bc0008189020232ac12089730b060032010c007001a0f1c00180210b0632ac2db802984d6014a010c01104d62752003c003000e312401580211c0a183c0148dff22be09846f540298006001c0108e050c1e31242dc800d005237ac7ac86bb0e7211e47018113008214dc04f80b3017202640c98be7213201da014c20d0c660122010c003000e31240108ca11e8e1af434780e91bfe256c006911902f200446508c49001a0944703829d01b604f41e0839705aa0f92010c02b0006131c0cc80b7265637fc12e852503de1ae43a781f71bd5001e003802103324cac12e8a7080431d1453840078016001c213855714e1001e01c8003098e16e4020800b084e0cc421a800703de1ae43a7821f0c663c7c70c8095014e03f46f18bcd046e0c32003c00304c237d2001cd550042000c62b803d000e38ec0c48de700520aa415683891ba900a60018c57223e00bc704821511163552003c00318ae02b46aa85b90006315c010802f042a00f4280800704ae379c3fa80d70792222c70440078006315c01782150786384c6aa80071c5a0f247048efb08423b22003c00318ae008401782150786384c6aa803d22420aa45d280ae8007016c014800300ce342401b8e1307761d140034037806e379c00182571aaa06fc0338d09009e00ec70483231115016e0338003006e0904684897480774004010403780521d1401081891c7600a46568d550056000c0338d091c6e3d3435e868f0df600ec2b040298006019c6848017004f00840208d551c12001c445801d0552379c1c48f80803b0184020825d21dd000e1e38e09005a000471d84cd073e1be435f8501003a35541118de7000632b43848df880073554010804100061fd412e80d7232900860108e371aaa00a40008e3b1c1233c46c587450022) (ReplayFast.packedGroup 4 0xc7401891f5003219a2002c011003600740a1800b0042003c11d80010046044404680048047002c11d8001063a006a007c01b1a5a0bb41b790d3004604441c4800f01e100860038013042a004400d8ae900420b2c67140118072002c00e82d502860b5c36b82a9002601b435e86f7006a00fc02183c1001a00ec76b8c491bfa00446d7403f803a00e419b82ed006d00e600e814305ae0b54196803f042a0aa401c80130eee4b4c2da875f0a2a146c2898469031d00e60098038807f005c00e40218026143200ec013003a001c01e801f8002008200ec007007e007c00e403f80160904015c001005500f6005801b0266337c165892a803f002c019801f1322135401e403b9f2e000a01cc7d50006382c41b856a806f0d44019c051243500ae00382e28043001c00e4011810e004200bc00b0011001e0058047000e00240068057132200ac6a98021002e00e2015c047005500be0058240804f0b74022801a804b0b8400d40238efe3e3c073401d81ba0b8c00dc0750c8241fc01b4015802600ac02d400b801a011c005826b00260242005c00d004a0f0c1e483cd001608bc16080510026029c013802f00e201948db80a4801700fc1e680670036014c1f38025014200cc1c58049065203e40ac80a309861b9437489fb0d561cc4378815b0016)) (q (ReplayFast.packedGroup 3 0x3a00dc02b0035001600280a8804f0aa402c4023a58e006a010c0051aa5007e196801a803b00146a34019800a330a008c0051a89003e0028d42801700146ab40099a9e00160038009000a009a004c0070012001407b80168013006c003805d000b00141e3804d000a002c1e38008800b002c0098005003600440a1801903120004007821506a248647c582cb07d1003e01980190002003a00cc0050042006a008c01f000a004c003803c800b00fc00283c121b600a2007c00b00590016008801b00460044002801d0032003c01b40198022006c00c802380020086003831c8033001c00980050022006c00e800b006a) (q (ReplayFast.packedGroup 2 0x3e5c21686f50de6004439c874f0d290026007800500261502002c007002e000400280dd002e006c002c017079a001c00b800100460c7400b85c30a36145400083c7003e00942898019003a002c00280ef0011008e206801700020f0401983371192008c064828300a5005e00b83030aa600bc0194017802e) (ReplayFast.packedGroup 1 0x140008013004d000600280090286000c00980070032003400a8021078e000400e80710016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30983 : (runProg 6 (evenMask 217) (s30983,get4 s30983 0) p30983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h76 h82 h85 h88 h94 h96 h100 h102 h104 h106 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u21 := (R u85 Z1023 85)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R (R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112) u124 124)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u107 (R u79 Z2446 79) 107) 127)
  have good : Claims4 f s30983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4791,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z951,(R Z5521 u96 96),Z951,Z951⟩,⟨(R (R Z2051 u36 36) u38 38),Z6728,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3162 127),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4972 u76 76) u106 106),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1239,(R (R Z5728 u96 96) u112 112),Z1239,Z1239⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6873,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3352,(R (R Z7698 u94 94) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5136 u124 124),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1393,Z6031,Z1393,Z1393⟩,⟨Z2647,(R Z7111 u104 104),Z2647,Z2647⟩,Z3647⟩,⟨⟨Z691,(R Z5295 u106 106),Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6378 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2859,(R Z7255 u82 82),Z2859,Z2859⟩,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4857 u96 96) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R (R (R Z5555 u38 38) u102 102) u112 112),Z980,Z980⟩,⟨Z2144,(R (R Z6753 u82 82) u94 94),Z2144,Z2144⟩,⟨Z3211,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z247,(R (R (R Z5021 u38 38) u76 76) u102 102),Z247,Z247⟩,⟨(R Z1283 u81 81),(R (R Z5795 u38 38) u102 102),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u49 Z2515 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3408,(R Z7750 u104 104),Z3408,Z3408⟩⟩,⟨⟨Z459,(R Z5175 u106 106),Z459,Z459⟩,⟨Z1409,Z6095,Z1409,Z1409⟩,⟨Z2700,(R Z7155 u104 104),Z2700,Z2700⟩,Z3713⟩,⟨⟨(R Z722 u94 94),(R Z5329 u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1736 u36 36),Z6442,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2921 49),(R Z7287 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4512⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4910 u76 76) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5621 u38 38) u102 102) u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6777,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u63 Z3244 63),Z7577,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z5062 u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1300,(R Z5820 u106 106),Z1300,Z1300⟩,⟨(R u49 Z2543 49),Z7034,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z7791,Z3498,Z3498⟩⟩,⟨⟨(R Z510 u106 106),Z5222,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1471 u21 21),Z6159,(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨Z2775,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2775,Z2775⟩,Z3792⟩,⟨⟨(R u79 Z751 79),Z5360,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6555,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2981,(R Z7350 u94 94),Z2981,Z2981⟩,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4936 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1094,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1094,Z1094⟩,⟨Z2348,(R Z6822 u104 104),Z2348,Z2348⟩,⟨(R u63 Z3267 63),(R Z7645 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z343 79),Z5103,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5959,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2594,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2594,Z2594⟩,Z3614⟩,⟨⟨(R u15 Z621 15),(R (R Z5261 u96 96) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1513,(R Z6223 u82 82),Z1513,Z1513⟩,⟨(R Z2804 u102 102),(R (R Z7220 u82 82) u104 104),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5396,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),Z6663,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3057 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4757 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4817 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z963,Z5529,Z963,Z963⟩,⟨Z2083,Z6735,Z2083,Z2083⟩,⟨(R u127 Z3166 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z194,(R (R (R Z4982 u38 38) u76 76) u102 102),Z194,Z194⟩,⟨Z1260,(R (R Z5743 u96 96) u112 112),Z1260,Z1260⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6884 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3365,(R (R Z7712 u94 94) u104 104),Z3365,Z3365⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5144 u96 96) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,Z6050,Z1397,Z1397⟩,⟨(R Z2670 u36 36),Z7117,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3663⟩,⟨⟨Z695,(R Z5307 u112 112),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6390 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2883 u24 24),(R Z7263 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R Z5559 u106 106),Z990,Z990⟩,⟨Z2154,(R Z6761 u82 82),Z2154,Z2154⟩,⟨Z3220,(R (R Z7553 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5026 u38 38) u76 76) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1288,(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),Z1288,Z1288⟩,⟨(R u113 Z2526 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,Z7758,Z3432,Z3432⟩⟩,⟨⟨Z478,(R Z5192 u124 124),Z478,Z478⟩,⟨Z1413,(R (R Z6114 u24 24) u88 88),Z1413,Z1413⟩,⟨(R u113 Z2731 113),Z7167,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3758⟩,⟨⟨(R u15 Z731 15),Z5337,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6482,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u113 Z2946 113),(R Z7292 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4544 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z4919 u76 76) u124 124),Z88,Z88⟩,⟨(R u85 Z1057 85),(R Z5643 u112 112),(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨Z2327,(R (R Z6796 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u127 Z3250 127),(R Z7598 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z299 u102 102),Z5072,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1304,(R (R Z5843 u106 106) u112 112),Z1304,Z1304⟩,⟨(R u49 Z2547 49),(R Z7043 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,Z7814,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z550 79),(R Z5228 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1501,(R (R (R Z6177 u24 24) u82 82) u88 88),Z1501,Z1501⟩,⟨(R Z2779 u38 38),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3800⟩,⟨⟨(R u15 Z760 15),(R (R Z5369 u96 96) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6566,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2991,Z7395,Z2991,Z2991⟩,(R Z4724 u124 124)⟩⟩,⟨⟨⟨Z146,(R (R (R Z4943 u38 38) u76 76) u102 102),Z146,Z146⟩,⟨(R u85 Z1112 85),(R Z5692 u106 106),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z2354,(R Z6836 u94 94),Z2354,Z2354⟩,⟨(R u63 Z3271 63),Z7651,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z353,(R Z5111 u112 112),Z353,Z353⟩,⟨Z1364,(R (R Z5975 u24 24) u88 88),Z1364,Z1364⟩,⟨(R u49 Z2598 49),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩,⟨⟨(R u79 Z647 79),(R Z5267 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,(R (R Z6350 u24 24) u88 88),Z1517,Z1517⟩,⟨(R u63 Z2815 63),(R Z7228 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3861⟩,⟨⟨Z886,(R Z5412 u112 112),Z886,Z886⟩,⟨Z1978,Z6695,Z1978,Z1978⟩,⟨Z3086,(R (R Z7511 u24 24) u88 88),Z3086,Z3086⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4831 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u81 81),(R (R Z5535 u96 96) u106 106),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u107 Z2121 107),Z6744,(R u107 Z2121 107),(R u107 Z2121 107)⟩,⟨Z3195,(R (R Z7536 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z225 65),(R Z4990 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1267,(R (R Z5750 u96 96) u124 124),Z1267,Z1267⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6899,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3380,(R Z7719 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5157 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z6063,Z1401,Z1401⟩,⟨(R u100 Z2679 100),(R Z7127 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3691⟩,⟨⟨Z706,(R Z5312 u124 124),Z706,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6398 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2906 u104 104),(R Z7271 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4876 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R Z5581 u112 112),Z1005,Z1005⟩,⟨(R Z2162 u44 44),Z6767,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3227 u94 94),(R (R Z7561 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z275,(R (R (R Z5038 u76 76) u106 106) u112 112),Z275,Z275⟩,⟨Z1292,(R (R (R Z5811 u38 38) u102 102) u112 112),Z1292,Z1292⟩,⟨(R u113 Z2531 113),(R (R Z6985 u94 94) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,Z7767,Z3454,Z3454⟩⟩,⟨⟨Z484,(R Z5197 u96 96),Z484,Z484⟩,⟨(R (R Z1442 u96 96) u124 124),Z6123,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u113 (R u85 Z2739 85) 113),Z7171,(R u113 (R u85 Z2739 85) 113),(R u113 (R u85 Z2739 85) 113)⟩,Z3762⟩,⟨⟨(R u15 Z739 15),(R Z5345 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1797 100),(R Z6503 u94 94),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2955 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4604 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4924 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1069 85),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2338,(R (R Z6800 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3256 127),Z7627,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z5077 u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1308,(R (R Z5850 u106 106) u124 124),Z1308,Z1308⟩,⟨(R u49 Z2551 49),(R Z7047 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3578,(R Z7829 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z5236 u96 96),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1505,(R Z6186 u82 82),Z1505,Z1505⟩,⟨Z2790,(R (R (R Z7211 u24 24) u82 82) u88 88),Z2790,Z2790⟩,Z3817⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),Z6591,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z3013 u124 124),(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩,(R (R Z4740 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4951 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1154 u24 24),(R Z5707 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2361,Z6847,Z2361,Z2361⟩,⟨(R u127 Z3292 127),Z7675,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z5118 u38 38) u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1371,Z5994,Z1371,Z1371⟩,⟨(R u113 Z2622 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3633⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5281 u38 38) u102 102) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1525,(R (R Z6362 u24 24) u88 88),Z1525,Z1525⟩,⟨(R u127 Z2840 127),(R Z7237 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3868⟩,⟨⟨Z917,(R Z5420 u96 96),Z917,Z917⟩,⟨(R (R Z2025 u104 104) u111 111),Z6710,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3097 u44 44),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5541 u96 96),Z973,Z973⟩,⟨(R Z2134 u106 106),(R Z6748 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3200,(R (R Z7542 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,(R (R Z5791 u38 38) u102 102),Z1274,Z1274⟩,⟨(R Z2479 u44 44),(R Z6915 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3395,(R Z7729 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5162 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,Z6079,Z1405,Z1405⟩,⟨Z2686,(R Z7138 u104 104),Z2686,Z2686⟩,Z3697⟩,⟨⟨Z715,(R Z5325 u124 124),Z715,Z715⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7276 u82 82) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z4440⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4888 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5605 u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6771,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u63 Z3235 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z285,(R (R (R Z5052 u76 76) u112 112) u124 124),Z285,Z285⟩,⟨Z1296,(R (R Z5815 u38 38) u102 102),Z1296,Z1296⟩,⟨(R u113 Z2537 113),Z6998,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R Z7778 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z506 u76 76),(R Z5206 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z6139,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨Z2753,(R (R Z7181 u82 82) u104 104),Z2753,Z2753⟩,Z3773⟩,⟨⟨(R u79 Z745 79),(R Z5352 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u107 Z1808 107),(R Z6527 u94 94),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2965,(R (R Z7318 u24 24) u88 88),Z2965,Z2965⟩,(R (R Z4620 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4930 u76 76) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1074 u81 81) 85),(R (R Z5661 u96 96) u124 124),(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨(R Z2343 u111 111),(R (R Z6805 u24 24) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7636 u94 94) u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z334 79),Z5085,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1324,(R (R Z5869 u112 112) u124 124),Z1324,Z1324⟩,⟨(R u113 Z2572 113),(R Z7052 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3593,Z7841,Z3593,Z3593⟩⟩,⟨⟨(R Z589 u44 44),Z5246,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1509,(R Z6203 u82 82),Z1509,Z1509⟩,⟨(R Z2800 u102 102),(R Z7215 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3831⟩,⟨⟨(R u15 Z768 15),(R (R Z5389 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,Z6619,Z1911,Z1911⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z7502 u24 24) u88 88),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,Z4751⟩⟩,⟨⟨⟨Z173,(R Z4966 u76 76),Z173,Z173⟩,⟨Z1174,(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),Z1174,Z1174⟩,⟨(R Z2370 u38 38),(R Z6866 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3320,(R (R Z7690 u94 94) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z5129 u38 38) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1382,Z6015,Z1382,Z1382⟩,⟨(R u113 Z2633 113),Z7104,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3641⟩,⟨⟨Z671,(R Z5285 u106 106),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6370 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2849 127),(R (R Z7247 u82 82) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩,⟨⟨Z943,(R (R (R Z5477 u38 38) u102 102) u112 112),Z943,Z943⟩,⟨Z2038,(R Z6720 u94 94),Z2038,Z2038⟩,⟨(R u127 Z3151 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4795 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z952,(R (R Z5523 u38 38) u102 102),Z952,Z952⟩,⟨(R (R Z2052 u36 36) u38 38),Z6729,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3163 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4975 u76 76) u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1242,(R (R Z5733 u96 96) u106 106),Z1242,Z1242⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6878,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3353,(R Z7701 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z406,Z5137,Z406,Z406⟩,⟨Z1394,(R Z6035 u82 82),Z1394,Z1394⟩,⟨Z2652,Z7112,Z2652,Z2652⟩,Z3649⟩,⟨⟨Z692,(R (R Z5296 u106 106) u124 124),Z692,Z692⟩,⟨Z1629,(R (R Z6379 u24 24) u88 88),Z1629,Z1629⟩,⟨Z2871,(R Z7256 u82 82),Z2871,Z2871⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4858 u96 96),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z984,(R (R Z5556 u38 38) u102 102),Z984,Z984⟩,⟨Z2145,(R Z6754 u82 82),Z2145,Z2145⟩,⟨Z3214,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z261,(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),Z261,Z261⟩,⟨(R Z1285 u81 81),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u49 Z2518 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R Z7753 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z471,(R (R Z5176 u106 106) u124 124),Z471,Z471⟩,⟨Z1410,Z6098,Z1410,Z1410⟩,⟨(R u49 Z2701 49),(R Z7157 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3745⟩,⟨⟨(R Z723 u94 94),(R (R Z5331 u38 38) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1737 u38 38),Z6446,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7289 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R (R Z4520 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1051 85),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z2295,(R (R Z6793 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R (R Z7581 u94 94) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5064 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1301,(R Z5828 u112 112),Z1301,Z1301⟩,⟨(R u49 Z2544 49),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,Z7793,Z3510,Z3510⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5223,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u85 Z1490 85),Z6162,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R Z2776 u38 38),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3793⟩,⟨⟨(R u79 Z754 79),Z5362,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6558,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2984,(R Z7363 u104 104),Z2984,Z2984⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4938 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z5677 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2349,Z6826,Z2349,Z2349⟩,⟨(R u63 Z3268 63),Z7646,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5104 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5962 u82 82),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2595 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3615⟩,⟨⟨(R u15 Z634 15),(R (R Z5264 u96 96) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R Z6227 u82 82),Z1514,Z1514⟩,⟨(R Z2805 u102 102),(R Z7224 u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5399 u106 106) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),Z6666,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 (R u107 Z3061 107) 127),(R (R Z7508 u24 24) u88 88),(R u127 (R u107 Z3061 107) 127),(R u127 (R u107 Z3061 107) 127)⟩,(R (R Z4759 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4819 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u81 81),Z5531,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2104 u43 43),(R Z6737 u94 94),(R Z2104 u43 43),(R Z2104 u43 43)⟩,⟨Z3177,(R (R Z7530 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4987 u76 76) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1262,(R (R Z5747 u96 96) u112 112),Z1262,Z1262⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z6887 u24 24) u88 88),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3372,(R (R Z7714 u94 94) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z429,(R Z5145 u96 96),Z429,Z429⟩,⟨Z1398,Z6054,Z1398,Z1398⟩,⟨(R Z2671 u36 36),(R (R Z7121 u94 94) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3665⟩,⟨⟨Z697,(R (R Z5308 u112 112) u124 124),Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6391 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2884 u24 24),(R Z7264 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4873 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z992 u24 24),(R (R Z5568 u106 106) u112 112),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2155,(R Z6762 u82 82),Z2155,Z2155⟩,⟨Z3224,(R (R Z7554 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R Z271 u38 38),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1289,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1289,Z1289⟩,⟨(R u113 Z2527 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,Z7763,Z3434,Z3434⟩⟩,⟨⟨Z480,Z5194,Z480,Z480⟩,⟨Z1414,(R (R Z6115 u24 24) u88 88),Z1414,Z1414⟩,⟨(R u113 Z2732 113),Z7168,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3759⟩,⟨⟨(R u15 Z734 15),Z5339,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1788 u36 36),Z6490,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2947 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4548 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4920 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1058 85),(R Z5647 u112 112),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z2328,(R (R Z6797 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u127 Z3252 127),Z7604,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z300,Z5074,Z300,Z300⟩,⟨Z1305,(R Z5844 u106 106),Z1305,Z1305⟩,⟨(R u49 Z2548 49),(R Z7044 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,(R Z7819 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z5231 u112 112),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1502,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1502,Z1502⟩,⟨Z2781,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2781,Z2781⟩,Z3810⟩,⟨⟨(R u15 Z761 15),(R (R Z5371 u96 96) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1860 100),Z6571,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2998,(R (R Z7489 u24 24) u88 88),Z2998,Z2998⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨Z147,(R (R Z4945 u76 76) u106 106),Z147,Z147⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5702 u112 112),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2355,(R Z6837 u94 94),Z2355,Z2355⟩,⟨(R u63 Z3272 63),(R Z7667 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z366,Z5112,Z366,Z366⟩,⟨Z1366,Z5978,Z1366,Z1366⟩,⟨(R u49 Z2610 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩,⟨⟨(R u79 Z648 79),(R (R Z5277 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R (R Z6354 u24 24) u88 88),Z1518,Z1518⟩,⟨(R u63 Z2826 63),(R (R Z7231 u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3863⟩,⟨⟨Z887,(R (R Z5413 u112 112) u124 124),Z887,Z887⟩,⟨Z2016,Z6702,Z2016,Z2016⟩,⟨(R Z3094 u44 44),(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4836 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u81 81),(R (R Z5538 u96 96) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u107 Z2122 107),Z6745,(R u107 Z2122 107),(R u107 Z2122 107)⟩,⟨Z3196,(R (R Z7537 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1268,(R Z5751 u96 96),Z1268,Z1268⟩,⟨(R Z2475 u44 44),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3392,(R Z7722 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z6067,Z1402,Z1402⟩,⟨Z2680,Z7131,Z2680,Z2680⟩,Z3692⟩,⟨⟨Z708,Z5313,Z708,Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6399 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2907 u88 88),(R (R Z7272 u82 82) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R (R Z4280 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4884 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,(R (R Z5589 u38 38) u102 102),Z1006,Z1006⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6768 u94 94),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R Z3228 u94 94),(R (R Z7562 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z276,(R (R Z5039 u76 76) u106 106),Z276,Z276⟩,⟨Z1293,(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),Z1293,Z1293⟩,⟨(R u113 Z2532 113),(R Z6990 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,Z7768,Z3456,Z3456⟩⟩,⟨⟨Z485,(R (R Z5199 u38 38) u102 102),Z485,Z485⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z6127 u94 94),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2743 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩,⟨⟨(R u79 Z742 79),(R Z5348 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1798 100),(R Z6511 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2956 113),(R (R Z7312 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R (R Z4608 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4925 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1070 u81 81) 85),(R (R Z5656 u96 96) u106 106),(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z2339,(R (R Z6802 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z7628,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5079 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1314,(R Z5863 u112 112),Z1314,Z1314⟩,⟨(R u113 Z2568 113),(R Z7049 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3579,(R Z7831 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z576,(R (R Z5238 u38 38) u102 102),Z576,Z576⟩,⟨Z1506,(R (R Z6190 u82 82) u94 94),Z1506,Z1506⟩,⟨Z2792,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2792,Z2792⟩,Z3823⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5386 u38 38) u102 102) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),Z6595,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7498 u24 24) u88 88),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,(R (R (R Z4742 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4952 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1167 85),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z2364,(R Z6856 u104 104),Z2364,Z2364⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7676,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z380,(R Z5120 u106 106),Z380,Z380⟩,⟨Z1375,Z5995,Z1375,Z1375⟩,⟨(R u113 Z2623 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3635⟩,⟨⟨(R u79 Z659 79),(R (R Z5282 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1526,(R (R Z6363 u24 24) u88 88),Z1526,Z1526⟩,⟨(R u127 Z2841 127),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3874⟩,⟨⟨Z922,(R (R Z5422 u38 38) u102 102),Z922,Z922⟩,⟨(R (R Z2027 u104 104) u111 111),Z6713,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z3127 63),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4780 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R (R Z5551 u38 38) u102 102),Z974,Z974⟩,⟨Z2141,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2141,Z2141⟩,⟨Z3201,(R (R Z7543 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),(R (R Z5009 u76 76) u96 96),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1277,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1277,Z1277⟩,⟨(R u49 Z2509 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z7744,Z3397,Z3397⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,Z6087,Z1406,Z1406⟩,⟨(R u100 Z2689 100),Z7143,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3699⟩,⟨⟨(R Z718 u94 94),Z5326,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6426,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7277 u82 82) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4894 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5606 u96 96) u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6772 u104 104),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u63 Z3239 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z287,(R (R Z5054 u76 76) u124 124),Z287,Z287⟩,⟨Z1297,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1297,Z1297⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7007,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3493,(R Z7779 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5207,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1447,Z6147,Z1447,Z1447⟩,⟨Z2757,(R Z7184 u82 82),Z2757,Z2757⟩,Z3774⟩,⟨⟨(R u79 Z747 79),(R (R Z5354 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6535,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2976,(R (R Z7319 u24 24) u88 88),Z2976,Z2976⟩,(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4933 u76 76) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1075 u81 81) 85),(R Z5662 u96 96),(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨(R Z2344 u111 111),(R Z6811 u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3264,(R Z7640 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z335 79),Z5087,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1330,(R (R Z5871 u112 112) u124 124),Z1330,Z1330⟩,⟨(R u113 Z2573 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3598,Z7850,Z3598,Z3598⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5249 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,(R Z6211 u82 82),Z1510,Z1510⟩,⟨Z2801,(R (R Z7216 u82 82) u94 94),Z2801,Z2801⟩,Z3832⟩,⟨⟨(R u79 Z786 79),(R Z5393 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,Z6623,Z1912,Z1912⟩,⟨Z3018,(R (R Z7503 u24 24) u88 88),Z3018,Z3018⟩,Z4752⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4968 u76 76) u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1180 u88 88),(R (R (R Z5722 u38 38) u96 96) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2372 u38 38),(R Z6867 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3324,(R Z7691 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5131 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1389,Z6019,Z1389,Z1389⟩,⟨(R u113 Z2635 113),Z7106,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨Z688,(R Z5288 u112 112),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6371 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2850 127),(R Z7251 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨Z948,(R (R Z5490 u106 106) u112 112),Z948,Z948⟩,⟨Z2039,Z6721,Z2039,Z2039⟩,⟨(R u127 Z3152 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4796,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,(R Z5525 u106 106),Z960,Z960⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6731 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3164 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4977 u76 76) u124 124),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1257,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1257,Z1257⟩,⟨(R (R Z2397 u106 106) u112 112),Z6880,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3357,(R Z7703 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R (R Z6046 u24 24) u88 88),Z1395,Z1395⟩,⟨Z2665,Z7115,Z2665,Z2665⟩,Z3651⟩,⟨⟨Z693,(R Z5297 u106 106),Z693,Z693⟩,⟨(R Z1630 u24 24),(R (R Z6386 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2880,(R (R Z7258 u82 82) u104 104),Z2880,Z2880⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z4868 u38 38) u102 102),Z35,Z35⟩,⟨Z985,(R (R (R Z5557 u38 38) u102 102) u124 124),Z985,Z985⟩,⟨Z2146,(R (R Z6757 u82 82) u104 104),Z2146,Z2146⟩,⟨Z3215,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z268,(R (R (R Z5024 u38 38) u76 76) u102 102),Z268,Z268⟩,⟨(R Z1286 u81 81),(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u49 Z2524 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,Z7755,Z3418,Z3418⟩⟩,⟨⟨Z472,(R Z5177 u106 106),Z472,Z472⟩,⟨Z1411,(R Z6103 u82 82),Z1411,Z1411⟩,⟨(R u49 Z2706 49),Z7159,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3746⟩,⟨⟨(R u15 Z727 15),(R Z5333 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6450 u94 94),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2940 113),(R Z7290 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4914 u76 76) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1052 85),(R (R Z5634 u106 106) u112 112),(R u85 Z1052 85),(R u85 Z1052 85)⟩,⟨Z2300,(R (R Z6794 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z7587 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z5066 u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1302,(R (R Z5833 u112 112) u124 124),Z1302,Z1302⟩,⟨(R u49 Z2545 49),(R Z7040 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3528,Z7804,Z3528,Z3528⟩⟩,⟨⟨Z512,(R Z5224 u96 96),Z512,Z512⟩,⟨(R u85 Z1491 85),Z6163,(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R Z2777 u38 38),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3794⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5364 u38 38) u96 96) u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u100 Z1854 100),Z6559,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2989,(R Z7382 u104 104),Z2989,Z2989⟩,(R Z4712 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4939 u76 76),Z139,Z139⟩,⟨Z1096,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1096,Z1096⟩,⟨Z2351,(R (R Z6832 u94 94) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3269 63),Z7649,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5106 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R Z5963 u82 82),Z1341,Z1341⟩,⟨(R u49 Z2596 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3616⟩,⟨⟨(R u79 Z645 79),(R Z5265 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,(R Z6230 u82 82),Z1515,Z1515⟩,⟨Z2806,(R Z7226 u82 82),Z2806,Z2806⟩,Z3859⟩,⟨⟨Z875,(R Z5400 u106 106),Z875,Z875⟩,⟨Z1923,Z6667,Z1923,Z1923⟩,⟨(R u127 Z3062 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4761 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4822 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u81 81),(R (R (R Z5533 u38 38) u96 96) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2107 u43 43),Z6738,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z3186,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R Z218 u21 21),(R Z4988 u76 76),(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1264,(R (R (R Z5748 u96 96) u112 112) u124 124),Z1264,Z1264⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6894 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3375,(R (R Z7715 u94 94) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5146 u96 96) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,(R Z6059 u94 94),Z1399,Z1399⟩,⟨(R Z2672 u36 36),(R Z7124 u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3689⟩,⟨⟨Z702,(R Z5310 u124 124),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6394 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2886,(R (R Z7265 u82 82) u104 104),Z2886,Z2886⟩,(R Z4212 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z995 u24 24),(R Z5571 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2156,(R Z6763 u82 82),Z2156,Z2156⟩,⟨(R Z3225 u94 94),(R (R Z7555 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1290,(R (R (R Z5807 u38 38) u102 102) u112 112),Z1290,Z1290⟩,⟨(R u113 Z2528 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,Z7765,Z3437,Z3437⟩⟩,⟨⟨Z482,Z5195,Z482,Z482⟩,⟨Z1422,Z6118,Z1422,Z1422⟩,⟨(R u113 (R u85 Z2733 85) 113),Z7169,(R u113 (R u85 Z2733 85) 113),(R u113 (R u85 Z2733 85) 113)⟩,Z3760⟩,⟨⟨(R u15 Z735 15),(R Z5341 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6494 u94 94),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u113 Z2952 113),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4921 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1063 85),(R (R Z5648 u112 112) u124 124),(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z2330,(R (R Z6798 u24 24) u88 88),Z2330,Z2330⟩,⟨(R u127 Z3253 127),(R Z7615 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z308 15),Z5075,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1306,(R (R Z5847 u106 106) u112 112),Z1306,Z1306⟩,⟨(R u49 Z2549 49),(R Z7045 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,(R Z7820 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z555 79),Z5232,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1503,Z1503⟩,⟨Z2783,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z2783,Z2783⟩,Z3811⟩,⟨⟨(R u15 Z762 15),(R Z5372 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6579,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z3009,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3009,Z3009⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z4948 u76 76) u112 112),Z158,Z158⟩,⟨Z1129,(R (R Z5703 u112 112) u124 124),Z1129,Z1129⟩,⟨Z2358,Z6842,Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R Z7669 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z374 u24 24),Z5114,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1369,Z5982,Z1369,Z1369⟩,⟨Z2619,(R (R Z7091 u24 24) u88 88),Z2619,Z2619⟩,Z3620⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5278 u38 38) u102 102) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1519,Z1519⟩,⟨(R u127 Z2834 127),(R Z7232 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3864⟩,⟨⟨Z888,(R Z5414 u112 112),Z888,Z888⟩,⟨Z2022,Z6703,Z2022,Z2022⟩,⟨(R Z3095 u44 44),(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4773 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4838 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z5539 u96 96),Z970,Z970⟩,⟨(R u107 Z2125 107),Z6746,(R u107 Z2125 107),(R u107 Z2125 107)⟩,⟨Z3197,(R (R Z7538 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1271,(R (R Z5752 u96 96) u124 124),Z1271,Z1271⟩,⟨(R Z2477 u44 44),(R (R Z6910 u82 82) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3393,(R Z7727 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5160 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z6071,Z1403,Z1403⟩,⟨(R u100 Z2683 100),Z7133,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3694⟩,⟨⟨Z710,(R (R Z5318 u38 38) u102 102),Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6402,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7274 u82 82) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4885 u106 106) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1016,Z1016⟩,⟨(R u108 (R u107 Z2218 107) 108),Z6769,(R u108 (R u107 Z2218 107) 108),(R u108 (R u107 Z2218 107) 108)⟩,⟨(R Z3229 u94 94),(R (R Z7563 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z281,(R (R (R Z5040 u76 76) u106 106) u124 124),Z281,Z281⟩,⟨Z1294,(R (R (R Z5813 u38 38) u102 102) u112 112),Z1294,Z1294⟩,⟨(R u113 Z2534 113),Z6992,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z7769 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z491,(R Z5204 u112 112),Z491,Z491⟩,⟨(R (R Z1444 u76 76) u124 124),Z6131,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u113 (R u85 Z2744 85) 113),(R Z7176 u82 82),(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,Z3764⟩,⟨⟨(R u79 Z743 79),(R Z5350 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z6522 u94 94),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R u113 Z2958 113),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4612 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4926 u76 76) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1071 u81 81) 85),(R (R Z5659 u96 96) u112 112),(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z2340,(R (R Z6803 u24 24) u88 88),Z2340,Z2340⟩,⟨(R u127 Z3259 127),Z7631,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z5081 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1317,(R (R Z5864 u112 112) u124 124),Z1317,Z1317⟩,⟨(R u113 Z2569 113),(R Z7050 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3589,Z7837,Z3589,Z3589⟩⟩,⟨⟨Z579,(R Z5243 u112 112),Z579,Z579⟩,⟨Z1507,(R Z6194 u82 82),Z1507,Z1507⟩,⟨Z2794,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2794,Z2794⟩,Z3829⟩,⟨⟨(R u15 Z766 15),(R (R Z5387 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),Z6607,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7499 u24 24) u88 88),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,(R (R Z4747 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4955 u76 76) u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u85 Z1168 85),(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z2367,(R Z6863 u104 104),Z2367,Z2367⟩,⟨Z3317,Z7677,Z3317,Z3317⟩⟩,⟨⟨Z390,(R Z5125 u124 124),Z390,Z390⟩,⟨Z1376,Z5999,Z1376,Z1376⟩,⟨(R u113 Z2624 113),Z7098,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3637⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5283 u38 38) u102 102) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6366 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2846 127),(R (R Z7244 u82 82) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3875⟩,⟨⟨Z934,(R (R Z5462 u96 96) u124 124),Z934,Z934⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6714 u82 82),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z3128 63),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4852 u96 96) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z978,(R (R (R Z5552 u38 38) u102 102) u106 106),Z978,Z978⟩,⟨Z2142,(R Z6751 u82 82),Z2142,Z2142⟩,⟨Z3208,(R (R Z7544 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1280,(R (R Z5793 u38 38) u102 102),Z1280,Z1280⟩,⟨(R u49 Z2510 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3401,Z7747,Z3401,Z3401⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5164 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z6091,Z1407,Z1407⟩,⟨(R u100 Z2692 100),Z7144,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3703⟩,⟨⟨(R Z720 u94 94),Z5327,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6434,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2912,(R Z7279 u82 82),Z2912,Z2912⟩,(R (R Z4480 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4905 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1020 u82 82),(R Z5607 u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6775,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u63 Z3241 63),(R Z7567 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z290,Z5057,Z290,Z290⟩,⟨Z1298,(R Z5818 u106 106),Z1298,Z1298⟩,⟨Z2541,(R Z7018 u104 104),Z2541,Z2541⟩,⟨Z3495,(R Z7780 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5208,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1468 u21 21),Z6155,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2768,(R Z7185 u82 82),Z2768,Z2768⟩,Z3787⟩,⟨⟨(R u79 Z748 79),(R Z5356 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1847 100),(R Z6542 u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2977,(R Z7336 u104 104),Z2977,Z2977⟩,Z4648⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4934 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,(R (R Z5672 u38 38) u102 102),Z1076,Z1076⟩,⟨(R Z2345 u111 111),Z6817,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3265 63),(R Z7642 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5093 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5939,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 Z2575 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3602,Z7851,Z3602,Z3602⟩⟩,⟨⟨(R Z591 u44 44),(R Z5254 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1511,(R Z6219 u82 82),Z1511,Z1511⟩,⟨(R Z2802 u102 102),(R Z7218 u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3847⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5394,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1918 u102 102),Z6659,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3025 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4754⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1235,(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),Z1235,Z1235⟩,⟨(R Z2373 u38 38),(R Z6868 u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3327,(R Z7693 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5134 u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1390,Z6023,Z1390,Z1390⟩,⟨(R u113 Z2636 113),(R Z7107 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨Z689,Z5289,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2852 127),(R Z7253 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4056 u76 76)⟩,⟨⟨Z949,(R Z5510 u96 96),Z949,Z949⟩,⟨Z2040,Z6722,Z2040,Z2040⟩,⟨(R u127 Z3153 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4788 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4815 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,(R Z5528 u112 112),Z961,Z961⟩,⟨(R Z2055 u36 36),(R (R Z6734 u24 24) u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3165 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4980 u76 76) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1259,(R (R Z5737 u96 96) u106 106),Z1259,Z1259⟩,⟨(R (R Z2398 u102 102) u112 112),Z6881,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3359,(R (R Z7705 u94 94) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5141 u96 96) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1396,(R (R Z6047 u24 24) u88 88),Z1396,Z1396⟩,⟨(R Z2668 u36 36),Z7116,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3661⟩,⟨⟨Z694,(R Z5303 u112 112),Z694,Z694⟩,⟨(R Z1631 u24 24),(R (R Z6387 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2881 u24 24),(R Z7261 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R (R Z5558 u38 38) u102 102),Z986,Z986⟩,⟨Z2153,(R Z6760 u82 82),Z2153,Z2153⟩,⟨Z3217,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1287 u81 81),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2525 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,Z7756,Z3420,Z3420⟩⟩,⟨⟨Z475,(R Z5189 u112 112),Z475,Z475⟩,⟨Z1412,Z6107,Z1412,Z1412⟩,⟨(R u113 Z2727 113),Z7162,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3756⟩,⟨⟨(R u15 Z730 15),(R Z5336 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1786 u36 36) u43 43),Z6470,(R (R Z1786 u36 36) u43 43),(R (R Z1786 u36 36) u43 43)⟩,⟨(R u113 Z2943 113),(R Z7291 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4540 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4917 u76 76) u112 112),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u85 Z1053 85),(R Z5635 u106 106),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z2326,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2326,Z2326⟩,⟨(R u127 Z3249 127),Z7591,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z5069 u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1303,(R Z5834 u112 112),Z1303,Z1303⟩,⟨(R u49 Z2546 49),(R Z7041 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,Z7807,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5226 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1496 u94 94),Z6166,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2778 u38 38),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3799⟩,⟨⟨(R u15 Z759 15),(R (R Z5366 u96 96) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6562,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2990,Z7392,Z2990,Z2990⟩,(R (R Z4716 u112 112) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z4941 u76 76) u96 96),Z141,Z141⟩,⟨(R (R Z1100 u21 21) u24 24),(R (R Z5679 u38 38) u102 102),(R (R Z1100 u21 21) u24 24),(R (R Z1100 u21 21) u24 24)⟩,⟨Z2352,(R Z6835 u94 94),Z2352,Z2352⟩,⟨(R u63 Z3270 63),Z7650,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z349,Z5107,Z349,Z349⟩,⟨Z1363,(R (R Z5974 u24 24) u88 88),Z1363,Z1363⟩,⟨(R u49 Z2597 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3617⟩,⟨⟨(R u79 Z646 79),(R (R Z5266 u96 96) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R (R Z6238 u24 24) u88 88),Z1516,Z1516⟩,⟨(R u63 Z2814 63),(R (R Z7227 u82 82) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3860⟩,⟨⟨Z885,(R Z5402 u106 106),Z885,Z885⟩,⟨Z1977,Z6691,Z1977,Z1977⟩,⟨(R u127 (R u107 Z3063 107) 127),(R (R Z7510 u24 24) u88 88),(R u127 (R u107 Z3063 107) 127),(R u127 (R u107 Z3063 107) 127)⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4827 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u81 81),(R Z5534 u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2108,(R Z6741 u104 104),Z2108,Z2108⟩,⟨Z3194,(R (R Z7535 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4989 u76 76) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1265,(R (R Z5749 u96 96) u112 112),Z1265,Z1265⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6897,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R (R Z7717 u94 94) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z437 65),(R Z5147 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,Z6062,Z1400,Z1400⟩,⟨(R Z2673 u36 36),(R Z7126 u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3690⟩,⟨⟨Z704,Z5311,Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6395 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2896,(R Z7270 u82 82),Z2896,Z2896⟩,(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4875 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R Z5577 u112 112),Z1004,Z1004⟩,⟨(R Z2160 u44 44),(R (R Z6765 u24 24) u88 88),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3226 u94 94),(R (R Z7556 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z5032 u76 76) u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1291,(R (R Z5810 u38 38) u102 102),Z1291,Z1291⟩,⟨(R u113 Z2530 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,Z7766,Z3452,Z3452⟩⟩,⟨⟨Z483,Z5196,Z483,Z483⟩,⟨(R (R Z1441 u76 76) u96 96),Z6119,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u113 Z2738 113),Z7170,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3761⟩,⟨⟨(R u15 Z737 15),(R (R Z5343 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z6499 u94 94),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R u113 Z2953 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R (R Z4596 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4923 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1064 85),(R Z5650 u124 124),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z2331,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2331,Z2331⟩,⟨(R u127 Z3254 127),(R Z7617 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z309 15),Z5076,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1307,(R (R (R Z5848 u106 106) u112 112) u124 124),Z1307,Z1307⟩,⟨(R u49 Z2550 49),(R (R Z7046 u82 82) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3575,(R Z7827 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z5234,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1504,(R Z6182 u82 82),Z1504,Z1504⟩,⟨Z2788,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2788,Z2788⟩,Z3813⟩,⟨⟨(R u15 Z763 15),(R (R Z5382 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6587,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7491 u24 24) u88 88),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4950 u76 76) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1153 u21 21) u24 24),(R Z5704 u112 112),(R (R Z1153 u21 21) u24 24),(R (R Z1153 u21 21) u24 24)⟩,⟨Z2360,Z6844,Z2360,Z2360⟩,⟨(R u63 Z3274 63),(R Z7672 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z5116 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1370,Z5991,Z1370,Z1370⟩,⟨(R u113 Z2621 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3632⟩,⟨⟨(R u79 Z657 79),(R (R Z5280 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R (R Z6361 u24 24) u88 88),Z1520,Z1520⟩,⟨(R u127 Z2837 127),(R Z7235 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3866⟩,⟨⟨Z889,(R Z5417 u124 124),Z889,Z889⟩,⟨(R (R Z2024 u104 104) u111 111),Z6706,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3096 u44 44),(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4775 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4840 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,(R (R Z5540 u96 96) u124 124),Z972,Z972⟩,⟨Z2128,Z6747,Z2128,Z2128⟩,⟨Z3198,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1273,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1273,Z1273⟩,⟨Z2478,(R Z6914 u82 82),Z2478,Z2478⟩,⟨Z3394,(R Z7728 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,Z6078,Z1404,Z1404⟩,⟨(R u100 Z2685 100),Z7136,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3696⟩,⟨⟨Z712,(R Z5323 u112 112),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6406 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7275 u82 82) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,(R (R Z4436 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4886 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5604 u96 96) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6770,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u63 Z3233 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z284,(R (R Z5047 u76 76) u112 112),Z284,Z284⟩,⟨Z1295,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1295,Z1295⟩,⟨(R u113 Z2535 113),(R Z6994 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,(R Z7776 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z502,Z5205,Z502,Z502⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z6135,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 (R u85 Z2745 85) 113),(R (R Z7177 u82 82) u94 94),(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,Z3765⟩,⟨⟨(R u79 Z744 79),Z5351,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u107 (R u100 Z1800 100) 107),(R Z6523 u94 94),(R u107 (R u100 Z1800 100) 107),(R u107 (R u100 Z1800 100) 107)⟩,⟨Z2961,(R (R Z7317 u24 24) u88 88),Z2961,Z2961⟩,(R (R (R Z4616 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1072 u81 81) 85),(R Z5660 u96 96),(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨(R Z2342 u111 111),(R (R Z6804 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3261 127),(R Z7633 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z5084 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1318,(R Z5868 u124 124),Z1318,Z1318⟩,⟨(R u113 Z2570 113),(R Z7051 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3591,Z7839,Z3591,Z3591⟩⟩,⟨⟨(R Z588 u44 44),(R Z5245 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1508,(R Z6199 u82 82),Z1508,Z1508⟩,⟨Z2797,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2797,Z2797⟩,Z3830⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),Z6615,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z3016 u106 106),(R (R (R Z7501 u24 24) u88 88) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z4957 u38 38) u76 76) u102 102),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u85 Z1171 85),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R Z2369 u38 38),(R Z6865 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3318,Z7685,Z3318,Z3318⟩⟩,⟨⟨(R Z400 u88 88),(R Z5127 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1381,Z6007,Z1381,Z1381⟩,⟨(R u113 Z2632 113),(R Z7100 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3639⟩,⟨⟨Z669,(R (R Z5284 u38 38) u102 102),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6367 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2847 127),(R (R Z7245 u82 82) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3880⟩,⟨⟨Z941,(R (R (R Z5474 u38 38) u102 102) u106 106),Z941,Z941⟩,⟨(R Z2029 u111 111),(R (R Z6717 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3140 63),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4782 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4855 u96 96) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,(R (R Z5554 u38 38) u102 102),Z979,Z979⟩,⟨Z2143,(R Z6752 u82 82),Z2143,Z2143⟩,⟨Z3209,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R (R Z5011 u76 76) u96 96),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R Z1282 u81 81),(R (R (R Z5794 u38 38) u102 102) u124 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u49 Z2514 49),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3405,(R Z7748 u104 104),Z3405,Z3405⟩⟩,⟨⟨Z455,(R Z5168 u112 112),Z455,Z455⟩,⟨Z1408,Z6094,Z1408,Z1408⟩,⟨(R Z2695 u124 124),(R Z7154 u104 104),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3710⟩,⟨⟨(R Z721 u94 94),Z5328,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6438,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R Z7282 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4500 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4908 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1021 u88 88),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u107 Z2229 107),Z6776,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u63 Z3242 63),(R Z7571 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z294,Z5059,Z294,Z294⟩,⟨Z1299,(R (R Z5819 u106 106) u112 112),Z1299,Z1299⟩,⟨(R u49 Z2542 49),Z7032,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R Z7781 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5213 u38 38) u102 102),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1470,Z6158,Z1470,Z1470⟩,⟨(R Z2774 u38 38),(R Z7186 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3791⟩,⟨⟨(R u79 Z749 79),(R Z5359 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1848 100),Z6547,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2978,Z7340,Z2978,Z2978⟩,(R (R Z4660 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4935 u76 76) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1093,Z1093⟩,⟨(R Z2347 u111 111),(R Z6818 u94 94),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3266 63),Z7643,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z341 79),Z5094,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5955,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2593 u82 82),(R (R Z7083 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3613⟩,⟨⟨Z618,(R (R (R Z5259 u38 38) u96 96) u102 102),Z618,Z618⟩,⟨Z1512,(R Z6222 u82 82),Z1512,Z1512⟩,⟨(R Z2803 u102 102),(R Z7219 u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5395 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z6662,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 (R u107 Z3056 107) 127),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u127 (R u107 Z3056 107) 127),(R u127 (R u107 Z3056 107) 127)⟩,Z4756⟩⟩,⟨⟨⟨Z179,(R Z4971 u76 76),Z179,Z179⟩,⟨Z1236,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1236,Z1236⟩,⟨Z2384,Z6870,Z2384,Z2384⟩,⟨Z3351,(R Z7696 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5135,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1392,Z6026,Z1392,Z1392⟩,⟨Z2645,Z7108,Z2645,Z2645⟩,Z3645⟩,⟨⟨Z690,(R (R Z5294 u106 106) u112 112),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2855,(R Z7254 u82 82),Z2855,Z2855⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨Z950,(R Z5519 u124 124),Z950,Z950⟩,⟨Z2050,Z6727,Z2050,Z2050⟩,⟨(R u127 Z3154 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4790 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30983 ok30983)
