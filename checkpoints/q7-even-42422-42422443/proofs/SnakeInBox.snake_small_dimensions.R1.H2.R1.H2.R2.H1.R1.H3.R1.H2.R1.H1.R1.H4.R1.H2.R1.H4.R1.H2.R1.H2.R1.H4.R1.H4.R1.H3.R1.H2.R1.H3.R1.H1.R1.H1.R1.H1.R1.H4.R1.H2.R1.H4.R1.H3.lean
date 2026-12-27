import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s12990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 108858899480612) (lf 57349) (lf 57349)) (lf 66524816023577) (lf 3285391) (lf 1135020364117164072)) (node (node (lf 12013756563) (lf 7248609340) (lf 12013756563) (lf 12013756563)) (lf 1777863) (lf 3539285) (lf 9150449851752004452406)) (node (lf 1237135) (lf 16980336797) (lf 105557411561496) (lf 105014501474342)) (node (lf 12886327440) (lf 113643749955258445950943288) (lf 9150404801462079504412) (lf 828743699055018004))) (node (node (node (lf 4765048839) (lf 91266444918822) (lf 4765048839) (lf 4765048839)) (lf 1126004372998078634) (lf 3440925) (lf 1080962874132037676)) (node (lf 5838675991) (lf 5302214727) (lf 3260781) (lf 9150548936441364922432)) (node (lf 319523) (lf 6912794663) (lf 95662612267032) (lf 115456506323026)) (node (lf 64325255864371) (lf 16980599003) (lf 1116978477548535836) (lf 828743702544842772))) (node (node (node (lf 1171595) (lf 93466273841194) (lf 1171595) (lf 1171595)) (lf 68723839311901) (lf 3522863) (lf 136347495530540)) (node (lf 1946378251) (lf 14363025554) (lf 3219847) (lf 9298276037806919712880)) (node (lf 57727112241189) (lf 13429734148749316948012) (lf 113254932774936) (lf 74773770305544)) (node (lf 64324987297813) (lf 1007727) (lf 119852807585832) (lf 945837292856688660))) (node (node (node (lf 13892722831) (lf 972878681830260792) (lf 13892722831) (lf 13892722831)) (lf 96718788228421268288241696) (lf 3211591) (lf 6863008549512073887796)) (node (lf 10537361557) (lf 1777753) (lf 1080943082922639376) (lf 12818284580)) (node (lf 59927477723179) (lf 8389566579) (lf 819740897712635932) (lf 891787497708158984)) (node (lf 1515577) (lf 8658034801) (lf 102259682132008) (lf 828760191729549348)))) (node (node (node (node (lf 548869) (lf 111057922768932) (lf 548869) (lf 548869)) (lf 136902151184567) (lf 3375377) (lf 1117012562409111592)) (node (node (lf 29139004497941) (lf 909835984165224518) (lf 29139004497941) (lf 29139004497941)) (lf 1663051) (lf 3359067) (lf 9150449853951027707962)) (node (lf 2214830097) (lf 778327) (lf 136347495235608) (lf 6980100156)) (node (lf 16107700368) (lf 113643749955257345633878072) (lf 9150422815860589019164) (lf 81371108507668))) (node (node (node (lf 11208417415) (lf 7969822195638356869162) (lf 11208417415) (lf 11208417415)) (lf 35738222026797) (lf 3178789) (lf 864793387331960876)) (node (lf 12282159239) (lf 130855776862350) (lf 3441009) (lf 9298276011418640646208)) (node (lf 10773096719422698307588) (lf 1621357445551800360) (lf 1116991671687872536) (lf 7785480287)) (node (lf 29140480991253) (lf 68727329366077) (lf 9150548916650155622428) (lf 945837291111677972))) (node (node (node (lf 11476787339) (lf 828760195756130354) (lf 11476787339) (lf 11476787339)) (lf 68723570745373) (lf 3506487) (lf 1117005965339246636)) (node (lf 12550643867) (lf 5973368853) (lf 3473789) (lf 891787499385962504)) (node (lf 31338833158153) (lf 7584210991) (lf 136347495530520) (lf 6789149491433807593480)) (node (lf 12148162708) (lf 2105595) (lf 95662612267048) (lf 765703198936973348))) (node (node (node (lf 1224996691971784712) (lf 945864778902454332) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 17248559289) (lf 3342663) (lf 9298023803242437673012)) (node (lf 778273) (lf 8120901657) (lf 7600869285471334072336) (lf 7248535588)) (node (lf 11142328850567594852390) (lf 8389566517) (lf 927827290380140572) (lf 74773770502152)) (node (lf 66524816023607) (lf 17249050865) (lf 1080969471201902632) (lf 101159096746020)))) (node (node (node (node (lf 1204363) (lf 118754504278052) (lf 1204363) (lf 1204363)) (lf 136352328261814) (lf 3277077) (lf 810743593928343596)) (node (node (lf 83417800140907063963435012) (lf 108859436662854) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 99740291233316286277107722) (lf 3162467) (lf 9298239979323086733370)) (node (lf 4362346513) (lf 17181638816) (lf 5100634136) (lf 108859436556358)) (node (lf 102816619602099) (lf 136905708208312) (lf 7896071240443822080028) (lf 765693304540315668))) (node (node (node (lf 1122313) (lf 93465736609834) (lf 1122313) (lf 1122313)) (lf 33539064438813) (lf 3309861) (lf 105558217064492)) (node (lf 31337759285257) (lf 7583932433) (lf 3252619) (lf 1135024762163740748)) (node (lf 30239724216359) (lf 7315742763) (lf 102259682131992) (lf 666607518889443336)) (node (lf 33538930286613) (lf 14020102025499227553852) (lf 95660598984744) (lf 81371645575188))) (node (node (node (lf 10470162570) (lf 972878680487854136) (lf 10470162570) (lf 10470162570)) (lf 516143) (lf 3350935) (lf 1080983764853276716)) (node (lf 14698111115) (lf 1531287650886631444) (lf 3383707) (lf 74774039224328)) (node (lf 10920940896786378440740) (lf 16040714415) (lf 864776894657396764) (lf 765686707470549000)) (node (lf 93696104730989123407757334) (lf 2056439) (lf 98961147199528) (lf 91266713174052))) (node (node (node (lf 1204243) (lf 945866977925742652) (lf 1204243) (lf 1204243)) (lf 680003) (lf 3490125) (lf 1135006070465986612)) (node (lf 778255) (lf 1794139) (lf 85764859985944) (lf 860288695038050342)) (node (lf 16040452267) (lf 7986667575) (lf 1116978477548273692) (lf 891787500795248648)) (node (lf 35737953542185) (lf 2105593) (lf 117653516156968) (lf 101162854842404)))) (node (node (node (node (lf 2483200005) (lf 765703203097755686) (lf 2483200005) (lf 2483200005)) (lf 102816351084699) (lf 3490073) (lf 864790088797028396)) (node (node (lf 98966516703378) (lf 111058459885642) (lf 98966516703378) (lf 98966516703378)) (lf 14631395466) (lf 3309929) (lf 1135012667535753280)) (node (lf 12953329809) (lf 942147) (lf 131948911886360) (lf 111058459811914)) (node (lf 102266796662930) (lf 8389615723) (lf 927827290380402716) (lf 801722104512135188))) (node (node (node (lf 9740061028098951421956) (lf 945849387216158762) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 35738221977629) (lf 3162411) (lf 1080969471201902636)) (node (lf 84628054144109948558278664) (lf 184725470298128) (lf 3449251) (lf 1135043453861691468)) (node (lf 11678310534) (lf 62129722466349) (lf 963875879145439256) (lf 828737101985251336)) (node (lf 64325255864341) (lf 1056891) (lf 105557411594280) (lf 909808495569223700))) (node (node (node (lf 3154255887) (lf 7969885253729721565240) (lf 3154255887) (lf 3154255887)) (lf 1564847) (lf 3506497) (lf 1135043453861691436)) (node (lf 10478020867438799962132) (lf 103367511432038939215052822) (lf 79169937670160) (lf 81370840555540)) (node (lf 11678343306) (lf 17181843694) (lf 1116978477548240924) (lf 828737102253850632)) (node (lf 101717107859607) (lf 1153058960071049406) (lf 864791188308672552) (lf 945849385739436068))) (node (node (node (lf 12013707411) (lf 115455969345596) (lf 12013707411) (lf 12013707411)) (lf 12027736550504384708614) (lf 3293521) (lf 9150566944242804670516)) (node (lf 1319055) (lf 14698569883) (lf 1134992876326060056) (lf 945860936248999974)) (node (lf 12953444497) (lf 2039929) (lf 7084360458003596869660) (lf 74774039298056)) (node (lf 66524279119913) (lf 2105537) (lf 138546787221544) (lf 6979813412))))) (node (node (node (node (node (lf 90117) (lf 108859436351524) (lf 90117) (lf 90117)) (lf 66524279021593) (lf 3211529) (lf 1080981565829988392)) (node (node (lf 14161240211) (lf 7785480252) (lf 14161240211) (lf 14161240211)) (lf 1630345) (lf 3359063) (lf 864793388137316410)) (node (lf 1564815) (lf 2072733) (lf 5100601368) (lf 909820589593149482)) (node (lf 16107700398) (lf 113643749955258445950812216) (lf 7084387479601361141788) (lf 81367887282196))) (node (node (node (lf 11208302727) (lf 91266713354278) (lf 11208302727) (lf 11208302727)) (lf 1126004372998078618) (lf 3490077) (lf 1116991671687872556)) (node (lf 5838921751) (lf 130855776895174) (lf 3342701) (lf 9298122889031309770816)) (node (lf 352291) (lf 66527500754985) (lf 837768490630152216) (lf 118754504335448)) (node (lf 33538661834789) (lf 16980598971) (lf 1134992876326453276) (lf 828743703081713684))) (node (node (node (lf 1269899) (lf 828760191998033970) (lf 1269899) (lf 1269899)) (lf 33538661785629) (lf 3162419) (lf 138546787221548)) (node (lf 3959660571) (lf 14631461010) (lf 3391869) (lf 74773166325768)) (node (lf 31338833174537) (lf 13429788191944845393964) (lf 117653516156952) (lf 74774038741000)) (node (lf 101716973740181) (lf 974959) (lf 131948911886376) (lf 81371109064724))) (node (node (node (lf 13892706439) (lf 972878682367131704) (lf 13892706439) (lf 13892706439)) (lf 11806492703664705601568) (lf 3227975) (lf 7084387492795500675124)) (node (lf 1286299) (lf 8120901719) (lf 1116971880478474256) (lf 108858027065380)) (node (lf 59927477723173) (lf 8389599349) (lf 837755296490553372) (lf 909801896486076424)) (node (lf 31339772813337) (lf 8658034753) (lf 927843783054671912) (lf 97860561813540)))) (node (node (node (node (lf 90119) (lf 111058459639844) (lf 90119) (lf 90119)) (lf 136902151184565) (lf 3408145) (lf 1117024657037197352)) (node (node (lf 1946361877) (lf 945864780378947654) (lf 1946361877) (lf 1946361877)) (lf 50033081294923) (lf 3490139) (lf 9298023806540972556346)) (node (lf 4362346525) (lf 778319) (lf 95660598984728) (lf 909835982755938374)) (node (lf 1466419) (lf 140754200477912) (lf 9297996768450533867548) (lf 81371645378580))) (node (node (node (lf 13355901063) (lf 891806189405831210) (lf 13355901063) (lf 13355901063)) (lf 35738222026781) (lf 3195173) (lf 102259682132012)) (node (lf 14429642887) (lf 7583948877) (lf 3457393) (lf 1080977167783411788)) (node (lf 10773132748219717271556) (lf 1621361843598311464) (lf 864791188308672536) (lf 7785513055)) (node (lf 64324987412517) (lf 14020102025499227619436) (lf 9298122869240100470812) (lf 972858889278554132))) (node (node (node (lf 13624500363) (lf 97863514685490) (lf 13624500363) (lf 13624500363)) (lf 532543) (lf 3522871) (lf 1080981565829988396)) (node (lf 12550627475) (lf 7852417045) (lf 3506557) (lf 909801897895477256)) (node (lf 57728185999397) (lf 7449731119) (lf 138546787221528) (lf 747672308961034248)) (node (lf 12349513876) (lf 2105591) (lf 927837185984806952) (lf 828753594659684388))) (node (node (node (lf 1187983) (lf 108858631045180) (lf 1187983) (lf 1187983)) (lf 1153027620231119008) (lf 3162443) (lf 927840484519936052)) (node (lf 221207) (lf 1777879) (lf 8855247882485865283600) (lf 7785406500)) (node (lf 11142328850567594852366) (lf 13724936103172250681396) (lf 963856087935975452) (lf 74774038937608)) (node (lf 31339772715033) (lf 2105597) (lf 1116998268757737512) (lf 972878680487821348)))) (node (node (node (node (lf 9799024774) (lf 7248609316) (lf 9799024774) (lf 9799024774)) (lf 136352328261812) (lf 3375385) (lf 963865983540641836)) (node (node (lf 98966516703378) (lf 945866979402203210) (lf 98966516703378) (lf 98966516703378)) (lf 99740291233317385788735498) (lf 3342691) (lf 9298276008120105762874)) (node (lf 10805813393) (lf 876647) (lf 113254932512792) (lf 972888576562495562)) (node (lf 102266796671155) (lf 1153058410315055288) (lf 8855301932278463594524) (lf 765693307761541140))) (node (node (node (lf 22541666230281) (lf 7748524317148222898218) (lf 22541666230281) (lf 22541666230281)) (lf 68723570860077) (lf 3326245) (lf 927847081589604396)) (node (lf 48929945329673) (lf 184725470298188) (lf 3375481) (lf 1135026961187029068)) (node (lf 88859811084653856798556166) (lf 7181262891) (lf 1135009369000722456) (lf 666607519426314248)) (node (lf 64325524332597) (lf 14020088513050675347516) (lf 98959536521256) (lf 7453376399873705295892))) (node (node (node (lf 1179786) (lf 101162049568824) (lf 1179786) (lf 1179786)) (lf 1581247) (lf 3375425) (lf 1117012562409111596)) (node (lf 14698373275) (lf 1761367) (lf 3408255) (lf 74774576095240)) (node (lf 32438747504683) (lf 1974385) (lf 85767007567900) (lf 765686710423339016)) (node (lf 101717107957927) (lf 2056431) (lf 927840484519739432) (lf 828755793682972708))) (node (node (node (lf 5570207763) (lf 111057654333500) (lf 5570207763) (lf 5570207763)) (lf 1630279) (lf 3178833) (lf 8855364995867386429492)) (node (lf 86441664369572614215221262) (lf 12765696389844703002698) (lf 864776894657298456) (lf 105014501015590)) (node (lf 11745419407) (lf 16712130775) (lf 1134992876326191132) (lf 909801899304763400)) (node (lf 35737953542169) (lf 17249018049) (lf 119852807847976) (lf 108856349261860)))) (node (node (node (node (lf 1105927) (lf 7969822193439333613606) (lf 1105927) (lf 1105927)) (lf 138001260109979) (lf 3522841) (lf 98961147199532)) (node (node (lf 12080873621) (lf 111058459918410) (lf 12080873621) (lf 12080873621)) (lf 7315497035) (lf 3178861) (lf 8043708263219759530048)) (node (lf 1319057) (lf 13060808272824844697634) (lf 136347495268376) (lf 972892974609006674)) (node (lf 1482805) (lf 8389615707) (lf 963856087936237596) (lf 801722105317441556))) (node (node (node (lf 9664798854) (lf 945849387484594218) (lf 9664798854) (lf 9664798854)) (lf 68723839311925) (lf 3391789) (lf 1116998268757737516)) (node (lf 84628054252200188107210772) (lf 6107619411) (lf 3506553) (lf 9150666037728258162766)) (node (lf 12215181446) (lf 68726792233005) (lf 1080969471201902616) (lf 74770817515528)) (node (lf 33538661720085) (lf 1056887) (lf 5100634152) (lf 909808495837659156))) (node (node (node (lf 5301739535) (lf 7969903268128231079992) (lf 5301739535) (lf 5301739535)) (lf 1581121) (lf 3522881) (lf 6715425586424339398702)) (node (lf 1279055281669775386) (lf 119311441748119) (lf 702640709660016656) (lf 81371108990996)) (node (lf 102266259726474) (lf 7852679251) (lf 1134992876326158364) (lf 7969822176946659196936)) (node (lf 100617327796375) (lf 8658067577) (lf 927841584031383592) (lf 972870983906312228))) (node (node (node (lf 14161191059) (lf 118754235842620) (lf 14161191059) (lf 14161191059)) (lf 14430101703) (lf 3277139) (lf 9150666023434607001652)) (node (lf 1269911) (lf 1126020317460381850) (lf 2953117720) (lf 972882534013272102)) (node (lf 16174817455) (lf 66528306077785) (lf 8855247889082935050268) (lf 74774576201736)) (node (lf 66524279119897) (lf 3187075) (lf 981897974504865832) (lf 7248248868))))) (node (node (node (node (node (lf 155653) (lf 945866977925742628) (lf 155653) (lf 155653)) (lf 106115288719541) (lf 3293449) (lf 1117010363385823272)) (node (node (lf 14161436819) (lf 7785513020) (lf 14161436819) (lf 14161436819)) (lf 1777801) (lf 3424599) (lf 7600923351756606799930)) (node (lf 855771900466610318) (lf 16913219740) (lf 113254932480024) (lf 111057050353724)) (node (lf 16107552912) (lf 113643491687329514818043960) (lf 837755297698627612) (lf 909808493555646484))) (node (node (node (lf 11208351879) (lf 91266713714726) (lf 11208351879) (lf 11208351879)) (lf 1126004372998013082) (lf 3522845) (lf 1135006070465789996)) (node (lf 12282159251) (lf 113813011087502) (lf 3285391) (lf 9150666030031676768320)) (node (lf 29140078370853) (lf 66528037642281) (lf 864790088797028376) (lf 118755041206360)) (node (lf 33538661834773) (lf 16846119099) (lf 9150512887853136592924) (lf 891794094777925652))) (node (node (node (lf 1400971) (lf 7969822200036403380274) (lf 1400971) (lf 1400971)) (lf 68723570810925) (lf 3359031) (lf 963883575726948396)) (node (lf 6107144219) (lf 119861130453138) (lf 3416479) (lf 860278797419986952)) (node (lf 57728185999399) (lf 1957999) (lf 119852807847960) (lf 74774575611912)) (node (lf 101167217918100) (lf 909407) (lf 136347495268392) (lf 81371645935636))) (node (node (node (lf 13892968591) (lf 101162318364728) (lf 13892968591) (lf 13892968591)) (lf 11806492703664705568800) (lf 3260743) (lf 9150422829054728552500)) (node (lf 1286293) (lf 5973401625) (lf 1080943082922672144) (lf 111057050353700)) (node (lf 1351139265865949220) (lf 68727597867061) (lf 864776894657429532) (lf 945830694041911304)) (node (lf 35737953558569) (lf 8657969217) (lf 1080966172666970152) (lf 97863514603556)))) (node (node (node (node (lf 1138823) (lf 115455700910116) (lf 1138823) (lf 1138823)) (lf 105565532897460) (lf 3440913) (lf 1135039055815114792)) (node (node (lf 3556974613) (lf 945864780647383110) (lf 3556974613) (lf 3556974613)) (lf 99740291233317385855918146) (lf 3318163) (lf 9298086856935755857978)) (node (lf 2214797329) (lf 2105561) (lf 98959536521240) (lf 972886377539240006)) (node (lf 32439284441139) (lf 140754200477880) (lf 864776895462899740) (lf 747678906030800916))) (node (node (node (lf 13356032135) (lf 972870983906459690) (lf 13356032135) (lf 13356032135)) (lf 68723839311931) (lf 3227941) (lf 1080966172666970156)) (node (lf 14429905047) (lf 5302231057) (lf 3482023) (lf 1080981565829988428)) (node (lf 10773132750418740527108) (lf 1621361844068098088) (lf 100060658843672) (lf 666607515668217864)) (node (lf 64324987412501) (lf 114852675792889672658419772) (lf 9298239962830412316700) (lf 81370840268820))) (node (node (node (lf 10537279627) (lf 97864319991858) (lf 10537279627) (lf 10537279627)) (lf 516155) (lf 3473723) (lf 1117010363385823276)) (node (lf 14698111123) (lf 7852466197) (lf 3539325) (lf 945830694914506760)) (node (lf 57727112224777) (lf 16175194319) (lf 1117024657037197336) (lf 747672311913824264)) (node (lf 1499191) (lf 2105583) (lf 1080959575597105192) (lf 91263491948580))) (node (node (node (lf 1187977) (lf 108858899480636) (lf 1187977) (lf 1187977)) (lf 581699) (lf 3195211) (lf 1080962874132234292)) (node (lf 778267) (lf 16711885015) (lf 9150395787665754980368) (lf 860280998456541222)) (node (lf 11142328850567594819598) (lf 8121147479) (lf 981870486713892892) (lf 74774575808520)) (node (lf 66524279136297) (lf 17249050817) (lf 1135012667535654952) (lf 101162049536036)))) (node (node (node (node (lf 1409359877) (lf 7785480228) (lf 1409359877) (lf 1409359877)) (lf 94905178124558541550665754) (lf 3408153) (lf 819754091852234796)) (node (node (lf 10470203538) (lf 945866979670638666) (lf 10470203538) (lf 10470203538)) (lf 119860593516682) (lf 3178857) (lf 963875879145537600)) (node (lf 12953329821) (lf 942183) (lf 117653515894808) (lf 111063493050442)) (node (lf 100067639189650) (lf 140754200232120) (lf 9150449837458353291292) (lf 765693308298412052))) (node (node (node (lf 9740061023700435124228) (lf 891806191956049962) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 68723570860061) (lf 3162407) (lf 963875879145439276)) (node (lf 48932092846089) (lf 184723188580368) (lf 3408249) (lf 1117024657037197388)) (node (lf 88859811120682653817520134) (lf 68727060930637) (lf 105558217064472) (lf 747672307484622856)) (node (lf 31339638464533) (lf 14020102025498824900668) (lf 100059182366760) (lf 891794097328144404))) (node (node (node (lf 1278090) (lf 101162318004280) (lf 1278090) (lf 1278090)) (lf 1564859) (lf 3408193) (lf 1117024657037197356)) (node (lf 1286173) (lf 103366625961301253300994070) (lf 3539327) (lf 81370236289044)) (node (lf 90068884478223274941366282) (lf 7584194665) (lf 927827290380107804) (lf 765686710691774472)) (node (lf 101717107957911) (lf 2023663) (lf 1080962874132037672) (lf 891806189405683748))) (node (node (node (lf 10134659219) (lf 111058459639868) (lf 10134659219) (lf 10134659219)) (lf 12027736550504854511682) (lf 3211601) (lf 9150512901047276126260)) (node (lf 1319067) (lf 12765696389844703002650) (lf 85767007469592) (lf 891817740720455718)) (node (lf 131403384971407) (lf 16712130743) (lf 783712102170083356) (lf 945830695518486536)) (node (lf 66524816023605) (lf 2105585) (lf 131948912148520) (lf 111055640952868)))) (node (node (node (node (lf 2617319431) (lf 828753597881057318) (lf 2617319431) (lf 2617319431)) (lf 138001260044443) (lf 3375389) (lf 927840484519739436)) (node (node (lf 1237015) (lf 115455969525842) (lf 1237015) (lf 1237015)) (lf 182526178598986) (lf 3195245) (lf 9150512907644345892928)) (node (lf 1581217) (lf 7047274567) (lf 138546786959384) (lf 115455701016658)) (node (lf 33538930286643) (lf 8389615675) (lf 981870486714155036) (lf 828743699323617300))) (node (node (node (lf 1138699) (lf 972870985248866346) (lf 1138699) (lf 1138699)) (lf 35738221912093) (lf 3359023) (lf 1135012667535654956)) (node (lf 84628054252200188107210760) (lf 102158438020456222074355730) (lf 3539321) (lf 9298276019115222040654)) (node (lf 31338833174565) (lf 13429788193594314408012) (lf 1116998268757737496) (lf 891787497707962376)) (node (lf 64325524299813) (lf 1056863) (lf 113254932512808) (lf 909808496374530068))) (node (node (node (lf 5301985295) (lf 7969939296925250109496) (lf 5301985295) (lf 5301985295)) (lf 11806208975238779568160) (lf 3547567) (lf 9150395804158429397038)) (node (lf 1279055281468424212) (lf 135804250415303) (lf 702640711807500304) (lf 81371645861908)) (node (lf 33538124898341) (lf 7852679219) (lf 783712100156801052) (lf 828737105206640648)) (node (lf 9076653869361651925142) (lf 8658067569) (lf 1080963973643681832) (lf 93465468026916))) (node (node (node (lf 12013723795) (lf 118754504278076) (lf 12013723795) (lf 12013723795)) (lf 13893165191) (lf 3375445) (lf 9298239976024551850036)) (node (lf 1269903) (lf 2072795) (lf 98959536488472) (lf 105014501376038)) (node (lf 16174669969) (lf 66528306077753) (lf 9150395794262824747036) (lf 765693303332306964)) (node (lf 35737953443865) (lf 3219847) (lf 1080977167783411752) (lf 7785119780))))) (node (node (node (node (node (lf 286725) (lf 111057654333476) (lf 286725) (lf 286725)) (lf 136901614297269) (lf 3326217) (lf 1080983764853276712)) (node (node (lf 1220629) (lf 7748542346939895201862) (lf 1220629) (lf 1220629)) (lf 14497136776) (lf 3490135) (lf 8855301948771138011194)) (node (lf 2214830105) (lf 778331) (lf 131948911853592) (lf 12818645052)) (node (lf 131954281660560) (lf 113643749955258445145505848) (lf 8855274910680699322396) (lf 81370840072212))) (node (node (node (lf 13355835527) (lf 91267250585638) (lf 13355835527) (lf 13355835527)) (lf 35738222026805) (lf 3359007) (lf 1080963973643681836)) (node (lf 14429642899) (lf 130855776895118) (lf 3375473) (lf 9298239982621621616704)) (node (lf 10773132750418941878306) (lf 1621361844068098150) (lf 98961147199512) (lf 7248609375)) (node (lf 64325524299827) (lf 2072701) (lf 9298086840443081441308) (lf 909808493555843092))) (node (node (node (lf 1663115) (lf 828760195219259442) (lf 1663115) (lf 1663115)) (lf 68723570810909) (lf 3424567) (lf 1080977167783411756)) (node (lf 6107389979) (lf 7852466259) (lf 3441021) (lf 74773166522376)) (node (lf 57727112241161) (lf 7584211023) (lf 131948912148504) (lf 6272640657369000624136)) (node (lf 101167217918100) (lf 115457138689183988937637950) (lf 138546786959400) (lf 81371645968404))) (node (node (node (lf 1187857) (lf 101162855268408) (lf 1187857) (lf 1187857)) (lf 12953526433) (lf 3293511) (lf 9150449850652492824628)) (node (lf 270363) (lf 66526426882073) (lf 810727102864588816) (lf 118753631862820)) (node (lf 1433647) (lf 8121131061) (lf 85767007600668) (lf 972852292208787464)) (node (lf 35737953558553) (lf 17249050873) (lf 105558217064488) (lf 97864319909924)))) (node (node (node (node (lf 1204359) (lf 115455969345572) (lf 1204359) (lf 1204359)) (lf 136351858475188) (lf 3490065) (lf 1135043453861691432)) (node (node (lf 3557007381) (lf 108859436630086) (lf 3557007381) (lf 3557007381)) (lf 99740291179273090748661770) (lf 3514795) (lf 9298122885732774887482)) (node (lf 4362346521) (lf 1777825) (lf 105557411594264) (lf 108858899685446)) (node (lf 92487031301390908245950482) (lf 1153058410315055288) (lf 7600923335263932383260) (lf 747678909788897300))) (node (node (node (lf 7305658333200028598407) (lf 93465468174378) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33539064504349) (lf 3260709) (lf 1135009369000722476)) (node (lf 963870385950048390) (lf 7583948817) (lf 3277173) (lf 1117010363385823308)) (node (lf 1368103) (lf 7315742795) (lf 1116992771199516696) (lf 7453151213295266594824)) (node (lf 33538930286629) (lf 14020102025499227619388) (lf 9298275991627431346204) (lf 81371108704276))) (node (node (node (lf 10470162570) (lf 891813885987225656) (lf 10470162570) (lf 10470162570)) (lf 516151) (lf 3506491) (lf 1135024762163740716)) (node (lf 12550627467) (lf 186924762071122) (lf 3359103) (lf 972852292678778888)) (node (lf 57728185999369) (lf 16175194287) (lf 85764860084252) (lf 747672312182259720)) (node (lf 93696104730989123407855638) (lf 2105535) (lf 864790088797028392) (lf 91266444738596))) (node (node (node (lf 1319057) (lf 108859436351548) (lf 1319057) (lf 1319057)) (lf 614467) (lf 3244363) (lf 1116991671688069172)) (node (lf 188431) (lf 2040025) (lf 9298275985030361579536) (lf 860285396503117862)) (node (lf 11745452199) (lf 8121147447) (lf 1080949679992438812) (lf 7748524298456525225992)) (node (lf 66524279136281) (lf 17249018097) (lf 113254932774952) (lf 101162317971492)))) (node (node (node (node (lf 2483101701) (lf 7785512996) (lf 2483101701) (lf 2483101701)) (lf 94905178124558541550600218) (lf 3424537) (lf 837768490630152236)) (node (node (lf 12080816274) (lf 972888577166475338) (lf 12080816274) (lf 12080816274)) (lf 13826089098) (lf 3211625) (lf 1116998268757835840)) (node (lf 1319069) (lf 942187) (lf 119852807585816) (lf 111057654505546)) (node (lf 102266662445202) (lf 2056315) (lf 9298023790048298139676) (lf 801722101559345172))) (node (node (node (lf 9740061028098481635332) (lf 7748542331546732412970) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 35738221977645) (lf 3375401) (lf 981890277923356716)) (node (lf 84626873552489231146975240) (lf 1513271052682756112) (lf 3424633) (lf 1135039055815114828)) (node (lf 12215238823) (lf 68727060930605) (lf 927847081589604376) (lf 765686706262540296)) (node (lf 64325255864357) (lf 17181942010) (lf 102258474057768) (lf 891794097865015316))) (node (node (node (lf 1278096) (lf 101162854875192) (lf 1278096) (lf 1278096)) (lf 1564855) (lf 3440961) (lf 1135039055815114796)) (node (lf 1279039888305635348) (lf 103367511432038939215151126) (lf 131948912148547) (lf 972858889748545556)) (node (lf 102266259726474) (lf 13577380161132323242088) (lf 1080949679992406044) (lf 801715504489578504)) (node (lf 135802102669491) (lf 1958079) (lf 1116991671687872552) (lf 909820588183601188))) (node (node (node (lf 10403094675) (lf 115455700910140) (lf 10403094675) (lf 10403094675)) (lf 12027736546106338197510) (lf 3244369) (lf 9150548929844295155764)) (node (lf 1319063) (lf 14698569931) (lf 1116978477548142616) (lf 909832139229970470)) (node (lf 8781505959233624260750) (lf 16577650871) (lf 6862999529118679597084) (lf 945830695786921992)) (node (lf 31339638497305) (lf 17248952513) (lf 136347495530536) (lf 118753161871396)))) (node (node (node (node (lf 4764803079) (lf 891803990382575654) (lf 4764803079) (lf 4764803079)) (lf 855786745484361882) (lf 3391773) (lf 981883680853491756)) (node (node (lf 3691192343) (lf 7785513064) (lf 3691192343) (lf 3691192343)) (lf 1695823) (lf 3244397) (lf 9298086860234290741312)) (node (lf 303139) (lf 7047274535) (lf 810743593928343576) (lf 115455969452114)) (node (lf 31339638579237) (lf 8255135803) (lf 1080949679992700956) (lf 7969822183543728963604))) (node (node (node (lf 5033517067) (lf 93465736970282) (lf 5033517067) (lf 5033517067)) (lf 68723839311917) (lf 3457327) (lf 131948912148524)) (node (lf 1269787) (lf 14631485651) (lf 3187075) (lf 9150666042126304673878)) (node (lf 22542605918217) (lf 13429788193594314407980) (lf 1135012667535654936) (lf 909801896485879816)) (node (lf 64325524299797) (lf 1007735) (lf 117653515894824) (lf 945837292588253204))) (node (node (node (lf 11745239183) (lf 972878681561825336) (lf 11745239183) (lf 11745239183)) (lf 11806492703664705601592) (lf 3162439) (lf 9298239972726016966702)) (node (lf 1279055281669775380) (lf 1108004270018969750) (lf 79167790317584) (lf 105014500835364)) (node (lf 59926403964965) (lf 8121131123) (lf 810733698323677212) (lf 828737105475076104)) (node (lf 9076653868811560468630) (lf 8658067521) (lf 1116992771199516712) (lf 93465736462372))) (node (node (node (lf 14161207443) (lf 118755041148988) (lf 14161207443) (lf 14161207443)) (lf 117661570228358) (lf 3424597) (lf 9298276004821570879540)) (node (lf 1564827) (lf 1794205) (lf 100059182333976) (lf 105014501408806)) (node (lf 16174817425) (lf 66527500640313) (lf 9297969746852769595420) (lf 801722100888141844)) (node (lf 66524816023593) (lf 3252619) (lf 1117005965339246632) (lf 945864778902454308))))))
set_option maxRecDepth 524288 in
private def p12990 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19fc311833b057e21e2205c17f0a56199a1fbc40b00ae0fdc333857d10c21302206c41708ae0992205c67f0afa0fdc333810b09a61164211824101be022c29443f78afa1d6c21e81e105c20fdc17e8679018a0bac2948677020e022c050842101ad0fde1fb857d0bae188c036817f0cf619fc12483370ed61fec0a6888087ef15f4276840b07ee19fa205c8ad0cf610f4084817b0cba175c128805905fa133c33c842f060e031420480f305d6125a1fbc11d115a19ec1fb817b0cba016431182490bae09ac0f08109087a0b84267842f081a102c2948417083e02f407580da915b0ac433744d189a2216a260c3eb098109f613e82a891570bac15f48a784c6036c431c42308b105ae1a5816a89a709042694861847a188a42fc3d30449085e061839d042d21761ef885b84c60ec442cc4af08a9214605e84170819212613084bf897e02f2422c3a505f5206e04580ba8bbf0dc405182d88843108420b80ba8a5f0ec4212c4250999125e24b852889ab028405e44d387be098a268c10f0a510bce17f867907360aec1d882f308a2132a267c0330a5113062608528898b0d3c1ac440f881e1162261c04700a91306083811b06220b8417582fd0cee19e404580a1018a0aec06c8421083a121424482d7077e0bd225fc41908b112e6062839b09630aec17a44ad869605b224fc39b05e9125e0508676892712bc249428b85160bca247c117062112361a682a88077003401d448b869a0d62201c27b05bd07b60f6840288bb0b9c455442f821201a20f4c1e90a5d0af6125849e85270ccc24b4279803210ba132c24b04c905ae128816a82ab048c0aa426f84de0a4a13ac26d04e9093e136827883a3093c0e8416d84a205b2147c26f051d05a612881688257047c0954127823e049a096c11f02590986125826084bf092c12f425d8496097213bc26d04ed09c613882bc85e70c1c179445b88ba116a225c45d0895110622e84408837117420d4423891e108a238c48f08e11146247848a881f123c2074419891e1062219c4510865101e228840688f3123423c44ab895a12aa21fc4ad087d11fe25c847e890b12e424244af898a130a21dc4c508751246268849081e71344079448989a21222241c4d1090511162688444894b12942574477896211da237c4b108dd11d62608474863712fc18d43c789aa0f1a249c4d3078d124626783c68637124418d442789260c6a079c42701e5085e126821685eb0c1c17a42d786120b5a16ac30905a90b6618482d8851b09bc146422184aa088224cc2530931176612a881a842b093410a417784b205da0efc25703bd087e12a821e83bb095c0ee426b84a609aa20bc4b9082d121e2478486888f12e4223452b847e188a27fc3a30331109622e842484430e8c11044b7897212da0f4c52b0bb214040f484fe8bb308040f785d88a57080c0f681ff0a5514be2ef852e8d030214160422384aa088a011c0230075177e34081fd03ce177a340c5eb03d61a02297c52f0a12079429e48298c9a0aec329481b8746088a24cc3ed04d5101624c848d0809089612a82248feb0fd418847eb811e03623cfc061054d1d6e12983f9023a09aa24fc3df04c104ce00b813286870ea41a1443d87f210f224bc03f02a9110e25f8442887b047418841cf849e073a21ac1d310850a560238294885b134421e441f898a107a201c36f01dd0a5e023829687ff01943fa4299808e0a62077c24f02620d240b680ef03a10ff64518012842b0e7c063821487f704a4195c035052310ac09ac4c108050486090885e8267047c0de81630259048643182910eb621643f5811f029a0cac40d831f003a04cc1fd8435026a0734090812b033607040d5879f0fc22112090c42b07fa100c24b812086570a443ad87eb029a2164430832b025210b41ff849f1092216c4318851065e0d5419f432b82be22b445388288267047c214849502560d9c195412182420c7c0a3801d026600d445a8328872b0e8c1ec4391872a0f2c1c84859802e1faa424c0470532218c17b885d05961e7c0728054863322dc21643178906134420942f1829a04a2148c8b3115e22cc43087eb115a218c42c835b10ba0c6418b803d00220b0c178829b06aa0a44424834090b321843f588b3023e22b445e826f065e0a0c42c829b06aa0c741a088bf8636126c25f8490917b22bc45948bb865e0d0245cc11f037a057409648518752214245bc4b1093d22d60b3806706a60612459c06d00a522c618e8355065122be023885a915b057c0228828885f07040964411885e129420848ab81420db405e8387031f106424784ba80070a6c001400780960a5a002c007000a063a454c045114f05bc0ac409381260044451806f009d228e03b807502091fd61a882a68faf1f5c0b087f48007002400188a2831f0d740c74467891a119a23dc16f030911ae25f846a88bf0fec22f4439897e10e2230c46108d91006200847a80030024000831d04ed22961fe849688c30ff423048a3865e0a3a424c46b097e126a055c079013102a61f08382814f029c0558012814b02a40528012908700b409d42638496098a3f0c079032904a608f8128833b067442188490ffa067c426419d8fc206cc0ce81af0fcd21260d081b70fc5210e42187e19092069c0de87e090931fc40d1884890871fa442181ab10ad228601280290209) (ReplayFast.packedGroup 6 0xd5a179c4ab06ad0a262c082f30b5108be117822d04821622117c5af04561a4a10ac22f042a0a242124491892222da464c3bf095e0eaa07dc19101f6088a07bc0f706210b5603e82d484c30f9413048c787c60982343c06105490fee00b83fa8b271a9c2c982350d0d1b1611d86c483bb010c020810481f703ec0ee48c5801a0152461c65d00a922f60f788bc9183080446040f381e6104a460c2e90dfd036611e808b01b10e7e050836d05d207ec1cf418f86da02840c78386917b0f6c45e4671866e0ce433848bd820e0ba404583630ac522de2598860916b08e4212448182621202079c0c501e5036608380d904c11bfe045810f04820af406cc45708b2105c21180d88ac7027c1b786fe83e707cc02c4227844e157c1158616844f08e41138562915f0bbc24b48ad8192064411140d981b202ea453c3d3079a0eda451c56f0482195a430c3db06c60e0a203c8a301290eee1238564873f02341b386fe85eb038c02a40c7873e031c17a4389880e143404784f0870b0e241dd838490b70d8c1d7404980920562428c2c105f5212635c83670ce1124e1b480588843124c21047eb87b60d8c1da47018116037237fc18f07050fde04f83f68dfb047437dc2eb0fe91be605182d68af7022c046857a8bb30f341ea85d8880f022c046855e871b08241c64035803e067c20380348def0aec16b45d985de0e2a05fc0bf0316176237ac1910bb1073e04f81ce8de70db416c4405857a216421042df803e101426042198432041201cc01700710b56040810481ef03dc16f40e78216090415e40df818a0b5421040dd81ba039c06f40d981d60362378c2030a751bbe08788488277141c30582e70c0500b60168138805300a409d46ed866e0ce42fc436586ca020a09dc1d90275186e31283350c35102e21c8292880b101401a42c5820e102a03fc07f05891b7e25b84a88d8b0d940fa88568cff011402945d78b8617d419d860c8aa317b412485508163074c05885d685ef0b9c17b466f803219ba1cac25507290bc600b82f089a7042c269429382460a4a13cc11f04f11236030848c839f0dbc0e74027804e041233dc10f0175045608a826a8cf30a6c15086aa8cef020c33ac483096519be0da812a88cf119c2184037802a00da333c1d3032a003c2eb4665829a04aa330c04502b1101e203846882d3048c0b4465d80220252190c2a100430084190827688bb080c22e425f80f2025a0b5c05d02d5040e1f2825e8073040c01c465b838204aa112c3a501a608921cac3e9072918be03f82c087ef0dbc1fb462987aa0d62311c2ef0fe90796197835503c9185618e801f04ed000e18e80028baf074c09d457d87460eda297c01100a914ae08588a68a530f8c1c184bd08b60992276c2410c5d01ee03d809489af0cc41a044d1801a014a267c01100a11106093831986320d02001c01f00050f3e1eb83cf06b21102230c035080a0ca2001c2a104ed0006150800308c20002260c31d0651110612c825303050bde0508083031f063c05d429186fa0162058c00f033100de00f80b1006d012e025825704b204da0f2c29b068105a6198831a82af0ccc1474103852204a2042c00d00a1012e1eb81030e021bfc025829b0dee0a5c14c82a905ee0a0437c82c70df5012e37f86fd06aa012c380808507ae0f3c1ac81690dbe047c0ab819b09ae0d0424d84a3063610cc18e81270dea05340f24275863a09d21e3c2f70531093e11a862882d305a4379408586ba1bbc12a825706b6066404286f880970cc402586ec82d31b7c0b186fe82b70d240b48441078d012e12a8259065e056c02586f683d70a9c13f41e585061b120cfc31d003e093a0abc15709821bba0abc6df04ae094c0cf825704b2079432d82550cc218540a986ed008a055a0f2c25704a6083426782530de213440f281eb0a49134627e81e70b9d133e26086ef04ae094c36f819f833e083437844c184aa095c0c9447d85ce11f2126c24d073a12421d8c39d0761103e08d87f481b7103c13240c18182036a24bc11b062112061b880a303a1085e1248153042d11f6050836d05ad113e19b84f0822708d408943fd808a0ff220dc75f01661e82041c36d070501fe041807f02090b46087823b07be07cc13040b985a211f4240848908360bd407580b888970f7c1cd885a84fb0954064810480c7018c1a6827c885f0324112406586a2019415442f381460bca212c0c50fd510861cd83b08817108406f43f7839e112c1e342f386e2073a16ac42501b50a26211844e8227030c1ce852f01b501661fb805909da044c144840b05a90a261fb828905ab0c0c33f428980b213b41fb866f022605fc33383df0c460cec17f867907361342089c3f700b213b4089866f0cf60aac33a830300c219fc1448623047e08cc333866504a605e43ad80c9020a083c0ea8223043e0f4c3cf82bf80960562144c3f70cde19ec181867f05fe19e41cd833507ba016427682ab0cea01841d884cb099a114422d8885051210f443e8667058e098c07382f485130c0c33f82ff0cf20e6c1d884c7090a0b8417585290cee0aec05082f305aa0a2413982a480b319bc1fb82b10cf6045c18187f50cfe0b8417585290cee043405082bf0c4608fc333817b0eb619740f085d700b2133c4288068857f19bc158867b07ee045c3fa82eb0cee0bfc33c82bb0606)) (q (ReplayFast.packedGroup 6 0x158e064821e8803005c18c812887a30f441db43ef88020fba2a6c20b0eb513361f0845d864a1172252c363103112861a682a289270d8c1748562891f1b142d941a78f5e1fec0e08884834b06940de83ee834b06943c581a70efd06960d281bf0fcd0ec611683b088f3046c3a7447783f6173a236c59308da161c120869088db08ac2d6446587e2123a1c9c3d5079a0e4a218c3ed0af910363c381a50fc910261a6827e880709ec0784401835606f40e0879687df0fbc0d481bb10990fbe3d881a30f3505ce0b98138878b0f7c1e0c0c50a550ef6177843c8287050c0a3838687170b8421e416586760592135c11904d504ce1f9813286d7124c424435b821e10321a7c10f0f950cb60ff86f0862b15340fe86a486170c2c35782e50a910c2e17182e90a85096612c83f5069e0f62180c31f065103ce1d683c106ad034607980ba819b034406642b9875e2164463428d8412045213ac4c7096e2182111c2050eb5034e069816d0d02088a138c0d304470e9411141eb899a116c13140e181c202520cfc3cd0796100a066c0cd002505b606988448267082c13540f180c20aa2076c16f005903a603182b280e311d4159406388ee118a01ec3eb092d00d60cf803d006a0d54031807101d21b9414c82ff00e2130c37240e9806a0d54038814d01d2199409981c10e0a130c07286d481d300d41aa8071061610a4218842b08be11e4452827505720cb4033837b0dba1c2c140871280e30c2c14d828d056611d42364063833e00f4031807106f60b8401a830b01da0ef41fa843d06b2123c1ea83d3069a0e2c1db86bd0b4a1a741d4852a810b0fbc1ac4071807a067c1bd82e1006a0d54038828701d217643a4874f07e203e408b838b00a202141b9804703d503a618583090d761f2435f4071807a067c1bd82e1006a0d54185830900e21ab435586b50bb21f32038c19f007a00d4038837b06aa0a6c074870502c60ea40de88b3008a1c0c198833f0942127425288a506d60c5419340e9808e22ca038c35506161b4403682b305361b74372406380c61b9c14286c280c700d41aa80e900c61b3c036807105361c4c02383c700a21c6c07282cb0dad01c618582b308e60a0c22f82750e19018e01a828506aa018c13a86c880c70c2c183830908ca118c200847705660a6c3658047052e0f1c03186cd00260d6c038827081d30d541e2830b01d203c4371827304ea118c22f8477092a0acc15c86db11620a6c0338069050a05043658409008e0a5c14c842d0d8e0144032830102da0ea432f46e38dc60a14364c2810d911b8e36782830e191b6e18582b305720a6c03386dd0e251b46239845f04ea0a0c37140358e121c8c36886e90e2200d2007c00f01291b4637487090e46039436d828505020704368870f0dd61992384c2c7059a1c7c03d86da806b0c2414282810da21c3c00b814d00691b661fa8358856b019c1a98188807b1c9c0cf803d056a0c1c181870907520bfc35942b585361c5c1e380e50e3a0b2c36c403d8e4e0c2c1838055007a011c38b832f053609bc2368475056a1c4603380568dd7119c13a46dd808e014a369c1c10cc911a6175843c85930c0c02b419f919a1b4c39488cb116e1b7438c872105921c94140819f0e221bac395814d08d11c66465872b05360f1c38c48cd919622dc36e872b05361c641e38721050a0b2439242a78082011c15348cb919a1b4c39488cb08e6117c13a8711119e053437548cf86160c242f7827b0be10a361858307065e0a32466c729119611cc22f827505061c4213ac30b061209d2465c8cf0e5119be0a5866e916f1ca446588b70e32233423988cf86161cac1aa82b2919b0c2c183846b051a0cbc395419f86120a1414086d3033e1c42245c3f50915232e46588b70e31232e14d872a916f039426148af81ca015a234c46908be10cc24a82f106721302412c25706ea0f6222ec10d00661172249c363092506360c68214903b041c08484d890330e6c1d547ed847e098a256c05d09590c5e04582e501760c5c16b425d883e115412e47dd84e601923e8c3f3041604523e7c36d05ce0e1a3e6c373080709ec201810105511f2e050836d07c6099422b8417090a12dc33d847d05960e0a379c0a105ce1bca3e4c2eb04f60a1a3d4c1e10eb5104608882628123104404847798fba05843fc475d87a60f241ac474f87e20c422d6c22d0b5901ee072807a839f07bc0e74665802e19923a4c3f1115d056e128815a8bcf179c3a787490d2d1d3e0ff82030a691d3607288c28e9307f42a445a98c6216a42b3474786b61ea239cc19104411b7e00f812a827f1b7c4128813027e1de236fc6df0e8605043a746df829a1b7a39ac60b0bd208042834157807e055a24cc119093105160a282108bcf140c2fb82010bcd1b7e3e88147102505160e981c8827b1d1c09e87410e6a051439c413d8dbe052c09e874c8dbf1b7c3ae47478e8e053c0a181490f9d1d1e3a387cb028e1fb23a3c14d027e207236fc1410e911a4e3a981410e8d1a1e34387690e7605043a546878d0e1fe40a387cc8d0f04fc0a68820865704fc195443f845610fa341c2990d0d18ae3158147029a1f22315c7dd027e2062195c01d0257005c195812a889b057443e443f818614aa17bc08b05ed05ae226843f02d516a6115823d0c551606118868289570f9413244258dbe) (q (ReplayFast.packedGroup 6 0x33606682fa83270154006801081030aec0bf407d810201f42ad819283e707cc15882ab09d107ce27582ad0ce5016602c81f5051608040f9428b88ee17aa125c249047a19a211cc51903fa170a11bc735065a0c52113c51905ca192a0d4c59f064a16820d1c1a90376068c3cc41a9909606a43d6421f8abe189411a861683ff0f6c0ff41e7821e079a0bfc10702fd0876338861a83e307c411340bd8bb202f20f8c23703e10596124816481a3041c06841ff83de124a0f3c2e30f9505fe050831682fb1a5c1b18698829706ec0de87a2825f0f6c15c40fd90c6037207ac625025e186205ec14b077618f2031c5770a1d012e0f3806302fe02f42dc804b09f605f42e383e903fe153c11582390b6e16cc39c83a30dea229c07a80fd07ce08742e28525069d07fe05e806302fa0c0c2e3417d83ce018c0bf80bd0b7205f4025823b048208b42d9854f0b6e032410f41e7817a018c2da817d0b6209440bf85b9009613ec08781e7013e103c17081ff0b8e0bf418185c10a9e08ac068808b0b6e017433d88a70b7a104c1ca848d09060b7416b85be83ff103c170806302fe02f42dc81e7021e012c12083df045a153c13285b705fe115c12a80c90b82121416b85bf009a029c1f74143845613b2097c2410abd02f60bf8063081e1d2417082eb03fe02f431d850f0c6a02841b6812f0976218431e82fd060618dc2b282bb020e0c5a097c0a1070902f61ac812f00c605fc3a481ff081e0bac170804b02fa15dc18480bd0a02043c132845708a612dc216848b0afe142c289836d028612b2097c06302fe1d240ff840f05d60b84248817d06060bfc03683090916092c087826508b2114c228842d0516142c0978513821e1f2c309412f895a04bc09e450b821e1f2c322428b8cb21924320865310520e6c1454481890215821c2c487083211f415d863705fe15941a5c1070709095e108825706951246248811b0df514062b582410c9d12460bf874904220d6412b834b09160a5c021875d060a14bc428434b809a038c28040bd8aee043c184826508ae105c05e80a10c9a15ac460864e86130f8c1ef86588497092c28a850b0a36144c28e851706120db41f1834b073612422bbc51d048213c20a5c23b047215ca025c04b0e9215da025c06d009605262c1814b0ff205243b4414b8296053c39d458390a61fa40a687588aff18ec28d85710dfe1962025c06d0e921a1c025817f0d1615e602183ee8aef103c08d86fb00c617140bf85b905c213ec1a7c201069d07fe0ff863b03fa146a0ffc1ff0406143a1a7c5b90b8a13ec1a785be8a4b0b8420742a78bb215e411f857e84ff08c42bc4229845208f42c2421f8322087a0fcc2a704fd07de42787590fd2197c42941f1845208f42bb41df84ae029400981050102077a02cc1f700b207c40fc853c80b3016410181ff0a49156e12a810488131de40b1877902be20ba1acc3e906b20f4c1db43d98d261d0a031c0630502103a1ebc4090db10ca61e5862880c705f4031832910021984352432980da018c1fa835902fa198403783d7091a0d4c033829707b2160c2ad82df063a2024150861508be010c24a8329027e228409c43d980ce1f7c1ec82df107d156e34e881280c705f4330869100ce0d4c036817d0cc2156c246831f052e018c16f87d68ab70d4c0be806d0cc2019c2ad858b0ef11a9641a815d10d91a760ae88808b07160c3a146938b061d52348c69102be058c41546918faa05843f9458b82be162a345c1d90421162e0b182df105d0c7e18f873702c21cea18fc16302be1d4216fc01705bd051e0a3831e80c70a6c03142df829a0b7a2c1c15d0ed51136226883c8a030fbc052821087b301b43aa43778cde162c2c182330b2d007600f801d103d087612b80ad06ee041410e83d883eb13f428081f50a111a0605683770322077a2c5c229047e162a337c23d049208c4345465b837a197a2ecc237048609142cb438787c20e1a2c9c84102ae2262008c1dd00a90036006801086eb0fcc1ba43e787ce20922adc75302be1d022a8c2e910c1004600880ae85eb092429f4037806e2152021c04305e900de01b888089970a844044145828a084a15bc551047a08fc2ad40638542185403182b688c3215c0e0879c863f007418f8460897f06e43fe43ef80de01ac082438d80fa02ba067c0190cb5032e06780cb002506b61f781ad0f0504d6019810d03fa12fc2c940378f5e1dac4368037026a10ac33787fa806f053c01b438585d2206a1bac37507190c4e192820307090a3e1ed885a84bb042c11c825d0bb1014e189828e807700ec029438f88562294260404b80961c1c0a086e081d7132c22884c7090a03aa1b9c20b0931085e1b9838e82d7054c0b58216804f00ac01341ad8ffa06b43f1440587be0cec11f840487430e841db46758482039c1c9c859076502161c980848c5718ac349873681ff03fc1ec43b187be0ec2023c04700a1197e0a686de8bb3042c45a446f88de055a2e7c23302a620c22c9c11109550ed621e818887670ed41dc83b2893f081408a421f8cc2087a1b8c7cf0cea1bca183c16f03050b5e1b8859281a30c1c04580d081d70aec16b80eb093d09d613a87ea8a5708f429545ad821e12aa2c9c2bb0df107de0fb820300b1161e19287ce838b06440e243c584820f122bec375071d0ebe1cd83df075d) (ReplayFast.packedGroup 6 0xc0c17e80d10556154c04085f282d707c4263804b03fa05ac17f81b907c20aac2fc84a50be506e6306860706c60f6c40c416b82f2012c182822502d60aac0dc416b8aa617242fc816b0bc107f6025808481a317342ab860700bb094402e80d083e3012c2e185bd055616ea0f6c2fd0cad06fe216844503d906e62e685570c1a05ac2f241418a46147c0a9850c82030ee40dc40958536050444c80950f7204041658893059a225c0b9c2ff115502560728305012a05cc02b409581ca1c541878095080e01ac2674173892e01ec00783c90199040644c8101059a225a080c89902821c5418282eb061e0b2c44982f90c5e0b0408083ef099d05063a6829b0f72010c0a088a70f3e012c44c871500de01ac1f78873037e201c0b182290392072c16a81d50435050614d83031132133c17e82c311260b2c04a87b882430fac1d04025804a05ca056c2550159018e0908062807f0d542004021807e0084399407185fe0a52029c35505420a6c0f28071093900fe01f81fd0f8900fe01f878b03e21f1a01fc7c50f1600fc0a685c2807f012c01f867f0f2900fe01f87c706620084399804b06a61e2c0af840109be0ab424585bc807f1f140108733029a1e2a011c03f00a5008603680230282125422f82830f6e0c8401087bd053e0a5a0a0c7c500da1e2c10481410047008c3c742098f8a0a0c3db828500da13041a983b483fb0d543e341f182c61ec2029c46b08be007c150805304ed065e1d7860680930a8c02482a481970b540cb807d0196217a0aac331117e135a00dc04b0b85002e005801b02aa059c09c41b387e608242be4099829a0e3c1784093833606940498098833f0a140d9418786620cbc41b40ff87960f4207cc1f1020901f607f807c81ef03dc07c4181818a12c209ac0e5080d0426278854f045e15ac09a85710212136c086836d05ca00cc10184d50826106424184bb08fa154415d857305fa15b2084c1350ae208bc2b58109009615bc1f0854f064a080c1b8827301e2067a09ac1350e92136a09ac18703c204d42ae810d045e15ac172854f00661354209844503020dd4240418785de0e4209ac1fd09b6153c0c38565045e15ac0508235026a09642b74235845e0b942b541fd830e1594117856b009615bc1f2854f03fa16b422b84b70e92161c2b84187846a05ec2b783bd0ae208bc0c3856a846b05e426d422f846a15bc1fa82eb092e136c08480f9045d08d608480f9033f08d42b440f985d609ec0cf80f9055108d615585668213159c0848569046a0aac2b742358096136c084822f8ad20ab42b3410981ee13c41a6856f0ad60d14084857107c20db4173854f064a080c3e781950976121c23e82bb0ace15b419a82fd0ae5061e1f0818682130d341a88108830f11742a740f784f60f341ea82eb01ed04263a483bd030d013e0728253009d035e08480d6810b08d404242298c420aac30e4221877e218210dc3eb09fe0eda10cc8a30c7107c616d862e83cf093c31e41b9877e0e020dac3eb076d02f605e81a5044205d206dc4c301b503d615586a6817b02f40da80f4836f06e414841a38346103416e4011879e004209fc13f0c56058434341b584960a9a0d9c43d051503ae1b680ea81b70a0415240698222036c03441b18e5a1eb40a6878281c319b427382af0cd501de03b80e0835f08040f3419d87be1fb2055c14b0156067204cc4cf0131053e0a785a882eb07c4331827f0c3101260ba80488297052c0d781b1097e1e0a0d8c1b303621e2a0a5c30902961fc40df8780835f06d40d781b70f610656192819483f30bbc23241d785ce0db4050867705b103e607c83108307070c13840ff83aa075c0c180ff020907a61b78528835b0d241a385ca832b0f8421283868307041410d82b882e317542e982ab0ba101f603e8194829f08a42c0858c81d703ac40c4121829e0484279414f847a0bd209ec6310a22159c32188c10c81048611f84f881f70c7c1ec40e38662017a05ac55504921802056c38d043101d60ee805080bf0c640964059845e060a013c07500b20f3c05a843d03020624143803d00be046c24b8043079a041401380ad02ee04f41fe85b90b8a171c0e5848e815b210c05681f9014902d602583f50fea04740d640858b86171c19a85ba80eb10f41f884790359016602c83f100ea125c1da4075810a016618b875b0302017c08d804b079e00f402c80e5009a038c08280a503d201d411a81cb0242106c0b884fc80b30c5c08d831107920f2c01e804b0eb60adc02c81e9046e179c07d833906ee21f4440876b029e02d215bc75b056e01d603a8286856f0adc11a8854816b0dfc05a8508862f1d6c0fa8188814f00ac053838c862b0c54226816302be20b218ac315102105be0b7813682ef06040c4805f02ed01d609e8149062e03b40b081630fa5013e04a865d00ee01d41f7804e86530b540cc4045808a015218bc8650ebe05343f7409380d6024a0b8c8670fde07040d587a10fc2211a0acc04502e2056218ac7db02c21fda184c4610fd10ae616a8196846b1bb42eb418385721a2411a86a88303060c0c0428b851607d602581f484b30ca43ae825885f70bec17182e50a790bee35082e90a71023e047808d09e906b60c084c50311060e0258182834b06940d642dd83461fe215cc22f0b290a2e036818883eb0ca43ae82590301)))) (q (q (ReplayFast.packedGroup 6 0x112422284870966024443082fd0a9500761c580158a6a04742888549003a012c26c811105fe0c0c2a2854b047e0d8c00a402f866a044a00cc053003500561ef81eb075d00462bd809b0035003603c81c3012d000e1428001801a0004186830f05de0c14461828105c20a641ac88a7036a0a8c1d1801100a201d40208043000607cc0704011836a0e8c07f829900d600440e581c9008605ac0588147005e077a008c8a700d6000c03381b507460114008826b02ea006c01b81f7071201540db8408802301140f08213041e00440bc819503b20274315813f02820424308861f00ba1872001c19b00fa052a000c0e5001a0a6414082eb05de05cc1818003007e006400a873d0e861d04000873e8007008400d80030752017c04a87bf0d660aec358405f87520d5402f87850e5e02643d9405f865e0a6c35986b10d6e0cf415d804b093619fc03740038f761e243e187310f6a06f4001403f853200fc02f889b102e22143bd889f112206ec001c1a70005017e02a805f012a0a6c1aa880b111202643b9405f80be226440a888f02c606ec150812d0852117c23583210b2622a4413405f86aa024c055805f1016222404cc1630131017e19782a11006058c0dd805e81571dcc150877081270d54159847308ea117c24e80ab0c2a1dcc049874481572224401809382c6079202ac875110621bc3b6829b05420d540748002807f0a64165803f00ce012c341805501260d5404a8877101a0ea40b186428127024c438867910d1024e1d486570d6e058c14d880480ab203c43c888d113a196c3bb403f8cfe00fc44a880f10f2223444e877710760ccc07e811f037a197c45c82b100a900fe0c3806f0852125424d803f012a10241a18876807f061c1aa803f063a0c9c1b1833d067e0a6c07d86d3100901be03780951126222c3ba8023107101be0c38355007e09b418e806f02d20c6c08f87d880df0d841af84ef0d721b0415684a10d7900fe3b787ff110e00fc419405588562294219826d063a0c9c1af8426801b0bfc0064043839607240b081d50331003602b8043118614bc037804b008a0a040a9800d02ba0bac17e80af03b2076c0e380ab0eb602f40b88036801b01bc03580f902a6012c02284c300aa231406d80cd02da0bac006830d05fa0f4c0bb875b032a088c06580930d0e04fc10f40e382be038a0cac01304d503f600182a108de118a01fc333029a057c14d803e81e703f426940c985ca0b5a048c54505ae150a034c0a10ded016e0d280690122012c26e84f5021a016c2cd82e70aa600cc26a8413090611f420c84bb06da218415d85a305fa1672048c05b0b36069417181a50aa6167c02d859b0122137426684f48123167c03481a500b6166c1b683790aa606a41c384bd08b602442c684bb090e13d423e81a50aa601a402d859b06da05e415d85750b3a0d2417e81950192168a048c0690b5a13d2034c0910349016e23480f701e613742cc805b0b1a069427a820107c601a407984f509ba00cc2a940f3834a012c2cf84f506f20bac054803d07f2168c079858c804f01b401341a58b42069408ec623023a07d20d2c5a1077a1d240c440f3821e168410084ab08ae12dc1b182e90626154a068c3dd01e612dc068838109920f0c17940f387ba12a426380f2812313d4101855280e701cc0484035806a09320adc03502b501f603e81a4834f119c332419385da0fc410b4171843a1884336833b0cf9024600c80910259044e1ee811281970f3c0654135879e04d2049c3cf012501f61e7807c80eb0f3c03a416b879e0ca20b0c3cf05a905761e788a082a70f3c1f7407f879e01fa0a3c3cf03b904161e7810481f30f3c07c414386ee042409bc14303cd0406085853480cb035404d805306d60082029c0d50116023c293404980ca0afc024401b8f5a014c3d3801b0db9014e3d7835500a606c4396878300360cbc14d840102be19fc3c84053850a0a0c3d587af06aa1e9418e8053064e0dec0104053863a09b43d78783092a04043c8815f02d2014c3d383c70e8e0082080c67f003701b43968783002e019c3d787ad03620d540a382df0f1a1e9400d815f01da1e42068c1010759032619b8108816b07ec1b2408986b619ea040c08102c605743c940818f1205843be402b8096141a00ec04b00ad004e00981790cc1004e0f88013077a00741558503010217da00ec1f10026012c28380d10c15004e044801306061802009c08902f2172c128804b0bfa06b428281e107ba00d400982450466174c2f1820b040a10bc2b185ff0bb60e5c0c583f68027012c2fe8337011205e42e5804f0232019c129883102a6178c064856300d601b402683ef05aa075409b876b002600ac3fd81a7003a04aa044c1790b96094402585fd035a1414027855502d602d43008035066e0f7441887af02a602242f185d3044a082c10285fb0bfe176c1cd836f084105ae0bc85cb02e2064c418815302d5064e02585fd067217ba0b8c23102d710c42f14081887a020415582eb0be1034604082690096180c054c2eb092d02060f0836d0142020420b84b70152012c1a585510aae0c0c30640a981021214379836d05ce12dc0f882d300da03ec0f0804b00ce094c1c380a9052e15e40688303010a0d9c32f84ca81a3046402582530326088c0ea809302e1020617380a106da07840bc804b02d6) (ReplayFast.packedGroup 6 0x141c00985dd007e175400884e1021a02340ff801900560ef42f4402b802a141c00985dd007e17540f1801109c2043404681ff0032096c028820d0056155a009c507002a00fc2ea8045002617a4028804d0aad0146168804f88b2108c380404d8a0e005401f85d5002617a41688455095e01141b482ff032d004e1fc80130aae0a34008803f0a0e175400a836909c2043400c83db073e180c174804505d621fa022c015007e1754021c2450b8500fe0218011007d010e0218019002215340c440438bba00541d3850707b60d8c17488bd06de07bc2ab838305fe12d430384af073602141d5402b802a141c00884e1021a0af422b848505fe181c0c980c90c05005600a860d0606004c2ab401580220622009c3bd003200cc00884e1002608c412182490eb617942ea860d03c2088c2ee8507013e022c1a58413082a111420f81cf017e035a009c43d05c20bac2838603011602843d482c48023004430680150aae00cc12480130bd200ac02780418116006a00ac0130bd21d6c00985e9002218340bc8269032a173401980850cc200542e785e4802300ac00985e900221754019808d02f2013c33080810035004e12d874900320104181860d0026175410986c48027010c2ee874900820c0c306825b046e00ac08780450bca22b41d28607002617d2022c74900320104181860d06c600ac12d8237021e0e74116812e80871d2400c8041060618341b1802b05d2096c11b810f03d10106015874900320ba41f1825b046e155c06c85c2802710142e14011914e12641b981790026004407884030cc204ec1408314806f012c29d82ab0a6d00ce01980d500ae00463a486550a320044325836d0066022c1728107014200dc0bf80bb0576106432884bb0aa207b201bc0410a3100ce08480330606195a019c519021200dc32a80430c721f44310808d0022192c1b482270e920bfc2728651021a0e6c15d85c3006602e2021c2390a32043c08480110c96011432b83df0086099422b847f044e0bfc32882bb059d011618181088087146408780370caa0424008864b01420f7c132845708b21214228822705fe0da404486510c42021c16580c705ae18b43138207038900de008864b0a32010c084803707f2078408a403782120bfc08483030cae19441b18109006e0fe424f86270606195c1ed80110c96146417380830976121c16b40378606195c1ed80110c961464173836d0c4202d425d8487006d010e0d786388023004428c40418406170a008c4690c72043c00883030cae010411d822d0c4218b4021865504020ba41b1852906de189c0c88681060e158a021c011022e0112020c0110606195c1ef810f04c6115c22a8417096e12bc020865507e20bfc32883af06d2064c31081e1040e189c2e1809f00861bbc16680b6808700cc05484e48083080414782e90441004608480410cae004431c821909a6116421187010211004608480410cae010c31082470021010e021875a808b0bb43a740438082195c08482050416189c45e865480830fac31f80f70152191c15684e4807f088c0c4403b87fe16f201bc2e500d100d633781368063041c08040218246055200cc019003b000c21e4019803a182c010855900320fac284808b0bee0ac415584e30bfe0bf408d80a900c2182403f81350c0a0aec3e083550f7d00862fb85eb0a12043c181860f003a182c19a80210b89007600e85590606183c2fb85eb0096138c08885c50676008611f844b05fe182200ec5c50096138c2f5823d003a183c2fb85090e02107420f848908aa10441dc82ad0bfe03dc302818105fa182200ec04b09c617dc088819d08aa12bc21d845908e2108c1e2823d067603cc0b2885d076603040678399055a10a4235826f0539006630785eb0ab2134c22c84230a12183c2f5855904821c0200ac04d00c20464112827d0ac61a0c05280a6800f001c0f0875b002a062400387490bce1ea4003c019000e1d2400e4019877a001e010805b00320194018854908d2150c1b6854b06c600542a383dd0616020c25984bb08a212e42a28007088a10b424382230a0614b407785df0fba1482003c0150a8e00642a583dd0a820d1c01a8531044a001c06940318042016c00c854b0a920d8c00a85470a6a00ec33a402183f200dc0188503002a151c2a483250042144201dc3370a2100de00c854b06c607e42a440318032152c00a85470a220cdc1ee81f9087a11a417f854905c2150c2a2836301d500862a480190a9600542a383370a6a179c11f80d08033144400a8547003214d41f2830300b608f417e83c10a89007600a8547056a136200cc503002a151c00c8325003a152200cc75b04ce00842a481330031008600c80150a8e0f843ad81e107da0814296836f059205e42888521069206fc0988437094e05441ab815f02b60e5c1db401d86060074298805b002a151c09084310a8a14d428880c507ca14aa00ec1210a8a016c3a4881d05de030c00a8547003a149c2a6853507ca14ac288401d80b6066c0478215031a026c010852d034206cc12e85348033149c28883030136016c1218018802b0d6400e8527002a152c01b85030a2209140bd803100961a1c2688138806f012c01d85030a9600742938511048a049439d401d803a00540bd85210a060ef437e85490a860db43ad822303c214b4051813103a2)) (q (ReplayFast.packedGroup 5 0x43c2558455095e0ec422b8447060a005c2d2858901ee09c40c581910511005e08782e906c60f74255852911921152004c0090b2e1d242d784f900b60aac2d380f7035e16aa004c749001a078400b853f0d52041c1f080090d3e03dc35182e70116063c19285ec802f1d2400c801707ca0034182843f003614ca00cc2130019005e3a4800d002e08ac1828019003700ac13840198e92053c02c82ab0d1a03dc0d7868e802f003408581e1009e098200ac3930205003600180268013012c07a8698800b1cec004867f00090026025800b0ed60d54019804b00161dac1aa801f002900163b5800b0ea20cc41aa831f00461db40028019088100160058751063e0d54011802506620d0424d849d114a1db4004800d063a1d842218149108610d40e68757002e0014071400d80160d54193400986620d04251843304f2006c1be8759001a00643ab812701c60d74191800900410096005833106821274452868706021d2a011c29b0ec60f1c00187650eda0b1c3b340178eda066c00b401f91520c7a00cc19b033e005e0e081ab0036097c3ab40158d0e0042007c003002a006400740158ffa000c3fb82cd0035002e0cf8881002a002c33f84088017005436e800b0d0e007c0088015002e0abc01d8184802f005426f400b8ff2007c3b48017002a008c008847b105e10241988129085210e4235800b07f60ac415780388047008c00d87f90052052400f8769002e005423d882f005a04b4214843908d6009402180950006011c43d80d5078e02cc03988768087005401cc157007100b60cd86670345009600a829f004a21cc14982a102ce00b4435402580e2011a011c0250ff1007e00a8881003e010c011888106a61fe43b48017105e102419880e3080200940d140239102008c204804382b21b62011c0151102007c01180398dba21ca011c7f911020d4c3b4832f1176100424d81490d0e010c21a882f004621aa00fc6dd0129005644080151106000c43d8095078e0b1c43b4015802a013400d819f0ed2000c00380b310f5005644080450ff200e42048015033e1da4033812b0656007c41080ed10d500e60cf876900ce00e41fd80b3003e21ec140886a809b1fe40cf8024808b1d3400d4015833600543fc801b0382220a021c1d302dd00a6343888111521022012c8830ed2005c34381491102009401680ed086a059c4178409109606ac072812d098610a42058872804b1a1c0a4828700ee00a4012830f020900fe17583d6803300f4457400f81ca0c144578497003201ec00783c9052e0332015c19104210066030811b02690056072809a8027000c1434011802a00fc2ea8043002a) (q (ReplayFast.packedGroup 3 0x39c120819b08b2001421180dd010e001c19a87fb0656051441140078e02001a00bc017002a00241ee87490d2e001c09e801b066e092417482eb10f9006e00681e10d2e00c4003817d05ee1a5200bc01500121d2400c8335002e03dc030811b118a1d2400c830505f6006c01a80db10f9006e1128271032202b200bc33505560f7400680370c66041c124802f01be1a1434d81830081005600483dd002a016c15583350b1e1d242ca80f70b220db427982e7001a0784182836304ea075c0a182730092089200ac009002e113c3a4801709ee002400681e106c6018c00a4017801200343a4801903c2016c155805b066a) (ReplayFast.packedGroup 2 0x3a000c0cf81f5087a000401f8012800300042684003831200060008749003a095c00640018002000c01e400180da0014000843c800b001c025800908da00440368005001605340074009801a1d2400c8211032209c41824007802e00340f0806d00ce1d2400480150032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12990 : (runProg 6 (evenMask 217) (s12990,get4 s12990 0) p12990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h42 h70 h76 h84 h86 h88 h94 h98 h104 h106 h110 h112 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u102 := (R u110 (R u98 (R u70 Z1968 70) 98) 110)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u100 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102) u106 106)
  have u114 := (R (R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102) u106 106)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u114 (R u113 (R u98 Z2573 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2575 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2577 98) 113) 114)
  have good : Claims4 f s12990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7263 u82 82) u118 118),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1413,Z3324,(R Z5291 u84 84)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z7730 u94 94) u116 116) u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u100 (R u98 Z1846 98) 100),Z3715,Z5606⟩,⟨(R u79 Z751 79),(R u110 Z2384 110),(R (R Z4926 u76 76) u84 84),(R Z6290 u122 122)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z3093,Z5125,(R Z7041 u82 82)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7350 u94 94) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1495 u94 94),Z3454,(R Z5337 u86 86)⟩,⟨(R u15 Z519 15),(R u40 Z1978 40),Z3814,Z5741⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2610 49),(R (R Z4957 u76 76) u102 102),(R Z6671 u122 122)⟩,⟨Z1292,(R u127 Z3153 127),(R Z5163 u102 102),(R Z7116 u118 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z7487 u116 116) u122 122),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1516,Z3543,(R (R Z5388 u86 86) u102 102)⟩,⟨(R u15 Z620 15),(R (R (R Z2133 u97 97) u106 106) u121 121),Z3868,Z5872⟩,⟨Z974,(R Z2776 u50 50),(R (R Z5021 u76 76) u102 102),(R (R Z6761 u82 82) u116 116)⟩,⟨Z1308,(R u63 Z3238 63),(R (R Z5203 u84 84) u86 86),(R Z7161 u118 118)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z7680 u118 118),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1629,Z3644,Z5509⟩,⟨(R u110 Z704 110),Z2242,(R Z4781 u84 84),(R (R Z6190 u82 82) u94 94)⟩,⟨Z1085,(R u42 Z2971 42),(R Z5075 u86 86),(R Z6830 u94 94)⟩,⟨Z1394,(R u63 Z3269 63),(R (R Z5249 u84 84) u102 102),(R Z7215 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7270 u82 82) u118 118),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1427,Z3392,(R Z5305 u84 84)⟩,⟨⟨Z471,(R Z7775 u122 122),Z471,Z471⟩,Z1871,Z3733,Z5661⟩,⟨(R u15 Z760 15),(R u63 (R u15 Z2420 15) 63),(R (R Z4935 u76 76) u84 84),(R (R Z6523 u94 94) u116 116)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z3097,Z5136,(R (R Z7051 u82 82) u118 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7429,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1502,Z3488,(R Z5352 u86 86)⟩,⟨(R u79 Z555 79),(R (R Z2028 u104 104) u111 111),Z3828,Z5752⟩,⟨(R Z887 u50 50),(R (R Z2670 u36 36) u50 50),(R Z4977 u76 76),(R (R Z6707 u116 116) u122 122)⟩,⟨Z1296,Z3195,Z5181,(R Z7122 u94 94)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7577 u122 122),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1520,Z3578,(R Z5395 u86 86)⟩,⟨(R u79 Z647 79),(R u42 Z2140 42),Z3877,Z5995⟩,⟨Z984,(R u63 Z2815 63),(R (R Z5027 u76 76) u102 102),Z6767⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R u127 Z3248 127),(R (R Z5213 u84 84) u102 102),(R Z7173 u82 82)⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u24 24),(R Z7699 u94 94),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,(R u88 Z1650 88),Z3651,Z5541⟩,⟨(R u15 Z730 15),(R u42 Z2258 42),Z4818,(R (R Z6227 u82 82) u118 118)⟩,⟨(R Z1151 u24 24),(R u42 Z2984 42),(R Z5080 u86 86),(R (R Z6836 u94 94) u116 116)⟩,⟨Z1401,(R u127 Z3292 127),(R Z5265 u84 84),(R (R Z7227 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7285 u82 82) u118 118),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1445 u76 76) u84 84),Z3417,(R Z5313 u86 86)⟩,⟨⟨Z480,(R (R Z7796 u118 118) u122 122),Z480,Z480⟩,Z1896,Z3765,Z5706⟩,⟨(R u15 Z766 15),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R (R Z4943 u76 76) u86 86) u102 102),(R Z6599 u122 122)⟩,⟨Z1262,(R (R Z3121 u116 116) u122 122),Z5142,(R Z7071 u94 94)⟩⟩,⟨⟨⟨Z141,(R (R Z7442 u94 94) u118 118),Z141,Z141⟩,Z1508,Z3495,(R (R Z5364 u86 86) u102 102)⟩,⟨Z579,(R u40 Z2046 40),Z3854,(R Z5806 u102 102)⟩,⟨Z922,(R u49 Z2707 49),(R (R Z4993 u76 76) u102 102),(R Z6746 u118 118)⟩,⟨Z1300,(R Z3201 u46 46),(R (R Z5193 u84 84) u86 86),(R (R Z7127 u94 94) u122 122)⟩⟩,⟨⟨⟨(R (R u70 (R Z295 u66 66) 70) u102 102),(R Z7638 u94 94),(R (R u70 (R Z295 u66 66) 70) u102 102),(R (R u70 (R Z295 u66 66) 70) u102 102)⟩,(R u63 (R u15 Z1573 15) 63),Z3613,(R Z5409 u86 86)⟩,⟨(R u79 Z659 79),(R (R u42 Z2159 42) u46 46),Z3881,(R Z6023 u118 118)⟩,⟨(R Z992 u24 24),(R u127 Z2852 127),(R Z5062 u84 84),(R Z6782 u94 94)⟩,⟨Z1366,(R u127 Z3253 127),(R (R Z5226 u84 84) u102 102),(R (R Z7186 u82 82) u118 118)⟩⟩,⟨⟨⟨Z406,(R Z7706 u94 94),Z406,Z406⟩,(R u49 (R u1 Z1679 1) 49),Z3677,(R Z5558 u102 102)⟩,⟨(R u15 Z739 15),Z2295,(R (R Z4905 u76 76) u86 86),Z6246⟩,⟨(R u88 Z1159 88),(R u63 Z3037 63),(R Z5086 u86 86),(R Z6855 u122 122)⟩,⟨Z1405,(R u127 (R u112 Z3296 112) 127),(R (R Z5279 u84 84) u102 102),(R (R Z7237 u82 82) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7304 u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1490,Z3437,(R Z5329 u86 86)⟩,⟨⟨(R (R Z510 u66 66) u106 106),(R (R Z7816 u116 116) u122 122),(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,(R (R (R Z1922 u97 97) u102 102) u117 117),Z3799,(R Z5724 u102 102)⟩,⟨(R u79 Z792 79),(R u49 Z2521 49),(R (R Z4949 u76 76) u86 86),(R Z6627 u122 122)⟩,⟨(R (R Z1287 u81 81) u121 121),(R u63 Z3126 63),(R Z5157 u102 102),(R Z7104 u116 116)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z7476 u116 116),(R Z167 u36 36),(R Z167 u36 36)⟩,Z1512,Z3517,(R Z5370 u86 86)⟩,⟨Z587,(R (R u40 (R Z2055 u36 36) 40) u48 48),Z3861,(R Z5816 u102 102)⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),Z2769,(R Z5006 u76 76),(R Z6752 u82 82)⟩,⟨Z1304,(R u63 Z3232 63),(R (R Z5197 u84 84) u86 86),(R Z7149 u116 116)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z7655,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u127 (R u79 Z1599 79) 127),Z3618,(R Z5417 u86 86)⟩,⟨(R Z694 u46 46),Z2214,(R (R Z4742 u76 76) u102 102),(R Z6159 u116 116)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z5071 u84 84),(R Z6818 u94 94)⟩,⟨Z1375,(R u127 (R Z3263 u111 111) 127),(R Z5236 u84 84),(R Z7196 u82 82)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z7721 u94 94) u118 118),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1789 u36 36),Z3694,Z5579⟩,⟨(R u79 Z744 79),(R u110 Z2328 110),(R Z4920 u76 76),Z6270⟩,⟨(R u88 Z1216 88),Z3071,Z5104,(R (R Z6881 u116 116) u118 118)⟩,⟨Z1409,(R u127 (R u112 Z3300 112) 127),(R (R Z5284 u84 84) u102 102),(R (R (R Z7245 u82 82) u94 94) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7264 u82 82) u122 122),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1414,Z3352,(R Z5300 u84 84)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7731 u94 94) u116 116) u122 122),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u100 (R u98 Z1848 98) 100),Z3716,(R Z5654 u102 102)⟩,⟨(R u79 Z754 79),(R u112 (R u110 Z2390 110) 112),(R (R (R Z4928 u76 76) u84 84) u102 102),Z6319⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z3094,Z5127,(R (R Z7042 u82 82) u94 94)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7351 u94 94) u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1496 u94 94),Z3456,(R Z5338 u86 86)⟩,⟨(R u15 Z531 15),(R (R Z2024 u104 104) u111 111),Z3817,Z5742⟩,⟨(R u49 (R u1 Z830 1) 49),Z2656,(R Z4967 u76 76),(R Z6683 u118 118)⟩,⟨Z1293,(R u127 Z3154 127),(R Z5164 u102 102),(R Z7117 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z7567 u94 94),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,Z1517,Z3553,(R (R Z5389 u86 86) u102 102)⟩,⟨(R u15 Z621 15),(R (R (R Z2134 u97 97) u106 106) u121 121),Z3874,(R Z5963 u82 82)⟩,⟨Z978,(R Z2778 u50 50),(R (R Z5023 u76 76) u102 102),(R (R Z6762 u82 82) u118 118)⟩,⟨Z1317,(R u63 Z3241 63),(R (R Z5205 u84 84) u86 86),(R (R Z7170 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z7681 u122 122),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1630 u24 24),Z3645,Z5521⟩,⟨(R u110 (R u70 Z706 70) 110),(R u42 Z2245 42),(R Z4782 u84 84),(R Z6199 u82 82)⟩,⟨Z1094,(R u42 Z2977 42),(R Z5076 u86 86),(R Z6831 u94 94)⟩,⟨Z1397,(R u63 Z3271 63),(R Z5250 u84 84),(R (R Z7216 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7271 u82 82) u122 122),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1433,Z3393,(R Z5310 u84 84)⟩,⟨⟨(R u42 Z472 42),(R Z7784 u116 116),(R u42 Z472 42),(R u42 Z472 42)⟩,Z1873,Z3739,Z5662⟩,⟨(R u15 Z761 15),(R u63 (R u15 Z2421 15) 63),(R (R Z4937 u76 76) u86 86),Z6571⟩,⟨Z1235,(R (R Z3118 u116 116) u122 122),Z5137,(R (R Z7052 u82 82) u122 122)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7435 u94 94),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1503,Z3489,(R (R Z5354 u86 86) u102 102)⟩,⟨(R u79 Z556 79),(R u40 Z2033 40),Z3829,(R Z5793 u102 102)⟩,⟨(R Z888 u50 50),(R (R Z2671 u36 36) u50 50),(R Z4980 u76 76),(R (R Z6711 u118 118) u122 122)⟩,⟨Z1297,(R Z3198 u46 46),Z5182,(R Z7123 u94 94)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7585 u94 94) u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u63 (R u15 Z1563 15) 63),Z3579,(R Z5405 u86 86)⟩,⟨(R u79 Z656 79),(R u42 Z2146 42),Z3878,Z5999⟩,⟨Z985,(R u63 Z2826 63),(R (R Z5028 u76 76) u102 102),(R Z6768 u94 94)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R u127 Z3249 127),(R Z5214 u84 84),(R Z7176 u82 82)⟩⟩,⟨⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z7702 u94 94) u116 116),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,(R Z1655 u94 94),Z3661,(R Z5551 u102 102)⟩,⟨(R u15 Z731 15),(R u112 (R u100 Z2273 100) 112),Z4823,(R (R Z6231 u82 82) u122 122)⟩,⟨(R Z1153 u24 24),(R Z2987 u50 50),(R Z5082 u86 86),(R (R Z6837 u94 94) u118 118)⟩,⟨Z1402,(R u127 (R u112 Z3293 112) 127),(R Z5266 u84 84),(R Z7233 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z7290 u82 82) u116 116) u118 118),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1446 u76 76) u84 84),Z3432,(R Z5321 u86 86)⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z7805 u116 116),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,Z1897,Z3774,Z5707⟩,⟨(R u79 Z786 79),(R u49 Z2514 49),(R (R Z4944 u76 76) u86 86),Z6611⟩,⟨(R (R Z1283 u81 81) u121 121),(R Z3122 u116 116),Z5145,(R Z7080 u118 118)⟩⟩,⟨⟨⟨Z158,Z7455,Z158,Z158⟩,Z1509,Z3496,(R Z5365 u86 86)⟩,⟨Z580,(R (R u40 (R Z2051 u36 36) 40) u48 48),Z3858,(R Z5810 u102 102)⟩,⟨Z940,(R u49 Z2719 49),(R Z5001 u76 76),(R Z6747 u122 122)⟩,⟨Z1301,(R Z3202 u46 46),(R (R Z5194 u84 84) u86 86),Z7137⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102),(R (R Z7640 u94 94) u116 116),(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102),(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102)⟩,(R u127 (R u79 Z1589 79) 127),Z3614,(R Z5410 u86 86)⟩,⟨(R u79 Z660 79),Z2189,Z3882,(R Z6027 u122 122)⟩,⟨Z1025,Z2859,(R (R Z5064 u84 84) u102 102),(R Z6790 u116 116)⟩,⟨Z1369,(R u127 Z3254 127),(R Z5227 u84 84),(R Z7190 u82 82)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z7709 u94 94) u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1765,Z3689,Z5563⟩,⟨(R u15 Z741 15),(R Z2316 u46 46),(R Z4910 u76 76),(R Z6250 u94 94)⟩,⟨(R u88 Z1161 88),(R u127 Z3050 127),(R Z5087 u86 86),(R Z6862 u122 122)⟩,⟨Z1406,(R u127 Z3297 127),(R (R Z5280 u84 84) u102 102),(R (R Z7239 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨Z88,Z7338,Z88,Z88⟩,Z1492,Z3439,(R (R Z5331 u86 86) u102 102)⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u106 106),(R (R Z7817 u118 118) u122 122),(R (R (R Z511 u66 66) u76 76) u106 106),(R (R (R Z511 u66 66) u76 76) u106 106)⟩,(R u40 Z1927 40),Z3810,Z5727⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R u49 Z2524 49) u50 50),(R (R Z4950 u76 76) u86 86),Z6655⟩,⟨Z1288,(R u63 Z3127 63),(R Z5159 u102 102),(R Z7106 u122 122)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R Z7477 u118 118),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,Z1513,Z3528,(R Z5371 u86 86)⟩,⟨Z588,(R u42 Z2084 42),Z3863,Z5835⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),Z2773,(R Z5009 u76 76),(R (R Z6753 u82 82) u94 94)⟩,⟨Z1305,(R u63 Z3233 63),(R (R (R Z5199 u84 84) u86 86) u102 102),(R Z7150 u118 118)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z7662,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1606,Z3619,Z5418⟩,⟨(R (R Z695 u6 6) u46 46),Z2219,(R Z4752 u86 86),(R Z6163 u118 118)⟩,⟨(R (R Z1075 u81 81) u117 117),(R u49 Z2920 49),(R Z5072 u84 84),Z6824⟩,⟨Z1381,(R u63 Z3265 63),(R Z5239 u84 84),(R Z7197 u82 82)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z7724 u94 94) u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u100 Z1796 100),Z3703,Z5584⟩,⟨(R u79 Z747 79),(R Z2347 u111 111),(R (R (R Z4921 u76 76) u84 84) u86 86),Z6274⟩,⟨(R u88 Z1217 88),Z3085,Z5112,(R (R Z6883 u118 118) u122 122)⟩,⟨Z1410,Z3318,(R Z5287 u84 84),(R (R (R Z7246 u82 82) u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7266 u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1421,Z3357,(R Z5301 u84 84)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z7732 u94 94) u118 118) u122 122),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u100 (R u98 Z1859 98) 100),Z3719,Z5655⟩,⟨(R (R u79 Z757 79) u111 111),(R u110 (R (R Z2399 u102 102) u106 106) 110),(R (R Z4929 u76 76) u84 84),(R Z6503 u94 94)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z3095,(R Z5129 u102 102),(R Z7045 u82 82)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7395 u116 116) u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1497 u94 94),Z3458,(R Z5339 u86 86)⟩,⟨(R u79 Z550 79),(R (R Z2025 u104 104) u111 111),Z3823,Z5750⟩,⟨Z875,Z2665,(R Z4968 u76 76),(R Z6687 u122 122)⟩,⟨Z1294,(R u127 Z3166 127),Z5170,(R Z7119 u94 94)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z7573,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1518,Z3572,(R Z5391 u86 86)⟩,⟨(R u15 Z622 15),(R (R Z2135 u97 97) u121 121),Z3875,Z5966⟩,⟨Z979,Z2806,(R (R Z5024 u76 76) u102 102),(R (R Z6763 u82 82) u122 122)⟩,⟨(R (R Z1337 u94 94) u122 122),(R u63 Z3244 63),(R (R Z5206 u84 84) u86 86),(R (R Z7171 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z7685 u116 116) u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1631 u24 24),Z3647,Z5530⟩,⟨(R u110 (R u70 Z715 70) 110),(R u42 Z2246 42),(R Z4796 u86 86),(R Z6203 u82 82)⟩,⟨(R (R Z1102 u6 6) u24 24),Z2978,(R Z5077 u86 86),(R Z6833 u94 94)⟩,⟨Z1399,(R u63 Z3273 63),(R Z5255 u84 84),(R (R Z7224 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7280 u82 82) u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1441 u76 76) u84 84),Z3394,(R Z5311 u84 84)⟩,⟨⟨(R u42 Z475 42),(R Z7785 u118 118),(R u42 Z475 42),(R u42 Z475 42)⟩,Z1892,Z3756,Z5686⟩,⟨(R u15 Z763 15),(R u112 (R u110 Z2492 110) 112),(R (R Z4938 u76 76) u86 86),Z6583⟩,⟨Z1236,(R (R Z3119 u116 116) u122 122),(R Z5139 u102 102),(R Z7057 u94 94)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7439 u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1504,Z3491,(R Z5360 u86 86)⟩,⟨(R u79 Z557 79),(R u40 Z2034 40),Z3830,(R Z5804 u102 102)⟩,⟨(R Z889 u50 50),(R (R Z2673 u36 36) u50 50),(R (R Z4982 u76 76) u102 102),(R Z6737 u94 94)⟩,⟨Z1298,Z3199,Z5191,(R (R Z7125 u94 94) u116 116)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z7587 u94 94) u122 122),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u63 (R u15 Z1569 15) 63),Z3594,(R Z5406 u86 86)⟩,⟨(R u79 Z657 79),(R u42 Z2152 42),Z3879,Z6007⟩,⟨Z986,(R u127 Z2840 127),(R Z5054 u76 76),(R Z6776 u116 116)⟩,⟨Z1341,(R u127 Z3250 127),(R Z5219 u84 84),(R (R Z7177 u82 82) u94 94)⟩⟩,⟨⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z7703 u94 94) u118 118),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,(R u49 (R u1 Z1675 1) 49),Z3663,(R Z5556 u102 102)⟩,⟨(R u15 Z734 15),(R u112 Z2274 112),Z4824,Z6234⟩,⟨(R Z1154 u24 24),(R u63 Z3024 63),(R Z5083 u86 86),(R (R Z6838 u94 94) u122 122)⟩,⟨Z1403,(R u127 Z3294 127),(R Z5267 u84 84),(R (R Z7235 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1470,Z3433,(R Z5327 u86 86)⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R Z7806 u118 118),(R (R (R Z507 u66 66) u76 76) u106 106),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,(R (R Z1919 u97 97) u102 102),Z3793,(R Z5719 u102 102)⟩,⟨(R u79 Z787 79),(R u49 Z2515 49),(R (R Z4946 u76 76) u86 86),(R Z6618 u116 116)⟩,⟨(R (R Z1285 u81 81) u121 121),(R (R Z3123 u116 116) u122 122),Z5146,(R Z7081 u122 122)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z7459 u118 118),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1510,Z3498,(R Z5367 u86 86)⟩,⟨Z585,(R (R u40 (R Z2052 u36 36) 40) u48 48),Z3859,(R Z5814 u102 102)⟩,⟨Z941,Z2767,(R (R Z5003 u76 76) u102 102),(R Z6748 u82 82)⟩,⟨Z1302,(R Z3203 u46 46),(R (R Z5195 u84 84) u86 86),(R Z7143 u118 118)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z298 u66 66) 70) u86 86) u102 102),(R (R Z7641 u94 94) u118 118),(R (R (R u70 (R Z298 u66 66) 70) u86 86) u102 102),(R (R (R u70 (R Z298 u66 66) 70) u86 86) u102 102)⟩,(R u127 (R u79 Z1595 79) 127),Z3615,(R Z5415 u86 86)⟩,⟨Z671,Z2211,Z3886,(R Z6127 u94 94)⟩,⟨Z1046,(R u40 Z2871 40),(R Z5065 u84 84),(R Z6791 u118 118)⟩,⟨Z1370,(R u127 Z3257 127),(R Z5232 u84 84),(R Z7193 u82 82)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z7711 u94 94) u122 122),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1786 u36 36),Z3690,Z5564⟩,⟨(R u79 Z742 79),(R Z2318 u46 46),(R (R Z4912 u76 76) u102 102),Z6258⟩,⟨Z1171,(R u127 Z3051 127),(R Z5093 u102 102),(R Z6871 u116 116)⟩,⟨Z1407,(R u127 (R u112 Z3298 112) 127),(R (R Z5282 u84 84) u102 102),(R (R Z7240 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z7340 u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1493,Z3451,(R Z5332 u86 86)⟩,⟨⟨Z512,(R (R Z7840 u116 116) u118 118),Z512,Z512⟩,(R (R (R Z1949 u6 6) u34 34) u46 46),Z3811,Z5730⟩,⟨(R u112 (R u79 Z794 79) 112),(R u49 Z2597 49),(R (R Z4951 u76 76) u86 86),(R Z6663 u116 116)⟩,⟨Z1289,(R u63 Z3128 63),(R Z5160 u102 102),(R Z7107 u94 94)⟩⟩,⟨⟨⟨Z194,(R Z7481 u118 118),Z194,Z194⟩,Z1514,Z3536,(R Z5372 u86 86)⟩,⟨Z590,Z2109,Z3864,Z5837⟩,⟨Z972,(R Z2774 u50 50),(R Z5010 u76 76),(R Z6755 u82 82)⟩,⟨Z1306,(R u63 Z3235 63),(R (R Z5200 u84 84) u86 86),(R Z7151 u122 122)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z7673,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1627 u24 24),Z3620,Z5429⟩,⟨(R (R Z696 u6 6) u46 46),Z2223,(R Z4759 u102 102),(R Z6167 u122 122)⟩,⟨Z1081,(R u49 Z2921 49),(R Z5073 u86 86),(R Z6826 u116 116)⟩,⟨Z1390,(R u63 Z3266 63),(R Z5244 u84 84),(R (R Z7199 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z7725 u94 94) u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u100 Z1798 100),Z3707,Z5585⟩,⟨(R u79 Z748 79),(R u112 (R u110 Z2377 110) 112),(R (R Z4923 u76 76) u84 84),(R Z6282 u116 116)⟩,⟨(R u88 Z1218 88),Z3086,Z5113,(R Z7038 u82 82)⟩,⟨Z1411,Z3320,(R Z5289 u84 84),(R (R (R Z7247 u82 82) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7269 u82 82) u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1424,Z3359,(R Z5304 u84 84)⟩,⟨⟨Z459,Z7770,Z459,Z459⟩,(R (R (R u100 Z1869 100) u104 104) u116 116),Z3722,Z5660⟩,⟨(R u15 Z759 15),(R u63 (R u15 Z2417 15) 63),(R (R Z4934 u76 76) u84 84),(R (R Z6522 u94 94) u116 116)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z3096,Z5135,(R (R Z7050 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7396 u116 116) u122 122),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1501,Z3460,(R Z5349 u86 86)⟩,⟨(R u79 Z551 79),(R (R Z2027 u104 104) u111 111),Z3826,Z5751⟩,⟨(R Z886 u50 50),(R (R Z2668 u36 36) u50 50),(R (R Z4970 u76 76) u102 102),(R (R Z6703 u116 116) u118 118)⟩,⟨Z1295,Z3177,Z5171,(R Z7120 u94 94)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z7576 u118 118),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1519,Z3575,(R Z5394 u86 86)⟩,⟨(R u15 Z634 15),(R u42 Z2139 42),Z3876,(R Z5987 u94 94)⟩,⟨Z980,(R u63 Z2814 63),(R (R Z5026 u76 76) u102 102),Z6764⟩,⟨(R (R Z1338 u82 82) u122 122),(R u63 Z3247 63),(R (R Z5207 u84 84) u86 86),(R (R Z7172 u118 118) u122 122)⟩⟩,⟨⟨⟨Z353,(R (R Z7687 u118 118) u122 122),Z353,Z353⟩,(R u88 Z1649 88),Z3649,Z5540⟩,⟨(R u15 Z726 15),Z2252,(R Z4817 u102 102),(R Z6215 u82 82)⟩,⟨Z1129,(R u42 Z2981 42),(R (R Z5079 u86 86) u102 102),(R Z6834 u94 94)⟩,⟨Z1400,(R u127 Z3291 127),(R (R Z5259 u84 84) u102 102),(R (R Z7226 u82 82) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7281 u82 82) u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1444 u76 76) u84 84),Z3397,(R Z5312 u84 84)⟩,⟨⟨(R u42 Z478 42),(R (R Z7795 u116 116) u122 122),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1894,Z3763,Z5697⟩,⟨(R u15 Z764 15),(R u112 (R u110 Z2493 110) 112),(R (R Z4941 u76 76) u86 86),(R Z6595 u118 118)⟩,⟨Z1259,(R Z3120 u122 122),Z5140,(R Z7067 u122 122)⟩⟩,⟨⟨⟨Z139,(R (R Z7441 u94 94) u116 116),Z139,Z139⟩,Z1506,Z3493,(R Z5362 u86 86)⟩,⟨(R Z562 u76 76),(R u40 Z2040 40),Z3847,(R Z5805 u102 102)⟩,⟨Z917,(R u49 Z2706 49),(R Z4989 u76 76),Z6740⟩,⟨Z1299,(R Z3200 u46 46),Z5192,(R (R Z7126 u94 94) u118 118)⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u66 66) 70) u86 86),(R Z7634 u94 94),(R (R u70 (R Z294 u66 66) 70) u86 86),(R (R u70 (R Z294 u66 66) 70) u86 86)⟩,(R u63 (R u15 Z1572 15) 63),Z3595,(R Z5407 u86 86)⟩,⟨(R u79 Z658 79),(R (R u42 (R Z2157 u34 34) 42) u46 46),Z3880,Z6011⟩,⟨Z990,(R u127 Z2841 127),(R (R Z5057 u84 84) u86 86),(R Z6777 u118 118)⟩,⟨Z1364,(R u127 Z3252 127),(R Z5224 u84 84),(R (R Z7185 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z7704 u94 94) u122 122),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,(R u49 (R u1 Z1678 1) 49),Z3665,(R Z5557 u102 102)⟩,⟨(R u15 Z735 15),(R u112 (R u100 Z2285 100) 112),Z4903,Z6242⟩,⟨(R u88 Z1156 88),(R u63 Z3025 63),(R Z5085 u86 86),Z6850⟩,⟨Z1404,(R u127 Z3295 127),(R (R Z5277 u84 84) u102 102),(R (R Z7236 u82 82) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z7292 u82 82) u118 118) u122 122),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1471,Z3434,(R Z5328 u86 86)⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R Z7809 u116 116),(R (R (R Z509 u66 66) u76 76) u106 106),(R (R (R Z509 u66 66) u76 76) u106 106)⟩,(R (R (R Z1920 u97 97) u102 102) u117 117),Z3794,(R Z5723 u102 102)⟩,⟨(R u112 (R u79 Z788 79) 112),(R u49 Z2518 49),(R (R Z4947 u76 76) u86 86),(R Z6619 u116 116)⟩,⟨(R (R Z1286 u81 81) u121 121),Z3124,Z5147,(R Z7096 u94 94)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z7462,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1511,Z3508,(R Z5368 u86 86)⟩,⟨Z586,(R u40 (R Z2053 u36 36) 40),Z3860,(R Z5815 u102 102)⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),Z2768,(R Z5004 u76 76),(R Z6749 u82 82)⟩,⟨Z1303,(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R Z5196 u84 84) u86 86),(R Z7144 u122 122)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z299 u66 66) 70) u86 86) u102 102),(R (R Z7642 u94 94) u122 122),(R (R (R u70 (R Z299 u66 66) 70) u86 86) u102 102),(R (R (R u70 (R Z299 u66 66) 70) u86 86) u102 102)⟩,(R u127 (R u79 Z1598 79) 127),Z3616,(R Z5416 u86 86)⟩,⟨(R (R Z693 u6 6) u46 46),Z2212,(R Z4611 u102 102),Z6151⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2881 u24 24),(R Z5070 u84 84),(R Z6807 u94 94)⟩,⟨Z1371,(R u127 Z3261 127),(R Z5233 u84 84),(R Z7194 u82 82)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z7720 u94 94) u116 116),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1788 u36 36),Z3691,Z5575⟩,⟨(R u79 Z743 79),(R u110 Z2326 110),(R Z4919 u76 76),Z6262⟩,⟨Z1181,(R u127 Z3063 127),Z5103,(R Z6872 u118 118)⟩,⟨Z1408,(R u127 Z3299 127),(R (R Z5283 u84 84) u102 102),(R (R Z7243 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z7344 u94 94),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1494 u94 94),Z3452,(R Z5335 u86 86)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z7852 u116 116) u118 118) u122 122),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1977,Z3813,Z5731⟩,⟨(R u49 (R u1 Z821 1) 49),(R u49 Z2598 49),(R Z4952 u76 76),(R Z6667 u118 118)⟩,⟨Z1290,(R u63 Z3140 63),(R Z5162 u102 102),Z7113⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7486 u116 116) u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1515,Z3540,(R (R Z5387 u86 86) u102 102)⟩,⟨Z618,(R (R (R Z2130 u97 97) u106 106) u121 121),Z3866,Z5860⟩,⟨Z973,(R Z2775 u50 50),(R Z5011 u76 76),(R Z6756 u82 82)⟩,⟨Z1307,(R u63 Z3237 63),(R (R Z5202 u84 84) u86 86),(R Z7160 u116 116)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z7679 u116 116),(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1628 u24 24),Z3642,Z5507⟩,⟨(R (R Z697 u6 6) u46 46),(R Z2240 u111 111),(R (R Z4768 u84 84) u86 86),(R Z6170 u82 82)⟩,⟨Z1083,(R u42 Z2968 42),(R Z5074 u86 86),(R Z6827 u118 118)⟩,⟨Z1393,(R u63 Z3268 63),(R Z5245 u84 84),(R (R Z7200 u82 82) u118 118)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z7726 u94 94) u122 122),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1817 u97 97) u115 115),Z3710,Z5586⟩,⟨(R u79 Z749 79),(R u112 (R u110 Z2378 110) 112),(R (R Z4924 u76 76) u84 84),(R Z6286 u118 118)⟩,⟨(R u88 Z1228 88),Z3091,Z5114,(R Z7040 u82 82)⟩,⟨Z1412,Z3322,(R Z5290 u84 84),(R Z7259 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12990 ok12990)
