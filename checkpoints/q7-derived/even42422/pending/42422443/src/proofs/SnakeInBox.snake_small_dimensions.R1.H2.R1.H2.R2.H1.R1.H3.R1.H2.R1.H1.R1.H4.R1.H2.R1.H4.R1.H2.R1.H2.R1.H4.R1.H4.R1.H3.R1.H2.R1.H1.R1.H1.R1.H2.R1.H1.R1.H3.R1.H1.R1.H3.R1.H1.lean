import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s32473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 8707773021182350671910) (lf 57349)) (node (lf 2214797329) (lf 963862685005709336) (lf 2214797329) (lf 2214797329)) (node (lf 106115624272032) (lf 860290893927120932) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047258181) (lf 747674507178983436) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454789) (lf 3449251) (lf 936857579513495600) (lf 92918464454789)) (node (lf 101716168335525) (lf 9298122869240100470812) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388921925) (lf 909834889686761540) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 1062926485121990668) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429036952849072136) (lf 13087801408) (lf 8117450199120411656248) (lf 82209907429036952849072136)) (node (lf 7852236851) (lf 14227767372) (lf 7852236851) (lf 7852236851)) (node (lf 8929206034056095482002) (lf 7231790284410349322248) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712122552) (lf 7305793440084505690132) (lf 16712122552) (lf 16712122552))) (node (node (lf 10537361547) (lf 1134986279256260624) (lf 1062957271447568452) (lf 10537361547)) (node (lf 136352328261814) (lf 860277697908342792) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 7674674271766769500168) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 8707664933691781955620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3490127) (lf 7674674290458467172394) (lf 1335435)) (node (lf 1466531) (lf 864786790262095896) (lf 1466531) (lf 1466531)) (node (lf 125357547602052) (lf 90167738884132) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 990868890009862156) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3506559) (lf 115456506216496) (lf 11476787339)) (node (lf 1053944579064422562) (lf 7822284270745919422504) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458639373) (lf 1062958370959122502) (lf 51132458639373) (lf 51132458639373)) (node (lf 111225898279995991999184976) (lf 7231871355800711905300) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5570453523) (lf 16644595832) (lf 990893080876646456) (lf 5570453523)) (node (lf 11363716799950966112276) (lf 138552693194836) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 5704818709) (lf 7674584199774221926408) (lf 5704818709) (lf 5704818709)) (node (lf 16846119099) (lf 936830093333495828) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 9150341744470226436112) (lf 1062960569982451786) (lf 85837127663781805736280084)) (node (lf 138001394393243) (lf 105012488208392) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718491165) (lf 7748515291257270468616) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375389) (lf 7305793448880598712356) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3277149) (lf 936842187961401386) (lf 9463472261)) (node (lf 100617059377319) (lf 1080980466318344216) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436399685) (lf 93466273767466) (lf 5436399685) (lf 5436399685)) (node (lf 7315742763) (lf 828739305035202572) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 107214866432024) (lf 7674728338052042227762) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 100067235512366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071971074416656582) (lf 1062964968028889170) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16309182643) (lf 81370840170516) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704491029) (lf 116553870311459) (lf 8117477222917199183932) (lf 5704491029)) (node (lf 135801968418983) (lf 1116994970222952506) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 7231889363602151653384) (lf 1761367) (lf 1761367)) (node (lf 139105000063164) (lf 7231871364596804927524) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 121508719730837) (lf 7896071233846752313360) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362575901) (lf 945832893937762316) (lf 4362575901) (lf 4362575901)) (node (lf 778327) (lf 936823497069035528) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 945846089486581796) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 101162854842416) (lf 11208302727)) (node (lf 57727112241189) (lf 95667980976156) (lf 57727112241189) (lf 57727112241189)) (node (lf 860241) (lf 105015306682418) (lf 860241) (lf 860241)) (node (lf 13429788193594314408012) (lf 7453376395475658784780) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11745222795) (lf 927848736091652124) (lf 8707800049377184710706) (lf 11745222795)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 6789032397843495747592) (lf 16174948497) (lf 16174948497)) (node (lf 16577880279) (lf 7453313349478921994260) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 1117010368419266646) (lf 891820486144081988) (lf 12282159239)) (node (lf 4362543145) (lf 1135023662652096588) (lf 4362543145) (lf 4362543145)) (node (lf 696345) (lf 1062924286098276360) (lf 696345) (lf 696345)) (node (lf 2023663) (lf 891802890870849572) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 756690501989793816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516151) (lf 882810540257738772) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 8117234002149041668108) (lf 1876163) (lf 1876163)) (node (lf 3326257) (lf 8707664934791293583398) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 1062940778773151782) (lf 155659)) (node (lf 12953329821) (lf 11677319192) (lf 12953329821) (lf 12953329821)) (node (lf 614467) (lf 891802892548751396) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 747674510937079820) (lf 7315693605) (lf 7315693605))) (node (node (lf 92368171745412) (lf 3187075) (lf 108859436351536) (lf 92368171745412)) (node (lf 828755251310133384) (lf 105564391079976) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551710789) (lf 945863680263340100) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 6567779561946705330196) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059465) (lf 13826023502) (lf 7674737348549831868472) (lf 114908697059465)) (node (lf 4094107685) (lf 16643981388) (lf 4094107685) (lf 4094107685)) (node (lf 7852433491) (lf 666607518621007880) (lf 7852433491) (lf 7852433491)) (node (lf 8389615723) (lf 8117450179329202356244) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111123) (lf 7822122127965194256400) (lf 8707773038774536716358) (lf 14698111123)) (node (lf 1531963) (lf 860285394489851912) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241050) (lf 828737106011947016) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326221) (lf 7305739405685070168100) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 7674692304856976687146) (lf 7158066364012550996100)) (node (lf 92370051022980) (lf 864791188308672536) (lf 92370051022980) (lf 92370051022980)) (node (lf 6912860231) (lf 860290894061338662) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 6936777489418304241676) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 878297594512916496) (lf 129749620686896) (lf 13624500363)) (node (lf 1433647) (lf 9298023796645367906344) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 990902975072010314) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175186156) (lf 765693303735009300) (lf 16175186156) (lf 16175186156))) (node (node (lf 14161191059) (lf 927848737299611694) (lf 7305793462074738245692) (lf 14161191059)) (node (lf 30239992635415) (lf 131956025983066) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045589) (lf 738665113464373256) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366077) (lf 945837292588253204) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86322065875085) (lf 102264245534736) (lf 1062963868517335120) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 860277698176778252) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853205) (lf 7453376393276635529224) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 882795694703280164) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 828760191729549360) (lf 10000375941)) (node (lf 127005875314855) (lf 1117012562409111576) (lf 127005875314855) (lf 127005875314855)) (node (lf 663623) (lf 107758515421232) (lf 663623) (lf 663623)) (node (lf 15906726091) (lf 7748479264659274694668) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771370446980) (lf 113262784528408) (lf 7748524321546269409330) (lf 85771370446980)) (node (lf 62125695688745) (lf 113261375242286) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 1062970465587028060) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 6936777493816350752788) (lf 8389599349) (lf 8389599349))) (node (node (lf 85771907383428) (lf 131954482479180) (lf 8707800054874742849596) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 9150539929242110165056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 765686710423339016) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056891) (lf 8707610890496253411364) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939732) (lf 981863889644388368) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187741) (lf 1062926485121916940) (lf 106115557187741) (lf 106115557187741)) (node (lf 1802400) (lf 990866692597579784) (lf 1802400) (lf 1802400)) (node (lf 3309863) (lf 1062939679261524004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 990895278289027120) (lf 11208417415)) (node (lf 57728185999399) (lf 117658213859356) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 882806688410271800) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 7674755338759085572108) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 1116999920441557020) (lf 990889781536456754) (lf 13892968591)) (node (lf 133603213631667) (lf 131953878499386) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222141603906) (lf 7453115184498247565320) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 828743702276407316) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 1117024662070427760) (lf 909834883848290372) (lf 31337759285257)) (node (lf 8120639529) (lf 1117012562409111628) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 7231925392399170682888) (lf 1794139) (lf 1794139)) (node (lf 8658067577) (lf 90166933192740) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 85767007469592) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 909808494965243924) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 6125057699778824273932) (lf 1892547) (lf 1892547)) (node (lf 3408183) (lf 7231970444888118886438) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 846770192460939306) (lf 1204357)) (node (lf 1581217) (lf 622616) (lf 1581217) (lf 1581217)) (node (lf 1663171) (lf 945860936114782244) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 765688909446594572) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3416479) (lf 111058459639856) (lf 1006739467)) (node (lf 101166412513416) (lf 117659019165736) (lf 101166412513416) (lf 101166412513416)) (node (lf 59928551710733) (lf 1062957277017636932) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855513644349823500462) (lf 7305649324896429572116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114909770817673) (lf 14362894422) (lf 8117477220718175928376) (lf 114909770817673)) (node (lf 7852204069) (lf 119860592590926) (lf 7852204069) (lf 7852204069)) (node (lf 51132995624981) (lf 6272631650169745866760) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 891794097059708948) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 6715371526736136437776) (lf 1062958370959196230) (lf 8043618171440365453450)) (node (lf 94905178124558541550665770) (lf 891787499385962504) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 7674692286165279014920) (lf 68725718605909) (lf 68725718605909)) (node (lf 3490065) (lf 828752499174735908) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3211609) (lf 7453367404769078444074) (lf 2483101701)) (node (lf 1368103) (lf 1080969471201902616) (lf 1368103) (lf 1368103)) (node (lf 56630687883271) (lf 1062954526560845862) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642281) (lf 8707664920497642422284) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143965709) (lf 1116999919636250640) (lf 7231952437086679138354) (lf 42333143965709)) (node (lf 91277957943849737030778894) (lf 1116985074618302504) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929432590) (lf 111058459811914) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 828743699055116308) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 1135014320159031342) (lf 8117450201319434911804) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 138554572243056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 6789149491433807593480) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658288700) (lf 990873289667346452) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230797) (lf 116557896908816) (lf 1062964968028962898) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 76972189679628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 8707754990291166740488) (lf 121510733455517) (lf 121510733455517)) (node (lf 3440927) (lf 891802893958037540) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 97863514603568) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 1135043453861691416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581641) (lf 12818645040) (lf 581641) (lf 581641)) (node (lf 16846250187) (lf 7305793435686459179020) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 119859854393368) (lf 7674755359649806499890) (lf 5301739535)) (node (lf 35737416572945) (lf 131953073193006) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436465169) (lf 12818743400) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 7674647256766074994708) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 1117005970372755534) (lf 990895279899902012) (lf 954848892909928580)) (node (lf 3825655833) (lf 954876376337989708) (lf 3825655833) (lf 3825655833)) (node (lf 135254360244374) (lf 846751500763267080) (lf 135254360244374) (lf 135254360244374)) (node (lf 1007727) (lf 6936741473815424745508) (lf 1007727) (lf 1007727))) (node (node (lf 270363) (lf 9150512881256066826256) (lf 270363) (lf 270363)) (node (lf 105565801365660) (lf 738671709124853780) (lf 105565801365660) (lf 105565801365660)) (node (lf 876645) (lf 6051198665889813790732) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 846767993437683750) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3539313) (lf 891820483057057840) (lf 1122313)) (node (lf 57727649128485) (lf 7822284264148849655836) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 105015709433912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554573168874) (lf 8707773006888699510796) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 26939175854089) (lf 878301994170105896) (lf 1062947376379822130) (lf 26939175854089)) (node (lf 1089973376418857106) (lf 113262583201856) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102158438020456222074355730) (lf 630578722407284744) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 7305757411287486660628) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 9663873040) (lf 8707800059272789360708) (lf 1269787)) (node (lf 66524816023577) (lf 8043735292514105196622) (lf 66524816023577) (lf 66524816023577)) (node (lf 104575551798932480008470554) (lf 8117369107938839773192) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658034753) (lf 6936777502612443775012) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237135) (lf 1116978477548142616) (lf 1237135) (lf 1237135)) (node (lf 96716463925156082222497824) (lf 990873288258060308) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925283) (lf 6789140486433576091660) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 846767997195878438) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 6936777505910978658346) (lf 1204359)) (node (lf 417827) (lf 14630469656) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 105014367158308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 882782497342357516) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3383707) (lf 1062963868517138480) (lf 9597722763)) (node (lf 10994736881380117200906) (lf 138549740404776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59929625501773) (lf 945864779774967878) (lf 59929625501773) (lf 59929625501773)) (node (lf 70926084186161) (lf 738671710534139924) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 936836693155233928) (lf 16107462768) (lf 8117504242315940200504) (lf 936836693155233928)) (node (lf 7852236821) (lf 117661971955796) (lf 7852236821) (lf 7852236821)) (node (lf 6241820741) (lf 6936714436824497684488) (lf 6241820741) (lf 6241820741)) (node (lf 16846315739) (lf 909808495569223700) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 7822176171160722800656) (lf 8707800062571324244042) (lf 51131384569877)) (node (lf 103916399648923) (lf 990866691188293640) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 846751504521461768) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408153) (lf 8117414159328276348964) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 7674737340853250474026) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 138546787221528) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 963883583311200390) (lf 882798991828877354) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 7674674273965792755724) (lf 1925227) (lf 1925227))) (node (node (lf 9887797112474035109892) (lf 548888) (lf 8707709977384637136946) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 9298113868637915480104) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 1062963868517261392) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880275) (lf 909808493555744788) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946361877) (lf 1116999922186387510) (lf 7453376421863937851452) (lf 1946361877)) (node (lf 135802102669491) (lf 8855401021365870575662) (lf 135802102669491) (lf 135802102669491)) (node (lf 120960574963860) (lf 747672311913824264) (lf 120960574963860) (lf 120960574963860)) (node (lf 139105067180221) (lf 6272640672762163413028) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638221) (lf 136349106503696) (lf 1062970466124005468) (lf 103914654638221)) (node (lf 68723839311931) (lf 882782499154460684) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353181) (lf 8707773004689676255240) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 936838889426518052) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 909828284765110320) (lf 4764803079)) (node (lf 1384489) (lf 7822176177757792567324) (lf 1384489) (lf 1384489)) (node (lf 5436383241) (lf 882810542271004722) (lf 5436383241) (lf 5436383241)) (node (lf 68726792478797) (lf 8117450174931155845132) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956875) (lf 878294296783290396) (lf 8707773027779420438578) (lf 9731956875)) (node (lf 11215908654132681310224) (lf 12214435894) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 62127843418129) (lf 6051162634893771505672) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712130803) (lf 801722105317441556) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 1117009268907638868) (lf 7453376426261984362564) (lf 5838675991)) (node (lf 66524816023607) (lf 963886874261880908) (lf 66524816023607) (lf 66524816023607)) (node (lf 991319) (lf 936823494652854280) (lf 991319) (lf 991319)) (node (lf 115457138689183988937637950) (lf 801730896981262372) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221207) (lf 9298122862643030704144) (lf 221207) (lf 221207)) (node (lf 138551150198940) (lf 105013292957716) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 6936642381429482881036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457327) (lf 91267250126886) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2751602697) (lf 3252619) (lf 990899676335603760) (lf 2751602697)) (node (lf 31339370061833) (lf 7822347314543632957468) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053962173398212802) (lf 105015977771068) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 936825696092291084) (lf 7584211023) (lf 7584211023))) (node (node (lf 44533509398537) (lf 12215148598) (lf 7305793459875714990136) (lf 44533509398537)) (node (lf 3825623061) (lf 131954281152576) (lf 3825623061) (lf 3825623061)) (node (lf 8929206034056162730178) (lf 666607514862911496) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445950943288) (lf 8117414150532183326740) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107144219) (lf 954842291477086224) (lf 945863681672626244) (lf 6107144219)) (node (lf 136901614297257) (lf 9150566961834990714964) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003542139091) (lf 6936804508817045258248) (lf 138003542139091) (lf 138003542139091)) (node (lf 3219847) (lf 7674647265562168016932) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 819747494782369816) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 105013293514772) (lf 106115557171361) (lf 106115557171361)) (node (lf 8929278100447367282850) (lf 7453223273088327909388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 882796794214907942) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 936839988938145830) (lf 90117)) (node (lf 4362346521) (lf 1080956277062172696) (lf 4362346521) (lf 4362346521)) (node (lf 1597507) (lf 882810541331480612) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 6567788564747913576460) (lf 7047258149) (lf 7047258149))) (node (node (lf 756683911430455428) (lf 3473785) (lf 990900775847247920) (lf 756683911430455428)) (node (lf 92919941079177) (lf 95668786282536) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162635) (lf 909834883244310596) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194319) (lf 76973599424524) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849055752) (lf 1335372) (lf 882806689014251576) (lf 82209907429036952849055752)) (node (lf 3422855189) (lf 14362001484) (lf 3422855189) (lf 3422855189)) (node (lf 1744981) (lf 7305577260705321746440) (lf 1744981) (lf 1744981)) (node (lf 2039992) (lf 7453367392674450538516) (lf 2039992) (lf 2039992))) (node (node (lf 12550643867) (lf 6198808649475800924176) (lf 107759925002308) (lf 12550643867)) (node (lf 136351858475176) (lf 738665112055087112) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003407790235) (lf 8117396129536604045320) (lf 138003407790235) (lf 138003407790235)) (node (lf 3211529) (lf 801730901410463780) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3539279) (lf 828755796904312874) (lf 1597579)) (node (lf 1351717) (lf 1080959575597105176) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 105014500917286) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 76972793659404) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 107212047581200) (lf 120953259130928) (lf 13624270987)) (node (lf 1053937981793255562) (lf 7896071247040891846696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551661581) (lf 108859436556358) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991998988336) (lf 7453232284685629177876) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10134659219) (lf 16912769148) (lf 1062950674377801784) (lf 10134659219)) (node (lf 11363716799950965997588) (lf 119861129461846) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 7852433429) (lf 8117306057544056471560) (lf 7852433429) (lf 7852433429)) (node (lf 9298289549712696230074) (lf 8707800032884510294036) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 9297915697060171284496) (lf 111058459885642) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 74774576095240) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492372788973043788) (lf 882780300735184904) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3391773) (lf 7453367401470543560740) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3293533) (lf 8707800044979138199594) (lf 10000343173)) (node (lf 96218610196615) (lf 1117009263874179096) (lf 96218610196615) (lf 96218610196615)) (node (lf 581701) (lf 105015708942384) (lf 581701) (lf 581701)) (node (lf 7181262891) (lf 7231970430594467725324) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 107215269134360) (lf 882803390479368242) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 102266258800686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416656526) (lf 115456506323026) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1126035163082014898) (lf 1062930883168043028) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 83418980732527781374738436) (lf 116561319460940) (lf 909830485801779260) (lf 83418980732527781374738436)) (node (lf 135801968418967) (lf 954868679756578880) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839151175) (lf 7305676339897124077576) (lf 5839151175) (lf 5839151175)) (node (lf 139104999932092) (lf 7305658340891777351716) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 121508719730829) (lf 9150449830861283524624) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389140541) (lf 990868890211549196) (lf 8389140541) (lf 8389140541)) (node (lf 778319) (lf 945830696323792904) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 990882084955062308) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 882808885621522480) (lf 13355786375)) (node (lf 26940786663433) (lf 102265050841116) (lf 26940786663433) (lf 26940786663433)) (node (lf 663561) (lf 97864320016434) (lf 663561) (lf 663561)) (node (lf 13429788191944845590604) (lf 7674737324360576057356) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892706443) (lf 954870333855924252) (lf 936846586813218866) (lf 13892706443)) (node (lf 3959873587) (lf 105565599039546) (lf 3959873587) (lf 3959873587)) (node (lf 131955422773392) (lf 6936606350433440595976) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880247) (lf 7674674278363839266836) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 1135024766928781398) (lf 7674755369545411149892) (lf 14429642887)) (node (lf 4362543129) (lf 1080981565829988428) (lf 4362543129) (lf 4362543129)) (node (lf 8120868889) (lf 74774575710216) (lf 8120868889) (lf 8120868889)) (node (lf 2023615) (lf 909817289648767012) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 10469212184) (lf 1319067) (lf 1319067)) (node (lf 516143) (lf 882786897200971796) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 666609717644263436) (lf 1876131) (lf 1876131)) (node (lf 3375413) (lf 801732000922091558) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 91267250585638) (lf 77978150488493595035746308)) (node (lf 1319069) (lf 12214255640) (lf 1319069) (lf 1319069)) (node (lf 680003) (lf 909832139095752740) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 8707610877302113878028) (lf 7852564549) (lf 7852564549))) (node (node (lf 92368641532038) (lf 3219847) (lf 936859778536783920) (lf 92368641532038)) (node (lf 101166412513444) (lf 11274911784) (lf 101166412513444) (lf 101166412513444)) (node (lf 42336231399437) (lf 990899676537126980) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 6789140490831622602772) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417976457) (lf 14228414548) (lf 891813888269008952) (lf 88520417976457)) (node (lf 4094107669) (lf 16912449612) (lf 4094107669) (lf 4094107669)) (node (lf 5704933397) (lf 8707529810309797806088) (lf 5704933397) (lf 5704933397)) (node (lf 8389615707) (lf 882786897804951572) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 9150287701274697891856) (lf 936857581124190278) (lf 12550627467)) (node (lf 33539064487979) (lf 882810539452432392) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126020867820175514) (lf 7231970428395444469768) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375377) (lf 7453313358275015016484) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3277139) (lf 846770195413827626) (lf 1089541)) (node (lf 125355601207458) (lf 1116992771199516696) (lf 125355601207458) (lf 125355601207458)) (node (lf 5302181895) (lf 882796792805621798) (lf 5302181895) (lf 5302181895)) (node (lf 1108016365720617126) (lf 7231925394598193938444) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7453250302387237781643) (lf 878301992559493136) (lf 7785480240) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 954855485617045544) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 111063493050442) (lf 1695823) (lf 1695823)) (node (lf 132507124990160) (lf 7231889370199221420052) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12013723795) (lf 963877534318641198) (lf 7453367414664683094076) (lf 12013723795)) (node (lf 65424633258023) (lf 136354072559706) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 6272640657369000624136) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329235005) (lf 8707809040083765051412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186389) (lf 105562780467216) (lf 114356994768976) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 738667311078342668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 7674737322161552801800) (lf 16980353243) (lf 16980353243)) (node (lf 3522845) (lf 7453376408669798318116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 846774590507466800) (lf 11074117765)) (node (lf 100617059360903) (lf 1135026961187029016) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047094343) (lf 111057050353712) (lf 7047094343) (lf 7047094343)) (node (lf 15906726059) (lf 846753702739410956) (lf 15906726059) (lf 15906726059))) (node (node (lf 85771571798148) (lf 116561319460888) (lf 8117459203021131530290) (lf 85771571798148)) (node (lf 35737416622097) (lf 116559910174766) (lf 35737416622097) (lf 35737416622097)) (node (lf 5436465229) (lf 120954064461916) (lf 5436465229) (lf 5436465229)) (node (lf 8121131093) (lf 7231925398996240449556) (lf 8121131093) (lf 8121131093))) (node (node (lf 954848892909928580) (lf 136352529055820) (lf 936852084371357756) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 9298113881832055013440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254360342726) (lf 765686711228645384) (lf 135254360342726) (lf 135254360342726)) (node (lf 1056887) (lf 747687705881919524) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615939724) (lf 1080943082922934288) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472891) (lf 105012756643852) (lf 139101174472891) (lf 139101174472891)) (node (lf 14765654176) (lf 1062924286098735112) (lf 14765654176) (lf 14765654176)) (node (lf 3326247) (lf 90167738957860) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 103361072824368) (lf 13355901063)) (node (lf 57727112241161) (lf 131951865233436) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 945857083193573432) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399416036) (lf 7748542315054057996300) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7600842263877932630150) (lf 1135014318951071772) (lf 990889782341763122) (lf 7600842263877932630150)) (node (lf 837769598262853778) (lf 136351925076026) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102157552558725185994768402) (lf 7674476113383164837896) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 8707691946493453205524) (lf 2039929) (lf 2039929))) (node (node (lf 1677893641) (lf 1135043458626453624) (lf 8707773037675025088580) (lf 1677893641)) (node (lf 8120639513) (lf 1135026961187029068) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278219) (lf 7305712368694143107080) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067569) (lf 1062939679261065252) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 954848888546885656) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 936853735786283028) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 6272631652368769122316) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 7453331373773036159014) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 882798990016774186) (lf 1335429)) (node (lf 303139) (lf 13825064984) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 945846088077295652) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 801717702841729036) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 3506557) (lf 945870276460675120) (lf 2885787659)) (node (lf 101166412497032) (lf 119858042454056) (lf 101166412497032) (lf 101166412497032)) (node (lf 51132727140421) (lf 1062957271447494724) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974385) (lf 7674584206371291693076) (lf 1974385) (lf 1974385))) (node (node (lf 720655664502898824) (lf 14631067738) (lf 909828286778523704) (lf 720655664502898824)) (node (lf 7852204053) (lf 131955220676686) (lf 7852204053) (lf 7852204053)) (node (lf 64327135158341) (lf 738665108900970504) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 891794097865015316) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 7084306408210998558736) (lf 108859436630086) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 909801897895477256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 8117414143935113560072) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522833) (lf 7231970443788607258660) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 882798992432857130) (lf 4630585349)) (node (lf 30239724216359) (lf 1116998268757737496) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 105014501474342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161833) (lf 801717707270930444) (lf 7584161833) (lf 7584161833))) (node (node (lf 9887580933094851559428) (lf 107212852920344) (lf 828760194950823986) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 1134999473396219944) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300615) (lf 945870277333106768) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 846758097833033748) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 878307492667850806) (lf 882808888037507132) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 138555109113976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 6936723444023752441864) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672121417788) (lf 1062930883168501780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730843) (lf 117657408552976) (lf 1062964968565866578) (lf 121508719730843)) (node (lf 1548349) (lf 860288693293219852) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 891787500795248648) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490079) (lf 909817291662245924) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 97864319909936) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 92369446043676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047012361) (lf 6980100144) (lf 7047012361) (lf 7047012361)) (node (lf 16846250155) (lf 7453367388276404027404) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 131954482479128) (lf 7748542335944778924082) (lf 5301723147)) (node (lf 62126769446953) (lf 136351119769646) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434513) (lf 7785480287) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147507) (lf 7748434233061047418900) (lf 8121147507) (lf 8121147507))) (node (node (lf 116558702747780) (lf 1135020368882270286) (lf 1062952873401057340) (lf 116558702747780)) (node (lf 8120639543) (lf 963883575726948428) (lf 8120639543) (lf 8120639543)) (node (lf 1108003719927611542) (lf 882780298319101960) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007711) (lf 7305676355290286866468) (lf 1007711) (lf 1007711))) (node (node (lf 270359) (lf 9150539902853831098384) (lf 270359) (lf 270359)) (node (lf 138551351550138) (lf 860278798225293332) (lf 138551351550138) (lf 138551351550138)) (node (lf 876647) (lf 666609713886167052) (lf 876647) (lf 876647)) (node (lf 3309867) (lf 882796790993518630) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1140924423) (lf 3178869) (lf 909834881834975280) (lf 1140924423)) (node (lf 31338833158153) (lf 9150449837458353291292) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291233316286277107722) (lf 882810542942093372) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554371817700) (lf 909804098328018956) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 26939175837705) (lf 963877533915988008) (lf 846777891995222072) (lf 26939175837705)) (node (lf 8929061901273685835922) (lf 116561118134336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410953392339) (lf 6051198663690790535176) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121131065) (lf 7453331363877431509012) (lf 8121131065) (lf 8121131065))) (node (node (lf 1946378259) (lf 783705503086870544) (lf 936856482417868868) (lf 1946378259)) (node (lf 66524279021593) (lf 8855392031758801862734) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608357357961242) (lf 801715507442368520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969217) (lf 7231925407792333471780) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564823) (lf 1134992876326060056) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 105013293416468) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 6936714439023520940044) (lf 1990851) (lf 1990851)) (node (lf 3440955) (lf 7305793449980110340134) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 7231925411090868355114) (lf 1335431)) (node (lf 1351843) (lf 16107044888) (lf 1351843) (lf 1351843)) (node (lf 125908377182341) (lf 90166933577764) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 891789696731316236) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3408255) (lf 114356994572336) (lf 10403029131)) (node (lf 90068884532267569981440010) (lf 7084369471799921393704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132727140365) (lf 990900776048754758) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722499121) (lf 747678905225494548) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936836693155217544) (lf 16107044931) (lf 936849884542795832) (lf 936836693155217544)) (node (lf 7852040213) (lf 119860995244116) (lf 7852040213) (lf 7852040213)) (node (lf 7852499029) (lf 7231862342004387381256) (lf 7852499029) (lf 7852499029)) (node (lf 16846315707) (lf 8707773011286746021908) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 7895963147455695224848) (lf 8707809069770579001418) (lf 51131384569869)) (node (lf 138001394393267) (lf 105012488110088) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556749) (lf 7305793433487435923464) (lf 68725718556749) (lf 68725718556749)) (node (lf 3424537) (lf 846766896878944292) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 891806191687614506) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 981897974504865816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 936842187357421610) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449976939) (lf 8117396131735627300876) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474236461060) (lf 1597464) (lf 846774594265645106) (lf 9887797112474236461060)) (node (lf 855780147877691534) (lf 9298122875837170237480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858267791) (lf 114356994695248) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880243) (lf 936830091722620948) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 864793393975787578) (lf 891816087292264508) (lf 46731190542357)) (node (lf 101717107859607) (lf 9150666020136072118318) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112082825364) (lf 8707610875103090622472) (lf 117112082825364) (lf 117112082825364)) (node (lf 139105067049149) (lf 747687701318516772) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682637) (lf 138548129792016) (lf 129750157590632) (lf 121506840682637)) (node (lf 4094124061) (lf 891789698409218060) (lf 4094124061) (lf 4094124061)) (node (lf 139103053717661) (lf 909801899304763400) (lf 139103053717661) (lf 139103053717661)) (node (lf 3227941) (lf 8707800041680603316260) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 990893079265738800) (lf 4765048839)) (node (lf 26940786663461) (lf 7895963154052764991516) (lf 26940786663461) (lf 26940786663461)) (node (lf 860229) (lf 882803389875388466) (lf 860229) (lf 860229)) (node (lf 68727060930637) (lf 882782499758440460) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956871) (lf 10940022812) (lf 909824989048946738) (lf 9731956871)) (node (lf 11216124835161333678120) (lf 116560447045686) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7583965201) (lf 6124949611188743929864) (lf 7583965201) (lf 7583965201)) (node (lf 16712130791) (lf 6936804515414115024916) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 1135023667417153620) (lf 7674737355146901635140) (lf 5838921751)) (node (lf 31339772715033) (lf 981901273039798348) (lf 31339772715033) (lf 31339772715033)) (node (lf 712729) (lf 945830694041813000) (lf 712729) (lf 712729)) (node (lf 2056439) (lf 828752495148138532) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 9150566924451595370512) (lf 221199) (lf 221199)) (node (lf 138551351550108) (lf 860285395295158292) (lf 138551351550108) (lf 138551351550108)) (node (lf 1892581) (lf 7231790286609372577804) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 6936777503711955402790) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2751668233) (lf 3375481) (lf 107759119401008) (lf 2751668233)) (node (lf 57728186064937) (lf 8855392004271011168284) (lf 57728186064937) (lf 57728186064937)) (node (lf 981897982089117834) (lf 103361878417468) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 945832895347048460) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907356971112272592904) (lf 13087719478) (lf 7453367412465659838520) (lf 82209907356971112272592904)) (node (lf 7852204083) (lf 136352327729216) (lf 7852204083) (lf 7852204083)) (node (lf 8043744303020015894674) (lf 6567707497755597504520) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040054) (lf 846758100785922068) (lf 2040054) (lf 2040054))) (node (node (lf 3959644179) (lf 981863889643962384) (lf 990899677141106756) (lf 3959644179)) (node (lf 136902151184553) (lf 860264503768612872) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733439131) (lf 7231952413996934955016) (lf 121510733439131) (lf 121510733439131)) (node (lf 3285391) (lf 7748434241857140441124) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 864783491727163416) (lf 2214830105) (lf 2214830105)) (node (lf 869299194305118368) (lf 860278799299035172) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876069) (lf 738667311682322444) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 7674737338654227218470) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 8707800042780114944038) (lf 548869)) (node (lf 4362346513) (lf 1116985074618007576) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 882795693293994020) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 6936723446222775697420) (lf 7852630117) (lf 7852630117))) (node (node (lf 79174032212100) (lf 3506553) (lf 108858631045168) (lf 79174032212100)) (node (lf 101716168335497) (lf 100066832859176) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388921869) (lf 936856481008582724) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194287) (lf 1062926485658894348) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724190736521) (lf 1597516) (lf 8707746009480191049784) (lf 79724190736521)) (node (lf 7852154917) (lf 14630469708) (lf 7852154917) (lf 7852154917)) (node (lf 6241820755) (lf 7453151213295266594824) (lf 6241820755) (lf 6241820755)) (node (lf 2056315) (lf 7674728321559367811092) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 85771570872336) (lf 1062957271984472132) (lf 14698127515)) (node (lf 1116998273120780456) (lf 860278797419986952) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1126020867820241098) (lf 828737105206640648) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244301) (lf 6936804524210208047140) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3162451) (lf 7231970447087142141994) (lf 1335443)) (node (lf 10773348921001831055364) (lf 1116988373152940056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 860285396503117862) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1062926485121531916) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476885643) (lf 10939924496) (lf 1062970465587003440) (lf 11476885643)) (node (lf 1053944578863022218) (lf 8043645199630836695080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625468941) (lf 936859779543466058) (lf 59929625468941) (lf 59929625468941)) (node (lf 111225898279995991730552880) (lf 747678908983590932) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403094675) (lf 16913031292) (lf 101162855235640) (lf 10403094675)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 738665112659066888) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 936830094138802196) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 95667175669776) (lf 1062960570519355466) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 860268902083624972) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839352759550854397980) (lf 8707745983091911983112) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3440925) (lf 882795693897973796) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 1062942977796407338) (lf 11074084997)) (node (lf 127005338443943) (lf 1135023662652096536) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047012421) (lf 103360468844592) (lf 7047012421) (lf 7047012421)) (node (lf 16040960235) (lf 7305757406889440149516) (lf 16040960235) (lf 16040960235))) (node (node (lf 79174300680324) (lf 10939367448) (lf 8707746006181656166450) (lf 79174300680324)) (node (lf 35737416622121) (lf 105564793733166) (lf 35737416622121) (lf 35737416622121)) (node (lf 1071971074416623758) (lf 120959097700444) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566579) (lf 81371645476884) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108525670547) (lf 117660831105100) (lf 8707773033276978577468) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 963875879145537600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 7453250292487068925960) (lf 135804116164807) (lf 135804116164807)) (node (lf 1139548160517701820) (lf 8117315080136474017828) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6936696433977169445004) (lf 927820693310636048) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311901) (lf 105012756545548) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832771233) (lf 990866691792273416) (lf 14832771233) (lf 14832771233)) (node (lf 3211559) (lf 8707854084876131860516) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 891816085010481200) (lf 11208351879)) (node (lf 57727649128487) (lf 105563585773596) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047094281) (lf 105015306780722) (lf 7047094281) (lf 7047094281)) (node (lf 13429788193594314358860) (lf 891789699013197836) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11745222791) (lf 963877533110681628) (lf 945853785262669874) (lf 11745222791)) (node (lf 63225878470707) (lf 12482871354) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728595) (lf 7231754255613330292744) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 7748461254658811691028) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 1117012567442522202) (lf 7748542345840383574084) (lf 14429905047)) (node (lf 8120705081) (lf 1135024762163740748) (lf 8120705081) (lf 8120705081)) (node (lf 991257) (lf 6789203534629336137736) (lf 991257) (lf 991257)) (node (lf 1958079) (lf 936838887815643172) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 783712100156669976) (lf 1319063) (lf 1319063)) (node (lf 1581247) (lf 891817739512496148) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 8707529812508821061644) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 828753597881057318) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1062940779310055462) (lf 1106053)) (node (lf 12953329809) (lf 12482723864) (lf 12953329809) (lf 12953329809)) (node (lf 1614019) (lf 909817291058266148) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 747674511742386188) (lf 7852564517) (lf 7852564517))) (node (node (lf 92368641532036) (lf 3375485) (lf 990902974870536240) (lf 92368641532036)) (node (lf 92919873962120) (lf 113260972589096) (lf 92919873962120) (lf 92919873962120)) (node (lf 59929625469003) (lf 107764958167108) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911023) (lf 6936714443421567451156) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697043081) (lf 14228676692) (lf 8707755016679445807160) (lf 114908697043081)) (node (lf 7852236857) (lf 116562057658446) (lf 7852236857) (lf 7852236857)) (node (lf 51132995625029) (lf 666607519426314248) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 8707745989688981749780) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 92368640737296) (lf 8707800060372300988486) (lf 14698111115)) (node (lf 32439015923739) (lf 882780300131205128) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020317460381850) (lf 7305757404690416893960) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408145) (lf 828752498369429540) (lf 3408145) (lf 3408145)))) (node (node (node (lf 872488965) (lf 3293523) (lf 846770196219133994) (lf 872488965)) (node (lf 1026913085091496068) (lf 105558217064472) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5839052807) (lf 945847187588923430) (lf 5839052807) (lf 5839052807)) (node (lf 7584161895) (lf 7305712370893166362636) (lf 7584161895) (lf 7584161895))) (node (node (lf 1155085) (lf 954870333050617872) (lf 129750157590576) (lf 1155085)) (node (lf 61026184060967) (lf 981877083783921704) (lf 61026184060967) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 111057654505546) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175186128) (lf 8707628896098669903892) (lf 16175186128) (lf 16175186128))) (node (node (lf 14161207443) (lf 981891932828155950) (lf 7674728343549600366652) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 138553095848026) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330785989) (lf 747672308155727880) (lf 121510330785989) (lf 121510330785989)) (node (lf 68726792364093) (lf 945837293393559572) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230805) (lf 9664299024) (lf 1062963869054238800) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 860278797688422412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 7748524298456525225992) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 891802893152731172) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 882803388063301680) (lf 13221601413)) (node (lf 127005875364007) (lf 1117024657037197336) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436399625) (lf 114355585286192) (lf 5436399625) (lf 5436399625)) (node (lf 16040943819) (lf 8707709956493916209164) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 117658683621400) (lf 891810589734125618) (lf 1171471)) (node (lf 62126769446959) (lf 117659421818926) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434573) (lf 129755190755432) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566549) (lf 7305712375291212873748) (lf 8389566549) (lf 8389566549))) (node (node (lf 116558702747794) (lf 954876383787122766) (lf 990895279094595644) (lf 116558702747794)) (node (lf 1515577) (lf 8855401031261475225664) (lf 1515577) (lf 1515577)) (node (lf 118211594469526) (lf 801715503818473480) (lf 118211594469526) (lf 118211594469526)) (node (lf 1056863) (lf 6567806592340562624548) (lf 1056863) (lf 1056863))) (node (node (lf 8117414155484147122316) (lf 1116971880478769168) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021021) (lf 76973599350796) (lf 139100906021021) (lf 139100906021021)) (node (lf 1704096) (lf 74774576168968) (lf 1704096) (lf 1704096)) (node (lf 3162411) (lf 1062939679798427684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 1062952873400696880) (lf 13356032135)) (node (lf 31339370061861) (lf 136349911810076) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291233317385855918146) (lf 990896933730746424) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135039063399416036) (lf 8117477196528920117260) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 11275624488) (lf 1062947375842918450) (lf 1187857)) (node (lf 1089973376620322978) (lf 138550948364346) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102158438002440724053245970) (lf 630578721601978376) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528440295481) (lf 828743703081713684) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825410069) (lf 702640708586242064) (lf 909834884653596740) (lf 3825410069)) (node (lf 35737953443865) (lf 1117024657037197388) (lf 35737953443865) (lf 35737953443865)) (node (lf 67626072629275) (lf 7453286321284087955464) (lf 67626072629275) (lf 67626072629275)) (node (lf 8658067521) (lf 90167738499108) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269903) (lf 981870486713761816) (lf 1269903) (lf 1269903)) (node (lf 1581121) (lf 936830092729516052) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 738667307924226060) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 7674692302657953431590) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 93465468076074) (lf 1597573)) (node (lf 319523) (lf 14227767320) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 990896932388569124) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 828739301008605196) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033271307) (lf 3539325) (lf 990906273405468720) (lf 5033271307)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 107764958265412) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695761) (lf 738671709728833556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936828446616682632) (lf 14631329882) (lf 8707773031077955321912) (lf 936828446616682632)) (node (lf 4093943829) (lf 136353267253326) (lf 4093943829) (lf 4093943829)) (node (lf 46734814781461) (lf 6567779555349635563528) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599003) (lf 7674755343157132083220) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 756683907336044560) (lf 1062958371496099910) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 936823495659749384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 846751503716155400) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293461) (lf 7305757420083579682852) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 8707746001783609655338) (lf 1409392645)) (node (lf 56627600613383) (lf 116553870311448) (lf 56627600613383) (lf 56627600613383)) (node (lf 127008023109831) (lf 860288695306485802) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032745) (lf 7231952416195958210572) (lf 8121032745) (lf 8121032745))) (node (node (lf 9887797105876965343236) (lf 286744) (lf 828760195756130354) (lf 9887797105876965343236)) (node (lf 131403384971431) (lf 7822347321140702724136) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967755) (lf 990906273606893648) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 882786895388868628) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 954870335600754742) (lf 8707746011679214305340) (lf 1220629)) (node (lf 101717107957927) (lf 7896071250339426730030) (lf 101717107957927) (lf 101717107957927)) (node (lf 120960574963908) (lf 7231871349203642138632) (lf 120960574963908) (lf 120960574963908)) (node (lf 114852675792886373586534460) (lf 81371645935636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88521223348365) (lf 119856431841296) (lf 1062970465587101788) (lf 88521223348365)) (node (lf 4362575931) (lf 846753702135431180) (lf 4362575931) (lf 4362575931)) (node (lf 16980353237) (lf 8117477194329896861704) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 8707773020082839044132) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3211625) (lf 882806686598234160) (lf 1105927)) (node (lf 8486322021408760414342) (lf 7084306414808068325404) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 663621) (lf 129749620613168) (lf 663621) (lf 663621)) (node (lf 15772246187) (lf 7674728317161321299980) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723143) (lf 136352529055768) (lf 8117477217419641045042) (lf 5301723143)) (node (lf 62125695639569) (lf 138550143057966) (lf 62125695639569) (lf 62125695639569)) (node (lf 7583965261) (lf 129750157590623) (lf 7583965261) (lf 7583965261)) (node (lf 8121147447) (lf 801722104512135188) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 963886881576763476) (lf 103361878491196) (lf 1237015)) (node (lf 35737953558569) (lf 981897974504865868) (lf 35737953558569) (lf 35737953558569)) (node (lf 712789) (lf 891787497708060680) (lf 712789) (lf 712789)) (node (lf 974959) (lf 765702103586127908) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 9298113855443775946768) (lf 270351) (lf 270351)) (node (lf 1135012671898730652) (lf 747678908379611156) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 6567707499954620760076) (lf 942183) (lf 942183)) (node (lf 3326251) (lf 990883183661023270) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 936856480001851440) (lf 22541666230281)) (node (lf 57728185999397) (lf 954848888547278876) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291233317385788735498) (lf 882808887433527356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554573168868) (lf 936825695286984716) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 44531361882121) (lf 1116999921246863400) (lf 8707709980683172020280) (lf 44531361882121)) (node (lf 4094107699) (lf 117660629778496) (lf 4094107699) (lf 4094107699)) (node (lf 133605092925651) (lf 6124985639985762959368) (lf 133605092925651) (lf 133605092925651)) (node (lf 70926621024313) (lf 7674692292762348781588) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1946378251) (lf 864770297587499024) (lf 8117513256112264724548) (lf 1946378251)) (node (lf 106115288719529) (lf 9298113889528636407886) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357895706) (lf 8707664918298619166728) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 7305712384087305895972) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 11274616856) (lf 1564815) (lf 1564815)) (node (lf 96718788228421268288176160) (lf 81370840555540) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990819) (lf 7231862344203410636812) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 882796793409601574) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 8707664936990316838954) (lf 1597575)) (node (lf 1368227) (lf 16643981336) (lf 1368227) (lf 1368227)) (node (lf 125358554259650) (lf 1062939679261450276) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274535) (lf 909804095509233676) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3441023) (lf 990907372917112880) (lf 11476770955)) (node (lf 102816082649227) (lf 9150404808059149271080) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928820162573) (lf 108864469794886) (lf 59928820162573) (lf 59928820162573)) (node (lf 70926084153393) (lf 6567788569145960087572) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1204243) (lf 16107724912) (lf 8707800052675719594040) (lf 1204243)) (node (lf 11363464596172407341076) (lf 131955623329876) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 6241820693) (lf 7305649318299359805448) (lf 6241820693) (lf 6241820693)) (node (lf 16846250203) (lf 909808496374530068) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 8043537100045640073232) (lf 990902975675990090) (lf 85835946946058649289785356)) (node (lf 103916399583387) (lf 74773770788872) (lf 103916399583387) (lf 103916399583387)) (node (lf 51132995575837) (lf 7453367386077380771848) (lf 51132995575837) (lf 51132995575837)) (node (lf 3473689) (lf 8707709969688055742500) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 8707755008982864412714) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 1135020364117164056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 945849386612178986) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 828739304229896204) (lf 8255283307) (lf 8255283307))) (node (node (lf 86321394720907) (lf 107214061027352) (lf 7305793456577180106802) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 9298140890235679752232) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405666967695) (lf 990907373118521426) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315731) (lf 945837291111579668) (lf 16846315731) (lf 16846315731))) (node (node (lf 5704458261) (lf 1116999922857476160) (lf 8707755018878469062716) (lf 5704458261)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 747672312719130632) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104127525053) (lf 6789149506826970382372) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386137229) (lf 7895990169053459496976) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107771) (lf 909804096918732812) (lf 8389107771) (lf 8389107771)) (node (lf 1135028616763703452) (lf 936823496263729160) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3260709) (lf 936838890231824420) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3260781) (lf 101162049536048) (lf 9597689991)) (node (lf 31338833174565) (lf 8043537106642709839900) (lf 31338833174565) (lf 31338833174565)) (node (lf 565257) (lf 891817741525762098) (lf 565257) (lf 565257)) (node (lf 13429788193594314408036) (lf 8707745985290935238668) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745239183) (lf 13087506460) (lf 7748569357542543196210) (lf 11745239183)) (node (lf 11216124826914795094032) (lf 117659958689846) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16174948559) (lf 630578717843881992) (lf 16174948559) (lf 16174948559)) (node (lf 16712130775) (lf 7231952420594004721684) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 981902379597906006) (lf 891820485338775620) (lf 12282159251)) (node (lf 66524279136297) (lf 1080980466318344268) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120885273) (lf 990866690986606600) (lf 8120885273) (lf 8120885273)) (node (lf 2056431) (lf 846766893926055972) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 9150666003643397701648) (lf 188431) (lf 188431)) (node (lf 532543) (lf 801722103908155412) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 7453151215494289850380) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 7231925408891845099558) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79790579942186610048679940) (lf 3408249) (lf 1062957271447273520) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 9150539909450900865052) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053955576127045770) (lf 891820491177246788) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 990868890815528972) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429028706310520840) (lf 12483584058) (lf 7674728341350577111096) (lf 82209907429028706310520840)) (node (lf 4094058533) (lf 138551351017536) (lf 4094058533) (lf 4094058533)) (node (lf 8929188018558074372242) (lf 6789068426640514777096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712122552) (lf 8707709960891962720276) (lf 16712122552) (lf 16712122552))) (node (node (lf 6107389979) (lf 1080943082922508304) (lf 8707854102468317904964) (lf 6107389979)) (node (lf 105565532897448) (lf 860268901815189512) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003542139083) (lf 7305739390291907379208) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293443) (lf 8117369123332002562084) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 927833887449874456) (lf 2214830097) (lf 2214830097)) (node (lf 869299194305118368) (lf 765702102982148132) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315726437) (lf 8707601870102859120652) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 891803992664358950) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 8707854085975643488294) (lf 90119)) (node (lf 10805813393) (lf 1134999473395925016) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 891817740586237988) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 7231871351402665394188) (lf 7315693637) (lf 7315693637))) (node (node (lf 756683911430455428) (lf 3539321) (lf 1062958370958917680) (lf 756683911430455428)) (node (lf 101716168319113) (lf 102265856147496) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132458688581) (lf 945863686705791044) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943823) (lf 738671705970737172) (lf 16040943823) (lf 16040943823))) (node (node (lf 114908697059469) (lf 13825761358) (lf 882806689819557944) (lf 114908697059469)) (node (lf 7852154901) (lf 16107044940) (lf 7852154901) (lf 7852154901)) (node (lf 5704933445) (lf 7748299118475156291592) (lf 5704933445) (lf 5704933445)) (node (lf 8389615731) (lf 7748515297854340235284) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627475) (lf 7084252365015470014480) (lf 909835983359918150) (lf 12550627475)) (node (lf 136352328261800) (lf 74773166424072) (lf 136352328261800) (lf 136352328261800)) (node (lf 990912328639266970) (lf 8707691939896383438856) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 7231952429390097743908) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3195219) (lf 7453331375972059414570) (lf 1597587)) (node (lf 125905424130181) (lf 1135002771930857496) (lf 125905424130181) (lf 125905424130181)) (node (lf 5839118407) (lf 860288695038050342) (lf 5839118407) (lf 5839118407)) (node (lf 16577781927) (lf 76973598965772) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624369291) (lf 13087408144) (lf 120954064437296) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 9150449844055423057960) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344237589254090412032012) (lf 945866978798223434) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192107217) (lf 8707610881700160389140) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 107214061273134) (lf 1062950674914705464) (lf 12013707411)) (node (lf 31339772796967) (lf 136353804124246) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995510293) (lf 8707601867903835865096) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366109) (lf 8117513229723985657876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 100065222246416) (lf 990906274210873424) (lf 85837127663781805736230924)) (node (lf 138001260109979) (lf 666609717040283660) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839492372788570325020) (lf 882780301540491272) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3473693) (lf 8707745998485074772004) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 1062942978333311018) (lf 13221568645)) (node (lf 100616656707719) (lf 1080983764853276696) (lf 100616656707719) (lf 100616656707719)) (node (lf 4765294601) (lf 107764957872176) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 7453331359479384997900) (lf 16846266603) (lf 16846266603))) (node (node (lf 85771571798154) (lf 13086851096) (lf 882803391284674610) (lf 85771571798154)) (node (lf 26941189333009) (lf 11677564974) (lf 26941189333009) (lf 26941189333009)) (node (lf 1071970524325265550) (lf 120953259155548) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727597867093) (lf 6789203541226405904404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108525670533) (lf 119859854393420) (lf 936852083566051388) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 981890277923455040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 7674611221371986198536) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104060407996) (lf 747687705076613156) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 8117288054694580748428) (lf 963849490866470928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107741) (lf 76972794044428) (lf 8389107741) (lf 8389107741)) (node (lf 1802448) (lf 8707854069482969071624) (lf 1802448) (lf 1802448)) (node (lf 3227943) (lf 990882085760368676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 909830483788398640) (lf 13355835527)) (node (lf 31338833174537) (lf 116558702215196) (lf 31338833174537) (lf 31338833174537)) (node (lf 860169) (lf 97864320278578) (lf 860169) (lf 860169)) (node (lf 139104396091627) (lf 8707754992490189996044) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706439) (lf 981891931620196380) (lf 945853786067976242) (lf 13892706439)) (node (lf 102816619585683) (lf 116560715481146) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618231379) (lf 7305541231908302716936) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 8117396136133673811988) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 1135026965952036954) (lf 8117477227315245695044) (lf 963870385950048390)) (node (lf 3825541145) (lf 1080983764853276748) (lf 3825541145) (lf 3825541145)) (node (lf 1549304248285167640) (lf 6936777487219280986120) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 137455464202430) (lf 990882084149395492) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 1319055) (lf 864776894657298456) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 891794096455729172) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 666609718449569804) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 8707691956389057855526) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 828755793683021866) (lf 1138821)) (node (lf 1319057) (lf 12885426200) (lf 1319057) (lf 1319057)) (node (lf 1630403) (lf 936838888822538276) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 6567806579146423091212) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3391869) (lf 1062960569982206000) (lf 1138699)) (node (lf 828755251310133384) (lf 116559507521576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132458688525) (lf 107759119622212) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 7231862348601457147924) (lf 16040714415) (lf 16040714415))) (node (node (lf 114909770817677) (lf 14362632278) (lf 891813889074315320) (lf 114909770817677)) (node (lf 3825508373) (lf 117661569302606) (lf 3825508373) (lf 3825508373)) (node (lf 64327672045651) (lf 6125057697579801018376) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255135803) (lf 882786898610257940) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 6420223621556246741008) (lf 990900776652734534) (lf 14698373275)) (node (lf 67623924949035) (lf 891817738707189768) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 7453331357280361742344) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 8707691955289546227748) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 7305793452179133595690) (lf 1409359877)) (node (lf 125355399856260) (lf 954868679756480536) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630151012359) (lf 105014501376038) (lf 56630151012359) (lf 56630151012359)) (node (lf 8121098345) (lf 801717706465624076) (lf 8121098345) (lf 8121098345))) (node (node (lf 42333143932939) (lf 963877532305375248) (lf 6936804531906789441586) (lf 42333143932939)) (node (lf 91277957943850287122169870) (lf 1080956277062467624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 1062960569982378058) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175169744) (lf 801722100888240148) (lf 16175169744) (lf 16175169744))) (node (node (lf 12013756563) (lf 1116999921649516590) (lf 7748515319844572790844) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 136355548954736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785941) (lf 6567788562548890320904) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658419772) (lf 990873288862040084) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186381) (lf 113259361976336) (lf 990907374527807570) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 765688908842614796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766869) (lf 891787499989942280) (lf 139103053766869) (lf 139103053766869)) (node (lf 3408159) (lf 8707755005684329529380) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3260771) (lf 936846584397054000) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 1135039055815114776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 860231) (lf 115455096930352) (lf 860231) (lf 860231)) (node (lf 16040943787) (lf 846753703544717324) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 117660831105048) (lf 891810590539431986) (lf 3154255887)) (node (lf 62125695688721) (lf 119858445107246) (lf 62125695688721) (lf 62125695688721)) (node (lf 7583965263) (lf 129749620686943) (lf 7583965263) (lf 7583965263)) (node (lf 112434676557187077582389332) (lf 7453286327881157722132) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 116558232961156) (lf 963883583041880142) (lf 8707854098070271393852) (lf 116558232961156)) (node (lf 4362543159) (lf 9150666030031676768320) (lf 4362543159) (lf 4362543159)) (node (lf 135254360342678) (lf 828737101985349640) (lf 135254360342678) (lf 135254360342678)) (node (lf 1007735) (lf 6789167521225479897124) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615890572) (lf 7822347307946563190800) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 860277698713649172) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 1062924286635638792) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 765703203097755686) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 103361878130736) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 138548935098396) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 105015709335608) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957302051044) (lf 909804097522712588) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 26939175854093) (lf 13087604776) (lf 97864320352306) (lf 26939175854093)) (node (lf 1089971177395601554) (lf 12885524544) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102158438020455122562727954) (lf 8707493781512778776584) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131113) (lf 7231970434992514236436) (lf 8121131113) (lf 8121131113))) (node (node (lf 84626873552489231146975240) (lf 756683904919994384) (lf 936856481612562500) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 1135043453861691468) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608357357961290) (lf 7748434226463977652232) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658034801) (lf 6789203550022498926628) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564827) (lf 1080949679992307736) (lf 1564827) (lf 1564827)) (node (lf 35738222010417) (lf 945837291984273428) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 6567779557548658819084) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 846767996390572070) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 93466273382442) (lf 1138823)) (node (lf 352291) (lf 14362001432) (lf 352291) (lf 352291)) (node (lf 5704884293) (lf 990882084351082532) (lf 5704884293) (lf 5704884293)) (node (lf 129757741613220) (lf 846753699786522636) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 5033517067) (lf 3359103) (lf 114356189265968) (lf 5033517067)) (node (lf 10994736874783047434250) (lf 136350717116456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535388872717) (lf 107759924928580) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695729) (lf 8707601874500905631764) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936836693155233932) (lf 16107044899) (lf 909828287583830072) (lf 936836693155233932)) (node (lf 7852236837) (lf 138552290541646) (lf 7852236837) (lf 7852236837)) (node (lf 64327135158293) (lf 6789140484234552836104) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598971) (lf 7748542319452104507412) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 7600815242275805528080) (lf 936859780147445834) (lf 51129237020685)) (node (lf 103916399648939) (lf 945830694914506760) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 8707709954294892953608) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326229) (lf 7674692301558441803812) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 882798993238163498) (lf 2483134469)) (node (lf 56628003266567) (lf 119852807847960) (lf 56628003266567) (lf 56628003266567)) (node (lf 1035945575865442498) (lf 882810541734133802) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807751488355205487820840) (lf 7453313345080875483148) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887797112474236461066) (lf 1335320) (lf 8117414167024857743410) (lf 9887797112474236461066)) (node (lf 131403384971407) (lf 8855392010868080934952) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858300559) (lf 114356189388880) (lf 114912858300559) (lf 114912858300559)) (node (lf 7718199347) (lf 891794094777827348) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946329107) (lf 963877534855512118) (lf 882808888842813500) (lf 1946329107)) (node (lf 101717107957911) (lf 9150449847353957941294) (lf 101717107957911) (lf 101717107957911)) (node (lf 990909030104334484) (lf 8117315064743311228936) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139105067180253) (lf 1062930883705405460) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914654638229) (lf 131951059927056) (lf 120954064535644) (lf 103914654638229)) (node (lf 35738222026781) (lf 882810539720867852) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832803997) (lf 909801898499457032) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 909817292467552292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 891813885987192880) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 756690504405811228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094341) (lf 7785406512) (lf 7047094341) (lf 7047094341)) (node (lf 1941613) (lf 7748515293456293724172) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 138551552344088) (lf 909824988243640370) (lf 5301985295)) (node (lf 62126769446929) (lf 105565330604086) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436448785) (lf 5460866824533992112136) (lf 5436448785) (lf 5436448785)) (node (lf 7986667575) (lf 8707664924895688933396) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 981901280086278228) (lf 1062952873937961020) (lf 3691192343)) (node (lf 35737953558553) (lf 1080977167783411788) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839167513) (lf 909801896485978120) (lf 5839167513) (lf 5839167513)) (node (lf 909407) (lf 8707628904894762926116) (lf 909407) (lf 909407))) (node (node (lf 778273) (lf 8855401004873196158992) (lf 778273) (lf 778273)) (node (lf 1135012671898730652) (lf 765693306889125908) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 6789068428839538032652) (lf 942187) (lf 942187)) (node (lf 3359023) (lf 91266444820518) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1677860873) (lf 3342709) (lf 945863679390810160) (lf 1677860873)) (node (lf 57727112224777) (lf 981870486714155036) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 936852082962071612) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 8707800028486463782924) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 11678277678) (lf 846777892800528440) (lf 44533509398541)) (node (lf 3825623077) (lf 119859653066816) (lf 3825623077) (lf 3825623077)) (node (lf 133605361361107) (lf 6272559592575707807752) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121032761) (lf 7748479269057321205780) (lf 8121032761) (lf 8121032761))) (node (node (lf 3959660571) (lf 79169937670160) (lf 8707809066472044118084) (lf 3959660571)) (node (lf 136902151184567) (lf 8043744303011894837332) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439179) (lf 801715508247674888) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 7453286336677250744356) (lf 3195139) (lf 3195139))) (node (node (lf 855771900466610318) (lf 783718697226534936) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 96718788228421268019740704) (lf 1062930883168428052) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1597603) (lf 7305649320498383061004) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 8707745999584586399782) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 801734199945347114) (lf 1204363)) (node (lf 1400995) (lf 16912449560) (lf 1400995) (lf 1400995)) (node (lf 116561454579844) (lf 105014367256612) (lf 116561454579844) (lf 116561454579844)) (node (lf 6912794663) (lf 936825693676109836) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3473791) (lf 115455700910128) (lf 13624254603)) (node (lf 837765199679471754) (lf 864783492532666408) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625468997) (lf 108858631249990) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129454063665) (lf 6789149498030877360148) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570207763) (lf 16644333688) (lf 8707854095871248138296) (lf 5570207763)) (node (lf 11363716799950966112292) (lf 136353669906516) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 7852433477) (lf 7453223270889304653832) (lf 7852433477) (lf 7852433477)) (node (lf 16846250171) (lf 8117504222524730900500) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 8855193839290336739344) (lf 8707854105766852788298) (lf 85837127537679366701088780)) (node (lf 138001394393259) (lf 1062924286098661384) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556701) (lf 7674728314962298044424) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490073) (lf 846766897684250660) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3244381) (lf 909820590197129258) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 981901273039798296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 105014769811498) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 8707691942095406694412) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720901) (lf 107214597963800) (lf 7453367409167124955186) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 9150666016837537234984) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405532717199) (lf 115455701016658) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 990873288056373268) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946329093) (lf 113262784528460) (lf 7748542341442337062972) (lf 1946329093)) (node (lf 100617327796375) (lf 9150449851752004452406) (lf 100617327796375) (lf 100617327796375)) (node (lf 120960574849172) (lf 765686706665242632) (lf 120960574849172) (lf 120960574849172)) (node (lf 139105000063196) (lf 6936723459416915230756) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 121506572181645) (lf 9150368766067990708240) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860061) (lf 936825694683004940) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 8707800026287440527368) (lf 778331) (lf 778331)) (node (lf 3309861) (lf 945846088681275428) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 1062950674377408560) (lf 10134560903)) (node (lf 22542605918217) (lf 9297915703657241051164) (lf 22542605918217) (lf 22542605918217)) (node (lf 7046995977) (lf 936846585403932722) (lf 7046995977) (lf 7046995977)) (node (lf 13429734148749317144652) (lf 882782500563746828) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892722831) (lf 878301993364799516) (lf 8117504239017405317170) (lf 13892722831)) (node (lf 11216124835161333628944) (lf 131953610063926) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14027448465) (lf 6567671468958578475016) (lf 14027448465) (lf 14027448465)) (node (lf 16712130743) (lf 7305739396888977145876) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 1080981571400237142) (lf 8707755023276515573828) (lf 14429642899)) (node (lf 66524279136281) (lf 1117009263874179148) (lf 66524279136281) (lf 66524279136281)) (node (lf 991317) (lf 74773770403848) (lf 991317) (lf 991317)) (node (lf 2056383) (lf 882795691481890852) (lf 2056383) (lf 2056383))) (node (node (lf 778255) (lf 9298275985030361579536) (lf 778255) (lf 778255)) (node (lf 516155) (lf 828743701672427540) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 7748299120674179547148) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 801732000116785190) (lf 3244337) (lf 3244337)))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 107759924707376) (lf 92918464454791)) (node (lf 57728185999369) (lf 8855401011470265925660) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173196812426) (lf 891820484734795844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 8707854071681992327180) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907429036952849072140) (lf 12886237248) (lf 7748515317645549535288) (lf 82209907429036952849072140)) (node (lf 4094058517) (lf 13825065036) (lf 4094058517) (lf 4094058517)) (node (lf 8929206032956583854226) (lf 6936642379230459625480) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712122552) (lf 846758101591228436) (lf 16712122552) (lf 16712122552))) (node (node (lf 10537361555) (lf 1116971880478343184) (lf 990899677946413124) (lf 10537361555)) (node (lf 1116998273120780456) (lf 666607518017028104) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 121510733373595) (lf 7453313342881852227592) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326211) (lf 801730900605157412) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 954855485616750616) (lf 4362346525) (lf 4362346525)) (node (lf 106115624304800) (lf 860288694903832612) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852597349) (lf 738667312487628812) (lf 7852597349) (lf 7852597349)) (node (lf 3473729) (lf 909818391173873702) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p32473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c8ea42f384420bca176c22105d90bc611082f0854f087c153443f881e10fa21dc40f087510de20784368873103c21c447d882211f223fc41108fd13fe20984fe87f70f941fd51c988224722955c40f257d4a4e10f92928bef17dc955526d841249b291ac221246948461f49210a59f1a14356479b91021e6a15fc24f04aa188c15f52cd82520542041c2bb01ca037404147af8f5e07823f5c8810fd54b2e34286a8a593060c0e252c784120ffa962c61108454b0e33386690bf14b063b382b903ed4afe0368629087d4af607280e100514aee2da85c8a5733afc83481951c412a6e28485230a3e3c1a1b6c41306d928a60c680d903ed1eae40287aa93f31c5c1d5487f8d0219fc2fc4373910221fa1aec35d06e627ec1ac89f886e70dc41af8a9a86bb0dcc1ae836f14514ade24484a31ce549e630a9278a56b3c3c285917889fb1d6c39f436d8d8213f21aac36d06a94ace209840d0a754ac683f8ec50a2a428227ec13309f94abe47a88d500ea22c2956c4110caa17e2955c5e9003a09521d6c3e707594aa6022806101052cfe32080930bb20a5c42987d58fee1f521b6cb3f06da0d5c54e4b3f954e0d6c59f4a2b80a6108a1aaca2b140a0d5451952a7825213fa952c015003a020a951d29f2543018412a529f8c4e188c3b3529d859e2cda94dc413025213f294cc7170759219620984fc8faf1a9443287d6a52f176411e878110a50ebe1f383aea52b0f9c38b83aea527195405482a4a5231da4364873085830fac160528f87ca08241fd528d857a39c634686890bf139b610b8093053139667368e711cb2122473f4e719cda39c42438e5ca517086c140834704ad39c62468e6d9ce239b424f8e52a513013c0a452878eb61c02942c27d04c63822941cd3b1ac209946e54fd39fa609ac83d517d891e122c8be5281807249f293fc217012e0a62117c21b045d49f630384188f9b128c3038641080a085c049803905321f3420c4795908a1e5293dc04b045108be025822e8f2f1fdc3cb527980a6215293bc5e50bce1c8a8ccc629233149d60a081a087fb0f9410883fca4e708441ff42af8cf60f8c16780cf055d49c6447889110cd49be06e8116a4db0f3c1ff526b8eda0fca934c20d07fd499e30287290cc5499641587b6a4c71c4c3b35261841e032a08dc097052d045608d81e7022908b610d804f0459497e10885cca4bb49743068609230949767d386051f51496e13782631e8149667af825f1fa50cc61f08330a4af103c03380e9087d495619a9198a4a7027c23d5251830a060423d524f8cea00a40bf81f6a49b3a1c12f8e9a8f4722443d147138e261c442fc524b841a032e06e8118818f031c00780ca84a7087412951d7813e11f28ccc21d23ad458e84c8489211510061f28377080139a673491712486458a734ce690916122473b4e69a332128c734524987ca1002923c1db01fd49160bc8574a48712442448e54a483027c23f44f78e3213dc2c4523f809247dc014523d8e1e05f41c9523b8b6e172291cc3e70e421d9a210c051084148de1088400a46b1b0409982ee839f03741068112839b07340f181ce8f071ee44458782a46701240a45231821a030a917c127009248b60de8148a4571c5c3b3522983860322913c85b0f75489613b8224a4471c9c2528662a44300b424e80f50169487e39e8670a43b09c4112521b8bc2176c21d52198c7e197a90bc7290cc148561ce81f6a4271f0c42c520d9012216e43c885a8f9b48343e6520580824812908c6e902ca0d1a907c5e30bbe0e5c1784811902248364448806a4171a4c2715209802e003c0425207902222243db5205821a0212901c60b007a14ac20c52018dd205942a751ff809a10828fec1e703ca0b043b08348a3f31a1416041538e2a16220a6c15300220532046c09d0181022e046800d0115199620891f88cc319942e88660a3f747dc0a451f98caa02a423e471f8e3e0eaa8fbc125024607da8fac40d0c2210828f9c3eb0d1e0b028f8c40d096610842ee847ca3d30fac15f47cb8d1e131a002c005000647a23c0c7810f95219644c8864a3df22244084855843608b240cc86d103120ae44487cc8ef71dec41547798ef221528f6c6ef1c4d47ae30a91dca3d318fc23851e78cc64796408888910b11f1644587c4a3c71854309918085770fac15d51e1881a10828efc7c511161f3a3e1c8890f851f4643c87d0a3bb086c11751db8c2a396a3c7c86d0f1d19d60af8163005119c633a85dd0ce105760b0815d00510ffe1f283fea3b31c540c28588a3af01b412a51d5879208241ff43f587ba0fd28e9c12705dd474603f80810051473e8e691cf06d60d4c51451cfa39a2cfc1a88a32a39b0d941a783631455472e34f869b224544468e59101091644428e5c48f094243ea8e4c181030a11fa88ad1c9222a128c87d51c98922122c88251c7894644aa8e1c335070142be2309132844b084c11242f7843a179c174825685eb0bd485791c71f3e0bdc85d42f5a3860c3417a83091f05471e17d83111ee147167ae8305209542be85791c3a3860c0418b8f6ea3873e4417e90b4a15f3e14857830521ed47068e0869b0d2a41aa8e0d06d0d3e454a8dfc06500d207da4dfc2cd05ae26fa8dec04902a13c9e28385191e4d37468de91bf005a00c46e851bfa37a33cc01b8cd6a37b00bc01a803b19b1) (ReplayFast.packedGroup 6 0x69c3d485a911262cac9d2c70b0e654e8e35f8588a743010c042539f85c648f29cec12705d54e6e0b28550a7330b5454b53978582090c1258382a72b4af41604587882610442c3539381d20b029c8c1dd02014e3e00c8148a71b1ec4411538b831207da9c4c37524914e1e0a081a6a70b1eac0d147f58f521fd2425c77910954e0612082bd05761d849c0538384820b049c0c1f106914b0607492c082e71e244064137826e05ca9bfc0a905451c6e1f3871aa6fb010c93580288ae7010c2b9537b83da04629bcc047083d4dde32a84c2a6eb1e8c0d15373830a16b40e55371824e053a8b1d16320e94dbe022936d8c2647729b5c15d07054da61fa81a326cf1ea440053659ab241d422f9096a67b196c99e536383ce17329b0c06100514d7e0bf818123a1493e05f924e872b05dc1ca535d82fe06040144395877e0e529adc12b26b30cfc1775357906a2072921c63300f2490a9aac17f028a07229a9c78910c14d467108e19090e38729a7c48b20f94d363708766a69711ac9a4c67d095d1c6e38d83ad268f1aec3b35345809e47729a1c06301094d069a084a1091e41ca9a0d079091642323a2c7150b561d1299fc6e924714cf6067867b24894cee0bb83b703454ce61e2876d07e94cde3ae83ae872b1c341ca53358c960a82999c76d26630fd4399932f90ea1fea996c5ad0b914cae03b8100a653013420f532785760b0434482a4a64b08442e4531383b64c4a991c7c110194c862d585c8a63f1c3c2358574a63b035c258531b8e4216320b9c17303414c6600882eea62f177c17753158092030a989c3f525e603fa97fc65b0ed616840bc870b08d61ccc97f8574912b20cc3d047ab8f562252988c06104a5491e92381a2a61f184420e530d841616e42e5530b84161732984c61304554c1e0c2858aa60b18a421e530382f21664980c70b0ae94bfe3fb8892a5fb489c33152fb831e1c842c552f98ec2154297bc1ff25eb1dcc1fa52f38f222002978c0dd23d14bbe2dc92daa5db011442a52eb81ba4b5a974c0d1095d4b9e43586a4a5cb027c06452e38e2a162a438c80310e14b862c792df841e172296ec20f0b991e7e3cf8800a5b7082c2e44573a4d6021a273c4e70ae54b6640d878aa5af1a148f452c18d1e47a2958ca9b2561490e08092430d494ad63c787a6a5471dec405528d84d63da2945c3e5246d4a063ea87b4a4fb0824924526b80ba017c0fb525b8efa1eca92cc1e110a5491607f86a324871e4c43852238e16211a90ec6830d5947f60228228a2fb02340608b3f81c20aea450c6850579227e09986c105e122761f592c09137085c59f4899a516094a15fc21d057d22461f5928c911f0874951488b95364ad2444d25b24b12206302922290f312448be435d89464a021aac35d06a90f761ee926a90db101493e411b8c86046a423c5bf248921160f491fc9073120c92148058c0648721fbc3dd07ed0a6610b82988537085c14d4297842e0a5a23ac40908e90cce1f08332847b085411e4239842a08e211dc215047508fe10a823e88e31024238432f87c20cba196c3e106590e461ef839085630f8c15843f387ba0fca1f8c3dd07e11066202841889db102c2764433880e10ca274c40b09d113c620584f089d7102c27545718b7e15c22bac5bf0ae912be2e184ae8adf16fc2b747b1900a1ec2401c80510051e4e402879283c3211c0f047a9908e1ea2410c84710411fde42388388f23211c3c8479f908e1e7a005c7f700151f863fb87e08f831fdc3e047898fee1e223bec8450ef9210e42288428f0f21143c3482d908a20b2435c86d10d5207e436881e8fb321b43ec47e591021f9243ac891111d20d644888348fe322443f8484f9132213a3bfc8990efd20ce44c88329037226440d47ef91321fba3f3c8990fcd218e43188749083218c420483f90f220fa409c87910251f7e43c87de8f0b21e43c24831911620c23eec88b0fb9212644488488eeb22243ba4825911220923acc89f0eb1225e44d875890a722843ac4851913a1d62427c8970eb1176642785d8909b21342ec484b90961762424c8490bb11ed642985d88f6721442ec41e18f6607823d8c7b503c11eb63d881e08eff1eb40f0400b8efe002a3bec77d00151dde3bb800a8eeb1dd400552d580a214cc211439387be0e4a1cac3df072915ce2df8572895b170c25644b18b8612c2237c40908dd11ce204847288db102423644ef881613ba793c5211e4d4b1620692c493f30f9c4fc52a985064aa2950c21d254128ae2068a2aa55b087c956529987ce4a62953c413254d49563149254a4f7086c93d527f8c8649fa969c20d24dd49462089250a4a71044929524188224902901c405240548ee105923aa5a3018c90d523d87be48f28ebc41123ad10862068420a3ff10348ff51f987d647e238fc3e70e3d47662d991d8a57f18548c142bd87d60af2161c3eb058508a610d82288457086c115429f843e0a7a151c21f05450a8610f82a0883f103420f4423881a108a20ec40d083911ee208847a88f3104423c51d38442474a1a2c3e906890d261f4834886970fa41a544f9882613e21d8c3e707610eae1f383aa87530f9c1d44255843a0952128c21d04a1095e10e8256854b087c15242eb84420baa177c22105dd1406209850089f7104c27d424f843a093a21ec40f08790d1e1f48346a3ab)) (q (ReplayFast.packedGroup 6 0x11c28ecc03700623392614c23b05ba1f1e3ef87c6983f01240a88c15803e0322608c25b0449302e3e287b897b715dc9534ba5974a2dec5ed4c018efe1fe25fcc1ff26d12f6e5fc8bdb063631925fcc30506062fe235bc1210d6e13ba5e7c4890c7e198a5e5c69719192ea63248672910f200c4434ba59806116c60c4b7d8ee20fda5bdcb7d16f62ea461483e707d20f949ce8ba507a630446018bcf0a2a1d7c1f383e507a2070c8ec8c150a7a1cfca148c0b0ad62c6a5d2cc1f179e0c646004b7b87ce0fa417685df16f608bc5e54b7b87ce0fa417685df28c62dec189822f17492dee1f383e905da177ca068b7b045e2eda5bdc22f17660a1c5bd845f178951b63e1823aa8cb16ec5304b7d96fa51945e5946316fa519418d8ba4a8d7005c06254278082509aa34c01128cf007c061520d8832483432f546587ce0fa4175945d8022007c062545b8e7a19ca5bed45b28c651745be8ba506362f2a5becb7d17d70c6c6684b7d88ba2df4086845517d5518e1f383e92739518612d825d1885517e15582daa48b196c922545d88b6516e1f383e9273a3254a2cc31b17c122063208880a8af489c32f5455a3de11c2a29c2cf0cbd514616782d71441513e2518aeea89b190c940927ea8570d7c1b88ad698fb17943394b8987ce0fa41f582a128560a7a5c2cb8918fa2e12a25ca8305962a22a24c1c10295511e3bc8636a88b19248eb54438aee13e2a20c5e704a150fe0b99420a87b003400c814ea8770c1462c543187ce0fa41f58c9d85da0bac2f3801904ad31f663e8c8d2862110c64e5439812602d263ed43108b6113c63e54378caa02a41534b8f8906197a5c4cb8517120fac1f485db04ae0184a188b8e973719044244b8f971e11442338c9c971f2e3c2278b9aa86b190c2384c5d8bca11f25c4cb8517124782603c701239d2f962e180d703c12e26a1883e707d20fac006801100a2011c02982570bce0bcc5c48be5180e0c0c62e4b8997122fcc2298b7ca41712ac076920a97130f9c1f482f308a22e041818b88a86720b43df543187d20faca17c62900da095a638cc710dee1bcc6684c7198de1bbc638542d88f211eca15c5e5002e095aa14c6492481509e0429425802e030aa0bc7b70f7e1eec8f7878710b611c405a84d30cbd503e04a87bf0f0e02e2a02c4b30cc930ce031843c9863025c3218472985f025405c4c2987ce0fa4613c1330d820bca612c7250cd5308e1f383eb28292fee57d835715c12f4e1f383eb26692eb62fe86970cbd2e166128bd318523094a0b9425170a1d7c1f383e507a2070c39f4b859846505c6188bd3281e2feca02876503ea07a45d68c33184e0a1c5c28113185e1aa40798697136d50961f383e507a530ce1898c32a82f0f9c1f2941707a630a45e9541797a6503c5fd9417185330a418c8c32a82f508c1f381e903de0f9439e9416a847184c1174c2598660fa41f3939d184a508ca1283e707ca0f42a12c3e907ce4e74612940f17f6013c3af83e523ba184ca1281c10e7e0f4aa12cc3328470c046145421812602e2a0fc1bf0299507600f814ea8371904736540fa81e30941828c32a8331e143dd5417838e0f42a0ac09d053d0b961728848a8271adc09084eca823473c3b186fea81f0f9c1f4939d17a60c6c619540d87ce0fa417682eb0bbe004442a540b808e4782a04c3e907ca0df2a03c7630df550161f4876307ca50146128c3305f6309c37d837ea80b0f9c1f482ed05d64e742ef801117a62154619831b17f5500e1f483eb00c2093aa00c4dd0b994ffe1e183dca7fb0f7c386884ea6474c8c11253fb843e087415e53478d7e4d1a9fcc70d0e654fde05881fd03454fd610784e10b954fce26f85cca7e3083c27085cca7df17340f384c2a693035c9a453ed8ec21aa29f5c18f0e4216229f4c0d901b600a20bad2f307ed02be057817503454f9e0bb870d07254f9610885caa7c71b9c1a546d789c617320adc6d702b60cca9f0c20d27bf0dec92453dda3aa4c9a9edc3bf15d14f667ce8d9704de41b29ebc7f1112d4f561398f68a7a74f4c9ea8f8d04de41729eac27d04ee3d6a9e9cd4f1b0a09c468b53d18cea154291fc09d043e48fa9e7c09d01914f361af81570daa0cca9e5d3cb22461bcc8dd53cb8dde1bdc893516782ca154a098ce5910f2459c251919e825b04c409681f6a793196c54c53c78cb62cca9e2c04701114f0e50f865b14354f0632d8b08a77f003400b80c8a77b080c1e1876d06c60fca91bc3e906ea48da9ddc3e7030607da9dcc183075d4d6617b9358a76f0904161537785461a1c9bb53b5836e47da9d9d39d05e94ec604e933d8c960a8a93ac1790b2649d2923c1fd0ed602c499e47ad83fa1e443d49246833b039412582c081e313cc2a740ef82ee0f7c0fe80f1033a03bc07987ad0f3605ba078c7a50f421e6c3bf80f102dd4e8e9d1818905d54cb602b823c9cff39fc597932d15f54eae27193938d1e4e4a9d1d23527460bb2996d32d07920ffa996cb09265a4eac2c785c8a75f194c15253ab8cb61c9433890a50b6e4eac58f532d9612196c996859b275b48ec58f532d87ca1dac91b8aeb27321c341ba873315c2223417187ef247a4cb459553ab8d9a42b29d4c61525a939fe73f89b8a74f04e40fd81a09cff2cbc3b58725018e19c45848a6d0cb602c40fe8a1d027237940a685a11cfe) (ReplayFast.packedGroup 6 0x3414109860d012a0a6c3db8dbb062e0c4417882ef19fe33f41c48397066a33dc67a8e6d044a51343e982350ef90a6e2f2863908162094424877509da15042189478846f11c494083070636014c023884d1b821adc2f286390d6600ac008840b1a4e347c68a864b012a34445d0882f105a1f540058dc90f6608dc1898d16846f17b431c82f105de0e2419a829b046e343a6e4c5ff1a492e86281804700a600345d084ec9b83084c10b8d270c963442426c84d063217b4023805300220c6c6888d151e863462426c093042e00ac30285ed0c721acc281804700a60044006831b1a2a21346e447f18fe20e4a35bc00d002200ac0288053008e140c35b4ba18a82150c5d0484d8bca18e420587d30fa220b43be884d09da15042188ba08d6f1adc6ddcdbb060a0c1c6794dbb99f60c6c68a46b78caa19242f685e50d66102c17882ef07121adc6798d271a22047c18982170126506c68b87d3066a20b43be8d0f09da016c2a08ba1887a347235bc6550c9218e4109831b0c1a0c446858cf719fa506c19a87d119ea213430e8d0888e3011c0298051005600440068d0d1a522e8402380511a1a047c0298d292502140c35b8dcf062a36642388dbb0022003c4158825060635dc6e0847f0ad213bc35894829b8317b432a82f11a960e24a0d46b7808e11c46dd80531a520144686811f2502140c20d8011001e1394324847f0ad23704415882509de1adc2eb86b11aee0c546cc932d1a963726736838905e1370602380531a520144686802b002200345d0c7b7290911c60238dc11b9e02540298d2904260144686811f083600ac008800d08160c0c18a830f1aee36646c48471091e372498b8d4b0c8637343018f530f6e20ac736838905e20bac3588335290234f2238c00f008e014c69480511a1a0c0c6bb83151b320c3c6c48dc11b9e084c20d802b00220034a42809517421edc3df882b23de1e1c05c80b50326065c0768dc90e7a4c5c6a586431cda046c238847307120aa4255856905d60f540c880eb066e0fe40fb4dc1808e014468680531a5200ac008800d0c12521ca4284910f6e1eeca0b91ef10b62e3c6e054878f0e1efca42cf531b99505e04a863f282d520e1788389072e506c6a554818c8620ac3ba8849046e046a216c605060e34541788389072e344410b842ca8ff10ec68e547d872e0c1c68a5479887a340aa3ac397066a0baaa39c5431a054cb6325931727d60a9298bc73d24154a0620d841ca44315ac5ad520b8c9619ca7d5c64b0cdd3e563db82249ea7180c1128303061e09641308d771b1234f419a947f0bce09527a7c64908f9164632a847e88370134023805300a200ac0078611083608f428585909e3f09f47b64b8f8c7e124479c87772416197a3bbc095092202d22c8d4730b22142468645918bba17ec3bb85910a123c7423e84531e2612cc2328f248b2316442848f368b2316442848e988b23124431f809504ee08943db87bf0f7647bc3c3885b1e7211cc91080b50172197c33184ab0ad2164407681930d261c9427185bd1e3d1dde2848de68d2b18fc34a8b8e847b0044a3a823d08ce1dda7a1c39705e13ce604a863f28f91dde2058d0b19e6343466b86b30eed25061788389072e506c67b47778426177c2fd8305062e0c4467d8cff19fa0bbc178833507120e5c67a8cf70c3a10b63209281283508f62ef85dd0bf6176c0158011001e003408f823d0d661ddc18d8d2719b20c6468c842d105e1f541838d1505e21e061c4839728363442216c40b09da13bc2a08569087a11fc68e8d1f0c36025431f8491128210b492d47778bbe17ec3bb878106361acc08f8deb060e11942ee85db1ef23d0c41488131e9e12447bb847d09663ce27a7c4651ef2176c2298f75087651bc2558f77012a18fc2384f4389da150421e8f3988a63dd26f5c3071f011e0618d87810d66047c2ef85dd0bf6176c18c931705e209ac13f8453081637ac3e9882d09da13bc2a08569087a11fc79c4deb9bd60cd49e947818bb617ec18d86b3023e177c2ee840b06320c4c17782f10f0220bc27684ef0a8215a421e847f08a63ce61c48f891f2a3ebc7d58335072e12447a18f5312821874a26478187120c943ea87811bde37ac19a8f8f1f0a506c1cb8f4e9bd70e247a4941b1e7e0e5c79c47778d66102c6f58776a52f0cd412a4def8c3a4cb26f5c31b06320c4c17782f11bfa37cc6f88325066a0e5c6f48deb042a187413580570c824a5a3dac7810f691dde183831b1bdd08f62ef85fb005600443bb8dff19e208f41818e32847b37fc187823d1c81302e26f843a847b09dc1778325066a383430e8057047a302c1124777823e177c0158011081651e47e68dcf042609dc1879127060643c418a82ef05e2455c1928335072e4034823861d00ae024c11e87c50eed51e62ef85fb005600442338d2906060c546bb8d9928fe0bc469e8389072e0984a3c8d4aa8ff0c3c17783351b1151f62488470a8ef0cd417754758bbe176c008800d28ea3cd474a8d0928ee10f4a3dc4511e2151e6320822524ca39b2a3bc4e524020c141778ed4a8eb1394a3a843d240251dc7e5830305de43baa3bc30706360bbc7bf5475a8ea3eb418d9192a8eb11446e6831b1a4951ce28585091e6951c605380a9075d459e3749166a8df17742ed84b30876503600b847ca3cf025431f849123ce))) (q (q (ReplayFast.packedGroup 6 0x535e25a91d6a6234c4434791d6a27b1d743a094c7227a452413294d729b34f6ca67900d06323a9aa6bc75d0e8244f48a4827d29ae47f494154d78eba1d048a482d30c621d84a67948f0df62bea8a4ca9907860f1c8a454d59532535454381e303060ffca6154d587720efc8a4ca89258e294a89ed1490c2a44d422f8445227a365aa69c4571fd15346031843a9eaf099413e8f490e823d5aa67c5df0bba1d74a5c94b7075e0cd409782eea99b44d422f8d96a9971d743a094bba7b652ec598513da27a532625c92d0a97317742ed94b8a98f013c1144f578bba176c693806126224a5c15a94b71f023d5c9ed948f07160b4c57154c5840e044aa61ca992983294c1e28a88a97f0b4457c54bd856a5132a5dc3c3078e2be48ea8a6aa7b72cc457493db07724b1c57c54b9856a094c00b82a2a96f1d741d583ad056a029415154b5866a223aa47c3ff258e4f6c16a820d280726144d483bf13754f6e53593db16614e5e2ef85db066a4a5c00c82f280fb00c403e535981ca4e5a9a0c605268118662448618a69701a49ac524789b2491a447d403111d36aea478daaa63f00dc1124d1f8072347a915c3e724552e8601c8ba0979f181c5e746958bfa1a525f2c3e317c9091e06b934a82fb05f498f416182c2091a912c031244937be1358deea3b300fc8ec53e7877e4f9a99cc1ff26714dce105937286bb10141ae411b842e046aa59d0410556400a7fdc61b0c3a3feaa58c3d307b6060c1d852e5809a4b92a57d3d304da09ec69254ad8126190414b54ab8aee11fa9cdc6e9273552a636a8330a94f027404c91e8a94b01ac21c54a38c4210eaa50c7650ec2058c2a8949d80ce07da123c24706914f5613c827f27a9526e10380db03ed5236a4d949d291e114ca46549da93636ac6cf844b1b45526ea4d949ca93f0a1c045549ba91e526ca46549d9b56366aa4dd48f08ca456aa46d48d22dd523e22c948ea933187411d5497a92e0c0c18d90e2a92f3c941828ed0a92b525418283031e255256766831b219d524ea4990ef06363b52a49c30506063cd2a48d161060a42f2a47c45f088e462aa46c465089a45726d5d48d1b7a11146d5548d88ae11046d74ffd88be111c7fe5461a8c22e1203ec25f00f9522e9a382f0919f037c0fb48cd919a233c2fc514183fe0814101896ca26320fc4144a7d94fa127c244914094fb44c4246912a94e327c409e8a7c945f29c40a08139145d29c64f3813d14e1522617183208d0f1a1c2fc4783806e09bc079807d844a1e0c03e5487813a0a92a42c75d0e7d4cee0ff933aa9070a0498454818a86504aa3fc061010951f60de9314a8f30a0c97652318082027491852a1850a4a82a39c5ed0bbe19caa2dc2170556046aa26c09d0545488628684872441505e19a82eca7af18448ff538d8c2a08ba9b4c6ef0d9d2e6e10b85fd17354d4617783b09097212c31b53418e4e1b3a998c2ab18514cbe00f8148a65b049c0a44805806e2012515c61514554c8e8f78f38a627187402b826b047548963019224a60b180c11252e78c960a9296ad38d095d4b160218285241b018404451eb80a24b127a9c12705e13d0e0c981489cdb01148ee4173a84205cc4364dc9891218fc414877b1026202c239800310d931f62ed8c7c9b83184496a4d1f8916106268ac05323d53446997872e99f70e5c1e94cf7872e0f42612c03f264610625d0c4a108312e0642683f692831c3c9eb939e909b4b9c3ff482d824e4a223e9c61325d91ece30993448f03018c21c477d8b42136405881fd0ed60f1416b931326d11dd6390818f075d1ade3b6870b2661186631f84718c0e4832218d34126a110be6e98eb909163ad2216c21d04360a2a11bc06d260908d611b804700a601446798471250208d41898d17063234646dd811f17021acc281841b0022003c2728539085a347c23e847f0ad215fc2d8857d0b5e13bc41787d5085e1e043398d26885f0bac1ea8339066e0fe40fb84bf0ecd10b6023805300a233cc1898d17063234646dd811f0d66106c0158011001a102c04a842d105e20a43bd881328b6349c302863f1e7210bc10a82171a1e344419a947d05d510be255800b085e1762216c053008e014467983191a32047c359841b0022102c5d085e70c3210b4a2d8d26885f1864217947e846f11c418d82368537016c11d423788e2011c02980511b7611c40238051046e0c4467e423780a2011c11a843108e2183435992810a06106c0158011001a08dc11287b70f7a1ee4415882510c61de427685410a86340c21e85e70c320a6c6848d0b0dde18dc3678693184908de12c87750bce0bbc19a823719e910c602380510056047c21887b70d6d1dd66848261252e33d235bccf9100a3422218c00f00a2011c11a811f024233ec238860d04261acc9408011001a102c41591ef104a0c5c67f84311a1625042f386b708fe341431f8f39109212ac21d84291a051ade3598503008e0144006856909d2150421e94728863047c028804708e24a0411a831719fe1394218873d0a7110c620d867285370c5c4a08cfe846b11c4023805300a200ac00886390bda08d4090811f19f633cc14d87b710560c5c1788cff07120e5c7368cf6853718342f6831105de33f419a8cf5044a08de12d8cf8846b4a0423886b70bda18e43598503008e014c028802b00220034205823719e6) (ReplayFast.packedGroup 6 0x196c4d680f3018e392a814d1550ec240a459886c90df62cba814c6152266359c14082270d36451c48b82cd05ae40a44dd8ad51f023fa4725904789462c2a814d1550ec21b2437d93c09fd317747fb94869acf531c30a85dd1fd23f84814914905a6359a814d15522663bec01e852b20522a5430c82c522862b4434791d71c9640ae2518b06a0530b4c812ca990cb62a2a7f4c3ff041a3fa48a4948f299e08a40228fed0e523f9c5984feda016098c6e64fe9a58e531c8aa8efb1fd229ac09c8a1a9fd3185489983ff041a3f9c7f4902b29723fbc114927b008a392c6ca826322793fa6a638efb0cb6480c4068789007a08a493d80451c96365407994389fcf2a6416a89ba9fc32be448bcafd0cb62bba046c02d22a602341fe912307de1d8437e8f56811b00b48a98917011a3f224d4c9a927723f8453083c515a926a64d48f8115aa0ee45614f8181ba0aea4d4c9bb077226a2046c75d0e8246ec1438dcb044e0a042ef87650eba532c0468e311f020b3416b8fb71fc20adc1e189bb07820c641808a6f1e6643b40c1820723a60cdc0fb4fe1875e07b415d4fb787862b52046c3ff258e08347db808d1d0203cc4dd8fc5878e26127dbc1e703c640243ae82bb208a0ebc1558ac3077a2b527c0cafd06320c043648f3321da2bec1bc91d2922f00b48a989171f913ab643586a0922f531c8dd83191e6502ce24591a0805b00b448b80b29c9b39341b28363149939365a7836b1461359e1e18b3092370b2c56849178d2e0ff457c875d0ec21d0437e8b31165e532c13dc6c906ca43da059c02d07fa1d840598f9d1f1e0fbc38086f715f502ce1fe85dd0eba1d8430a87410dfa02cc6b394cb1c621a7c72694d904f60a44a648f5707de4414222910c84f71d743a08e3104f60b341e18eac84f71d743a08afd15de2bec1e386c914ca401ca5e93b881671d8437e875d0e820ff40598917123609ec9e58a969eaf4f2c57d4ead87822b5453782b5277139a615a86909c9b447418691ac9c6338c41e183b515d938c657183bd15f9359e8ab90f50de22cfe57d8363143909ee132827b1fcd246e3b086fd01661d743a085e129720ebc0c5818729aa09ec13e8d87008a4d8248bd3db109618c41698afa90972a2454c83b9150d02ce8ab90f50de209ec54b402d9ace02cc01648399c8e1224721465981ba081c08c40b38d2e196405947b58f6a3e8c2488df48f6b128c2448df881671ed458385dd0eba1d0430b8b3129be1ca441c94d91f6e12446ff804d1fc202cc04e94db051920e63ae8fbd090612747db8dff28e201348eb8b3f1fc11ed63ae87610e824f6ca6e46598d2e245c48d8b0704b217742fd875d0c2a0a0414394cb0e822cc432c884b1c6220e4a3894d908fa1ed459fc68f097e4dda41cc5fb0d2e2c1c48d89170eba1d045988659109638c459f8838909744dc7f486c50d9218744254e318912117c6c748398bba17ec3da9487252620e4734849522551ed632c8697122e246c3da849529a6362c812861d00ae03e499847b59b223fb48a5902900ae187436282ab0f6a52626f7c48b1c991f265858ae507722bba016cd67005a3e742ef85dd0eba185c3a08fcd1c620a3402394cd0f923ab434f8fbb26f23fdca6c8dfd1f6a123c7e285331bdd3ab6598931107860dec57c4ea794c20b345324e31805a3f347ce85df0bba1f24a5b833523a637be18c8e968f933e7418083191f023d4c74b40b38eba0134a5e8fe0805b17743ae861505020a1c11387411eae532c34f8ea71c623ab4a6c8ff7005a36946e78db919de122ca66402d844e185414082871eae532c34f8ea71c623ab47fb85dd29b2177c22f91851cba45ac1808319005a03cc04a90c51e1a474c09383251bde4a243e481930f0e02ca80ec6cd0d962cca806c1e303da044a803d185234a122c7424ff78bbe17743ae8fe1013a0a8c06480c5056e060c08794e49d5b36fc22f91709c631d743a085df1fee401c59f900d203a3ab4718848b230a0c0418c90c51ea63c32718ce8506020c647188f531bc940766e78301063235d47a98d0a967f17742ed84b525261a4459f847c9d5b177c2ee948729ae4034870904706020c6480e8f531d594386155945b23be4c4a806d1a506020c6486c8f531e35401e8d68301063243847a98f229fef2c2c1de8ae49d4f1d743a085df0bba40148068ff7299a3a9ca6c90010916121c70590071fc2027415180c9056e060c0dd94e5875a538e9dd833729c304ac1774fe1875e4ee40c580c89d4f0c0418c8fe11ea63a9aa66cb0b07861b24577837b16113d5e14386152999359e6b38f570d2e2a54132827d0bba537c3ae874116624f6c3948f4b1a5252d6a5a94b6a9bf1d84a6ecf9f0df64c463778b2e9eaf359c9888f9d0eba3d5a988c75d0e824c42a6dc10d00820312a6cc75d096a51c423e53119ace45247ce513d81e62632706c2070389359e3ae86150e82359c34f8e0d152a099413e8b07092a44f459893db0e52533c7fc513d8bba176c24a849d0906362c7f48e43262244aa706cd670d3e383454a82650eba1d04a6394d89c1b185422b91349acf1d743a08615227a1a5c6b39149160e2cc49ed82650e52533c7fc84a324f638326b3d13d0d2e18542ee8b07152a099413e8d671fd23fb424484a31fd6535c7024d67a98e533c9cb8229008a366467f83071acd)) (q (ReplayFast.packedGroup 6 0x2ac25a8116a9cb46ec3b086fd23c6448c2ef94e51d0253d492481e529ee0d2414194ef1b9603cc1b58970a9ef0bec18990ed23a63ccaa7ad4bb06ca5372a72c7610dfa53949248209018d53ce415811aa9cb46ec9e094baa3c7448c114804f06263cca05bc0b7050e372c22e91e2a8b71d74364945b166151c625c843b0d22005c0358f81242a4c9a756c765037a47ea441cead1105519e17682ef0792519a73fd4eb0d1e39fa9e0c75d0d961b240fc9471278107e64d882d715e502de8dd85db0ec2531c114927b1e6600340228e811b9603cc0fc80bb041a02da9e5c5db0eba52e494b83b083f32634131830720124a5c876408d83f202343b086fd27962cbaa38c73f0b76031a05dc0bb249707c408951cd8992492c7abc1190d3b037c34842bf89be1a42046c1f926c22cbc2ed808d050e1854a72408da98e2a54114826504fa00340228dcf1a76023468541f98c2a00b43b0869f057e1bf47ab94f103f218bc57d8a1d06c6441488e8445299244320fcc7610dfa3d5ca78869d28e253cc148862f201a0ecc3ae8afb059a2b4c06e82b50482044c8e68a1d03f2081c1f983d114da1ff41d881390fca0b8418e54f38c5e45f2a38c7610dfa3d5ca7885df009649ec148862f28e135d63ae8d74a8e31d7457d82cd15a635d612082b51aea1cfc0e183d128e20322a78c20d249145f657d82d3152d3d5e3b086fd0c2a45f4a65924903ca3d5c141834927962874570835108b644127abcf5722fa1d8437e82910c5e53be4dc94eb143a090457083511b0e03cc71f54cb8ec21bf49e594bb95f652de16b89b8a2fb4a2c7f44f578ec21bf4025927b296e0a0ca5d875d291e3d5c39f81c322f93d5e1d983db278206e4a6591271eae0b5ca76c365137152de93d804b0bbe0a44a5b94bba49206e406354b78eba523c12082b51aea1cfc0e180c107a251c600f809b26a135d615a875d0ec20f4c1ed8183037252dc44e42bf805a17742ed82bf050e51c41fc94bb1aea073c08a8113097a1a426bac2bf06ea0dec1fc8287069a18546ba94e529d726e4988c2cf15a535d630a868f1aea1bbc73fc3ed076626e450e8ae1162a39fc0ab85c3079e0f2c536931115d553a673b80f31b7d539e56a82cf137553963778d749cff2ccc73f89b8a97700b415f947106f60fe41f694bb057e0fe41138287050253362ee85db299a1a44a6fc0df09be0462a66c5dd1f02521c04e83c9019152f659086c9163d52ee15f8227050e0ecca6a9403290a52eca5e94cd137552f630a9485297652f459986cb0a7e2c82a6ac1bd28ce0522a38c02d057e0a1c14086150ec251c49b094df29aa33de7c080dd02260e040f2820719ee0d2aa6fc75d1aea537416b89b90d921b2c9e094d9136153763ae8afb0d921b2c9e08af329b316d439f5471805a0afc113828126c251c4a6994d5a9aa0b343178afaa9ab18bc56954cf87a60f6c05e94cea9a717842ee8f8101ba521c04e80c9299f06e49dd815d070151c615f8287076651c439283db037252eca65d4cb299b1b244dc54cb85ae52f63648e7ea97718546ba54b7a9c20ec2a47d48f059e0b344d5548f958a0b5c4d254718eba4f04a2dc73f2807070c06353c195fa4dde16b89baa50704b4280519f95e22bdc577859508d6467a15fc5db24f608a4006804504f60fe415f82531f6e4a0a15fd36124f608a4006804504f60fe4008800f0bbe17743ae8761039e4f049bb8fe70e7e0f3c1e582a505e20afc99381f106960e0a15fc7650eba1d8415c82bf067622742d58190a7830b5431889b8a6ef2a5c4c686c91d0a03cc6e753618ec21bea988c13901dd4a0e2ee85db0d222a0c167898d2293037c0894fb784fa4a0a6bad18508be373a13dc761016f1bec1c3408d860e4a5c6ba402d805a023405b827a9e9709041a44d6786d6283a576c371142109ee1fe875d0ec21d0437e8aed15f22cc4597827b07de1ca48924aed8ec21bf41fe85e10eba2bb46b3913d15fa0fbc16682d71c62449456a89bb07820c641808a6f1dd242cc9dc8127056a0a748e882909acf1d8437e8aed07fa1ca432d912507de2bba576c3fd21e62bb457e836516652bb632d93c104f62bba533c13d14cd26a625a8664817717742ed8765201a044c46780dd0d2102de3ae87411ace452405b80bb166102de93980b681771ca47e540b78eba1d046b391491e963f2c394875d0e822bf41668ad50d1e0b5c4dd869b0c2e3ee45768285021a26a46fd8b0b0cca12447d940038176000c05b4aed95fa0b3456a82d7137603743ae828d056a3edc089900d040e0ebc53783b715d93ede0268fb69e9752ec3ae913d0e524c441ff92c703c60834063808b1bfe34a4079898d2806098c1d794b91e954c46870913ca293359c7cd513d95323f9c169926915f9438632d90289fd33fa44d582d3131940a657782d315153fa616a82d715113f1622c91469acf1d743a08d67044e0a1c7f494cb1f8a1ca49398fb795fa40a416682d707823edc4dd865914dd3f1634d8fe91ace089c14391ab1f8a49cc814ce3115fa0b3416b83c11f6e26ec53780dd040e3fdc0894fc59ace0a1c6e68fe90cb640a41ff92c7041a031c74180f31f8940a61e18aee9fd3359c1138287050245546ca902906f60ffc96381e7041a3fa459886c9165d3fa634d914721c226ec16780f315aa392c7f482baa1c3) (q (ReplayFast.packedGroup 6 0x17742ed92611ead0c761ce80a5264d089e1ce82a481f3109c54840b788a63eba046c02d016e023407c928b0bba176c1fc831d165e33dc1408287044e0dd461491cd079e02ec9c08dcc985326dc6148a1b28b650fca6a816b1e6933de1fc831d165e2a54114927b008a02ec4db8cf700ea286a67bc3cf1b990c762ef837b06ee531c114927b001a004402280bb205503e604680b70ec22be407c86fd165e0d941e7912481f3023401680b70c2a4d841c38281050e089c50d8b2f069a2be407c8d4b041e02ea07cc9b7063a03dc07c8dcd28b633b218ec9b705962b4434783b30ee2080c1f988010f220c74614c3cf13533a0c0798dcc879f1d74a72431d936e2c4c06880ad29aa30a407d408d863a4a2c046432392e20b544fa408d863a023434d80b70c2a00b41e780ed1aea476c113832319ee3ab48929103223638f436589a899ef33dc756c365141d33de2ee85db2206446c0868cf71b0a1a4425c844722150c8e076869b06d64494881911b0d960c8c71e89a98072128c1ae880d0f121ddca1c91131352408a191c36b224a1b24365869b22361d740878cf7020e0c8c75682cd1dd22b2c56a813928ca1cfa8edc229009e011448b836b1b0a05ac7744d758ec21bf434d861522fa2bec11382cd15a628743b086fd15f60d8c881911b19ee38f42518b0899ef177c0868d750521245e4fa82d3141d186656b82d315090f3e3b086fd0c2a52ec30c912522060f3ca6e89171c7918661b58d44879f1d8437e94bb2782449218ec08d016e00b418e8619079d2f3e3b282ef05da0e6409581f68c331864143822705020fe4a6680ba879f18641ba837b07f2089c143834d0c2a39fc1e78dcd1b461a6c6de85df0bf61b2c3648cf719da0d74251880910b62f3c3318db70c8212d43328d4899ef5354a338d09060e35ca1e7c34d07f218641bd83751cfe476c4b880f319ee48b436483cf143d48b622e92bea3b70d341fc861906f60dd42b28e7e99ef11748ed4c2982d61174785431d805a023405b8619044e0a1c140869b0c2a17742ed831d1b4636f4614922d0dd64e641668cf729a60afa67bc76119ee33b42518ac6a7330d345078323289e33b2916c761279530a66e68da326c252ec9e094dd19da245e16b84a313591a660e0814c863b00b405b8619044e0a1c140876128e21bac18e8699141e0b349cc8a088d330c74016808d016e18641408287044e51c4375834d0d320ecc2ee85db0ec2245c166820307e620043d4922d076617842ee85db0eba02b4a69869101be533c39f858f038630a453049178dd60d342ee85db0ec248b4191c3b30eba02b448b83db14ca1cfc0fd81390b1e069c3d287e506461b2c2da8af2863b00b404680b70c320a0411394710d32185418e8d44a9df027415d431d8dd60d341d98761070253bc16b820307e61ff43f2816b063a0b841a581650aba26caa77c6eb135603cca7794dd1d0553bea6a94ef027a04e40fc8a65038614faa77d3c11e6951c630c8227050e0a043b091e327971bec3b08afb059a2b4c9ccd4d319ed4e062ee85db0eca4afc8d58107088e51c48c949178386521448b51e38ec23f9e37d94ba9a8b283c16b89708c33177ca63822924f6003400880450c320fe48f180bb1a8a373468486c9060e3f9c6b983cb05e1351693d8229008a02ec00885df1a8a25c42ef927b045200440228d450176483e03d898c9a8b0b540798e831a8a1b2417883cb1531478e2ef83f9017640c41bb902b85de40ac883cd731b9a0c1c6845031a73226e2815c5df0bb609541778d4501e626341318fed1d4a3f7e1838fde9a8b3a0c6f183071c5d186611480450022003493d87611fd20df480680bb03ca081c1e893cb0696483c7c082df85be0b341698a8285bf2a241648ac4816f023405b86150d2e1d8437e8b2f0d2e478c377845b220d05862ae8b24816f023434b8615005a17742fd875d016e09641408287044e18641f683f906f60dd4597902b01da02ec16f87e110c2058481886cb0d922c74598865d0e7e0f2c31f86410b5e521c9208d44a063116c6d341618d2e0fb416f87e110c217742fd875d02c21b2c3648b1d08be2cc432e873f079618fc32085af290e490481841618d2e177422f8160a0571a5c30a9381287e1a5c3ae902b29cb1b2c3648b1d29b22cc2815c69719e240ac6d3543f95be286c2ef945b29aa519c6868d7702720b8c53583c915d14e0634b89b700ee286a1e7c3cf018d186604686971436023434b802d016e0a1c57c9361044e0a042ee85db0ec218646a5922d99ee0afc08a4d4b869a0ecc57c8b2f0ee2080c1f988010f5217842ee85db0eba02b4a69869101be533c39f858f038629ac614c139034d18661a683b30d2e185405b828726c22cbc3b8820307e6200441087910ffa1f9433b89b705962b443478b1300ee30a437780d119e2369c191803901ee04f430c84ae985326dc568868f1626034430a80ad28b603ec22b8da682c33fe430e805718520aa4155944d206d02de34b8615298e2a54114927b04ca09f4015804526c22cbc50d86ef0bf633c469e8da71a1a128ca5c813d02721064a1f8d4a811b00b43b0808d016e1bf48918161165e478e1b58a1a82c302dc8918761237617842ef85dd0bb6478c11394e505f60c4c8768f33024e3d4c9f482ef241e0e649168161270205240148691040e) (ReplayFast.packedGroup 6 0x17743b28677017a02fc125902923ae186432d84cd0d4221a43f5815b15ea19d40fb81b1030a467a253d20708e50d6e3ae94b4816f02b4a8985dd152a1e64a788a8905be1a3c54680b72052475c26692ef14a607fca9b834f076652142d585b5270e2a4c5478c1f0f421e9c0bc846b028220cc40c84a71e3a144c2b8434f8eba1d0205bd513152a1e64a78820f05be1a3c54680dd0bc2177c2ee85db0eca1d7454c80b714a6530c1a783d72052475c32d92ff1526063c2c6858b03ee04b42d48a8f10ca058c0b2891704aa186409d8f8106b648fc775434f952a54c416f868f151a40a432d92ff229e2a4c2d48a8f0ac2245a05bca99041e53c416f868f01ba2a242f085db0eca02f405f824b2052186432d94bf069e06bc0fb92d30cea245c05b8c2906b644321a7d4f105be037405f80bd049618641a790f4a97f083c16f80dd151217842ed83ef10964eec33a8437185244323ccc0ad2a2600b42ee85db2a5e0fb410683ff2a66294c3cc8a990796521ca5f80ed0bf6176c1548f8105b254443ee94650f7200ac11255378eba163c39f479987da2a5407685dd0bf6176c3cc82250f761f7c16c82a9297f1f1c3484799aa6208341ff83b3069a00ec3cc8a9706e606960d281d1034d0dce364876b0f4a1ea41b9889325221cd43a794beaa6316845454799807600c43b5834d06ee2a144fa81fb02ae05bc3cc87a310ea54c4545553580760892a99c20d2a1a0ffaa97c34d152a02b4a898a8905be1dcca9783b32a5a0f6c52981ff07e620043d49387a90a53649c3552d81ba1784a96552f952a2a243b982df069a02b4a89802d0bc21d74a978a5303fe0f041f988010ff61ea443a90292a6244f63a0913ca70f163c9c38a8eaa63196c2d087350636069aa97c0dd2a5b081c05e80bf04960df2a95c20f09921732125c76502ba4eec0fb932702fe092c0145529965e48ec2b18b1caa4f163c9925525860635caa91c4451ccd54866f186971bc9544e7f495132515546e0588a8aaa27546ca89551fa5fe2a4aa8ec52f0a9d546e7dd868f1fd20fe436b551982ca2a42a8bcf370d2e3cd2a8ad23b151d544e9398fe8aa231d743b092bf1139543e0e192daaa1b070c99254bf8d2e1be27ddcfbb152a26dc1638ad09fd33fa454a94bf136d542e21d80e5057549be2ee85db0d3b49bc34e5509830e47428e5c1c307b544768e5911d0d2e446a969c06904a93ec62ee85db25a61a7634e81169d233ec474883071ee9541e2d49324aa0b027c0624fa7808e02126fecfa71bfa122c7da4bcf81ba0fe49068bceaa070a1c8fe5501831e0ec2a7fc06d04a553f668782651a494afe03492bea9f7013406454ef81c253baa7ccdbb1a5153663ae94d8863b07b418e82baa9ef36cc6e684451b4d53d60c7818507b153561cc82f0816f1a3c3b2843f24ae005c05b4f23a9aa3c8aa72c68f09c6497aa6ec4df079d535634f869b1e653c8e79186971e4100b6016936126d5534e007801701115336a648550a8e3010c8fd545b80c2017c1a5544f86f64daaa12c565165d4e060069424a6d72cbc67bc565143502362278d1c805b0234016928b26d633dc1459381287f473c12091cd06d640aa9c0c7610df94dae67b928b0ec248541b4870122f948565448363122d483e9e38b08a3bf0b544d84fbba41e0b2416a89a49eab4aec0a6489b809253523e3c4df24bd0c8e50482c913e909ee1678077141102de0359327242a0aea016c27b07da02342ee85db1f7600b412c80b7050a532444d86971f5a3d1c02d861f064603b43e382a9057d0c8e0468fbb005a096405b82851136532434b8fad1e8e187c02d85dd0bb648241918691054612d47aa8fb30556046c7d7d1df0475226e0468fbb005a3ebc05b47c784761f1c16c40b79f76176c1469467016e1a5ca388d24816f176c7dd828d28ce02da191c68f09c500b60468fbb005a09ec1fc85dd0bf6176c19194c9289e1a5c7d6808b021204346fd889b299a011c7e5920d179e1a4425584b51f6612448f386c916112f3e0448765002e4dac935489b821a37ec08494c91f5a101c1fc85df0bba17ec3b2875d06ee223c5e78f471efe187ca6693c51f96005c93586b526d60a8c7aa82ab11354daea2d8f809f5f53247d78fc8864702347dd802d04f60fe42f085db0eca4e0434b8d25064602ec083936108ba3e94026946503ee4dac00b809d1eaa4afc7a38f8104c60aac54152bf86760952191d3810d2e34948f18322a41f26341678a82a3c701dc9074fbb9f761a6c95f4fbb9f921a7c7dd4d759aea3e8668d84431a3935d6228845d1f4109ee016808d23c609eca1f8fc90d363ee46ba81110b924de42da94cfa4760f6aa1fc08d04f61a5ca1f54cd88863e9213dc5db27021a6c34b8fb91a4a09ec146946728e311447d65467897201b421d5465813606bc064545b873a4c9a9c0cfc908ce349a8f1d1e3291e1a3c9c0944f9f9250fe34f8fbb29923ebe2278faea79735149e0c5652975478ea478fe9051a09041c086eb23c54e660e092daa7031a6c34b84e31f7102de7e480b71a4d4afe34b8fb8a45b25c41678a08a3b7156450b51cd941e0b34504502b9a962bea7abcaef1d5b0b345634d759f923e9434d8fb92992110c7d64d4b859a2b4a67bcf8f0d2e3e32614c0f905a62bc42138af481f303e4546435b86ae0d6c54443cf841e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc3db8d47105652b24d3d44f1f6108ee07b89b716261344271823a88570d6413dc61b0c6d08ee2ed91a929d25344227918c81ef10ac12c85dd0bf609ec90480f70d2e08ec01b931f0f6e1efc41587c323de1e1c4d384e309561a3c25a8f39054640fca5682ab1ffe0a1494549a78d2e1a6c90485dd0f061a3c1519041012652b416782ab016a400c25180611f4e45ba3c1c5dd0bb61a44a6882a9231652b482082b50536400a11dc6970d36482412c82230bbe17742fd8e75047612ac34784b5054639bc70880970f06011c741808500320184145837505de0c1471747838c7e382c72d87b70912515211dd4c91cca09642ee85fb0bb61d9434882a924e64a2c10882851c120c7402d861f24d608ec04287c300563e5207bc42b04f6482412c85dd0bf61e0c7408037044a1edc3df882b0f8647bc3c380f7235253244d384ab0d1e12d415191a11cee4114023811b010a0aac03090089cef02548c09035091650d24d3d4c9232209642ee85db0d220aa494582850536402207bc9a701ee13543479439054641123c1c42b0c5e49cc9458211069a0dd41bd8e7e84f710ac1f68259044617742fd85db05260a341ba837b207a1a6c34b93870f6e1eec41591ef0fbe09ec73b869104ae53ac25580551e72467c34b85fb096a15943c18db69cef0aa415a82d9295a03cc6a4427b99da39dc347827aa07b088c215829306f640f434f89a71b963a0434780f322bd40f6111828d08560a4c1bd85db207a519c90a92659b9611448c852158856088c149837b242a18bca75503da9d246a431789b8885710ac34b85db25a6523c34794d1134e43d415482590bf649949e5931f0f6e1f0c2719003207a462a9e5c697291e1a3c4d38e76a4cb1a5ca47868f134e0aa412c82b524c939de2718e749ccf382481e8e649c17089498f803f1cb518b6705903d1ccd10ae2ed92d3291e1a3ca6889a721ea0aa412c94cb050a138c73b91a9200a4634402862d08564f26a3687b6a72f0064042503d885610a411d5035a08a40d4222903c9cbb3a04a918e5ca70f089498f803119d94cee16b89aca5a7523c34789a70552096411185fb051a0ad490a869724cb138c73a9041263e4994a5652158d1e088c14682432946138c903cdbf2352114c8c650f595e20b5c4d74ad7a1ea2b5a8cfc2931b7a0dec13dc27b22bf53ac89ec56512e143d6063950d258d4386a7987b68537187c14d4ad795ae2be44db82cb15a226dc34780ad09c63ec2814c82109613ec63478b1315f2286c26880d1040a19dc03b80fb0f16206c2588425084e2c943b08551179f07942e64ad7a6c24f2a4d3c4db099e26ba136cad705ae269a041c02d2a26020c136820d1f62137c2ee820d01760ffca7885db0d222f3c02382230c2d40068d08e8109164602751c12f29a936ee3ee87b9044909b60419513005a3a8c57c8a95058a09b4568868f01ba2c4c799820f022e36ec50d4ff783fe0f141ee4dbba9922c1c3b082030ac2156c2e48b1d164a163c2db85a90b6a152c5358b29166213940bc846b078a0f746dd85709d473a8c169802d04b6544c041891705be1a3c06e8f3315e240a42ee875d041e045ca6485610ab617245798af50b5216d49cd847915ee2bf4447846b0cb64002799c20f02253a8e90a9513041e245c81482df0d1e2a342668a890ee619dc1018ea31e2a30a41f987ff0ac221ac2e48a8f0d4216d49e44f158ac25452751c7610c5e1bec8be4dbb906a1fea682c12d09fd30a654483c114a521a616f8a948f3300dca1c941904490cb687683031e650afe0bc93852749092e1258db108863692125c45d08a2457a05bd03d08a64112041d513005a17742ed80b704e2096c137824b0f8e1a4415f820d07fe53c42ee85db0f320f2ca438083065a3e04024939706b51e6615f820d07fe53c42ed83d901060cb400680490f324a5c1ad47999f0233d41cb83031a5d0cb60649465013a54447c042bf841a0ffc2ee85db017a06bc0e1832d057e4f9230cc13902dd155e1118dbb1a1a0c0c6bb435baa4a3422041c20d07fe53c402080c928ca0274a888082865b0834a7880dd2a224f72125c02d016e09b4a8982230496083c9e9810d0b99092e01680b704de096ca8985dd0eba092c57c82c515a21a3c589832d2a5a29ac1ed8b0723ae0d6c2d585b516522c74a0f846b02823c747518d05060a223c19a8ece86b74b7ca89432d8eba1d04a89824b016e2be41628ad101ba083c016825b04da02b43b2875d16620d6c53581ff078a0f743fe88010fd61ea458385a12676068c57481d902e20eb40fb82e1066e0cb456f435b849602dc57c82c515a21a3ca8980dd041e00b413782230bc217743b280bd017e2c1c8eb835b0b6e06c458e81f70cea286c2ab8b2486b702fc10785cb021a0d6c7fb93da86b74f646c7848d1b25092e01680b704de096ca8985dd05a60b7c3478af12a56092ca968a6506b640a48eb94850b5616d457b8af3283e11ac0a08d05021a3c521adca6507660b7c3478af1041e176c57e83d72052196c97f8af7031e5444802810d1a75092e3ae913d2a2600b405b827105a654ac107826f04b609b4111824b14ca0b4c16f868f15e2177430c83bf15c60d6c08694d72052196c69d8db9297211ac3ba8af686b717741e7835b2005186696e810d21c24f62125c76b05be1a3c57880dd0bc2) (ReplayFast.packedGroup 6 0x29b4570813902ae05bc3ce878f01f602c48215045803e0064075503f8ec240fa821cb0920830dec945503f86f61c0281ed00500561a145048685251640e61bd856515a50b1681c903d13560b144d2503d931a40e6a2582d1058e2b12810c165069540160158685200a40e4810903d247615844d8503d80561a14163856124762b2a81ccf1513e9401601586852072408401586850ec2159437d9004a073031c04586830d0a19dc4fa898d15062a345458a5323c6134410080cf016203ec3c58ced103640d622784b0a04709bc74a502192e20b1c5045005952e26e41638ad283c33f9c2b684530aad00ae01581e09d2353bc9934a7b827204f453d402ba4e63a4401550039d2249ca533c13914cd3fee2ae899a92830f844a0485184fa09bc4284fe7a92621464288f951f953ec6a4b8fbd1d260c1c7bc45578aae53e27cac30706363dfa748c6711cff1cf49924e679a4a381e1828d72922f04e453846f183c616221b7c207119d07860f0836f00561d8450d86fb165e15742b18b251c0e2c720fcc5b50a7d07860f087610df645f42b2891683c31d843788fe703c20b5c378836f00561d846a2855d0ac626cc0fc8e079cce19c2136d2ef0ce107863b086fb0de252ec3b7836f1a8a26aca47868f21ea134c01586130ce2381c13681e1046239e61c0828a9ccf4aec2da81e5299a171a703c55d0ac62bd40fc939b0b6a53242e346f180561d8433886fb041e1bc450e855f0b9216d450a4ad1899e135457f46f1841e21a21b7c7610df62b443788a951cce00ac3098b2f06de381a73bcfa504de368a733cad115f1381e1c393d29a43381c13e82711a412b463788fe900561d84568820f0ce21bec1698cf722f938460f5834a9c17055ca544ad18ec21bec3788fe90056083c56886709c0f3ee41378dbc99ef4aec2af8a8e95a345f495d855f15e521f643a887c90a3524c74a456da92a3a420f0c0d10daa0f842e1875d0cee08040ab93cd0fda1fac41081e110a212bc0b8856d08d22bdc48dc5ab0b151bc6378802b0c260a3412087610df6184c1c0829290d315942b085c90b6a2c7a378c6f110af523c4db891b15f10b7e43482df15f20b1456847e1941e1f6e50482cd1435187e18e81f6879f53bc9ee80c884f700fc20c40f786ea283a015c7610df600aa05dc561163900ae015936a8107083c9f9402d825e07da015c7610df6178c07b802d005602ec10783ed0446176c3b08083239a287434794d10ab2157c2e48a17142a152c29686168107178c07b808300560f3c05d83ed04f60e042ed868f29a20a147c087610c3e1594316c55b164d09ee2f180f7041e17742ed827a8c3f0a142f185e122ce05941a58133113e0a748e840bb8056178c04183cf050a03dc03f8259005a02ec1bd820f0c5a187c34f87e08c5b03b42f085fb0bb60aa434780dd1f020b64a688af10fb61f743e187b9044a00ec01b88571cce1a5c31648578eca043491f8f228fc3178c07b820f0bba176c3488ac50c3e137c34b926f200a51341559042817700ac2f18083079e0a1407b808101da096401685dd0bf6176c3b280bb041a1f8408681092992137c34882a905b21f6c3ee87c30f72089401f803b006e381ca90937923ee48ec0a447e1841a173230fc5e301ee083c2ee85db0d222b1426f926f289a52cc34d9009055641121e7c7610e02178c041802d04460a2c07b802b01da09642ee85db079e447408694c909be1a44154861f0d2e1e0e227910c8c3f17742fd91231c7a4c7c01b87b70f7e20ac3c394ad0eee408c88982b526fd0f3e2f18083005a088c14580f729e250fa13dd3f30d2102ee507856515f502de88a8e3f1c6a122471b402b8bc603dc076808304b200b411185dd0bf6176c05b878319ee1bac146820f29ba0f3c05d869129ae519c15482b505ba00ac3ed87e11056215c13d861e99ef02dc67b85e301ee020c01682230bba176ca6e8691289e0a3412083808f0702dc2f180f701da020c12c802d0bba17ec2ed8031044a1eec3ef878305b937166e58db7092233b205bc5e301ee371406e80b71e65381e703829b1ca137162f180f70de317742ed86f09a8f15945044cf78bc600b411182930105187e6a1811b1b5110ce30f8432816f00b404180b701ed2b5e244886c934f063c0c384fe816f17742ed80b70f070aa4378d4dd0d2102de111828d04b217742ed83cf021e519ca6b86f1289a2b1c05b86970f0636dc244848d1b463714026841f1b9a14cc18d8d088f0717ec3c146f18bba535c2ed94670bf60ad4378869700561e0e01882250f6e20ac3c1845120751e0e08d8451230d00ae6a48db7023620ac3db8225005600fc01d8da31a12107c29985c88de31774a6b80b78bf602dc3788db0816f00c411287b710561e0c08d80b68f07468422991888477438411240f7805a020c56b823b01ee26dc3478ad105962be4a27928a8de3113c6e5442b82ca0d2211dc4e3005a020c56b823b01ee26dc58984d10bba176c34882590bf6269ca68842b0de24c7c3db87b910561f0c3bc87830bf626dc2688ffb19ee18da378ce63089e39d2215c5db29a2177434882a904b217ec15a8241050a2b7c378931f0f6e1eec3dc882b0f861f7c3bc94ad0f060b6c810842b20711bc63b08e751c721bf473c86f1165d269e154808304b200b411185fb05260a3415a89a7263e)) (q (ReplayFast.packedGroup 6 0x3229abc1e326f54c9e0948148a3c7478c29d520f82721eaa8e6c20f257544562da93f48f571c2c2cc81790f5540ae2ac8a00926716d499248c391860d7c49948ab91560d7c4514b198ac22c627abc3c124e92c662ad8b189d4f01240644e2d904220021ebd36107ad380e31094669637006c21d4429885226b257bc1ff07820fca567c21d04360a221ebcacf143a44341eb8a1b0d0600ac45d88b710fe1a043b0816323b52b3e2b2910d07ae2cbc341802b1242247c43f86810ec2058c31648979c062b1a387c5e70bda1a420bec5c302fa1c3c44b4acd95e22bbc2358af695232c34580846b16351eae0d087ab2521298e2d784f694c3104c2079167122126161e083b514c525060c582a28d1b07c408c413f827e25c2345ce2d15f503be1dd80ee87af0f5c34691cd0d1a1a2c1eb867729e208341a689851282298488a8a0b143a284436a862f09aa220c95d8a1e91071dbc364865b11061be24a0c3d70d161a344c2869300562a44936932714c244545058a15143e287450886d50d961dac2cd865b237233544a04a9187ae1a2c34689850d2600ac9168a1513c628740a686cb0282545a530c3d70d1a0c8a4c2d3e106451a3634583d70d1a083c530923b1eae17242e68ea70b6a16a426f935710d20f1c97f898494c30f5c346856124dd21a65668af08d1b21a434583d727c22a44530923b0ac21a32548c20d07fe0ecc9f085610d1a2a442e485cd0b6a16a426f938720564bfc56782c9152540ae54682c9159121a6345869307ae21a42f385ed01061a424c2cacf059a2bda434c3d710d2159481548698d16083443485650d1608341ff8b330ed62614584920f24762ccc1d98a6d03f604e42d0937f165605e41c893a4a6ff16a42e449858aca00ac5998693264e26145708b1f0d9a04f4a8b91d3029a4754575920f05c643c2993c6450cd926169bf923b13092b361668ac8930b00ac349937f0d1648b41eb89851eae083c95d8ea720560f6c9ab86c9078e196c8ab4985a6fe1a2c1eb9115130a48ec5304a9195160b245634985a6fe0f5c345911502722614106802b0d261d8491694d9270e1b24993855d15220594a8e85c895232b341648a9094c3294c1648a60a70f2a641648ad4a6ff0f5c9bf902b0ac649ba44bc835112d4dfe34583d7041a44541ff868d130a04f436593270d3217229abcafd059a2b52993c62f1e694b4e1668a60a4df2b2c1668af2a45b1914337511586ea53c24c2cad305922a5a346cacb05922a3a345c69307ae523c7dd904107ae53ac34683d7291e4a2c93983b3069a0844916923b130a17240fd81390b1e16d42d494e706e606840bc8acf059e26d2343c68b0d0d1a361eb86931f76523c820868c930b298416789848d1b0f5c346922d0ac653aa346cacb059e26c21ebc68507ae00ac88a8a1b0d0a246448e8e710d1e1a348be876102c5445634283d7222940a68148800a07f29ac1e28b3087af4d841eb5005942a155450b4defa28a37bc89a4b27802a008c064479d878e29921ebc68f005640fc107879d0b92443491d85b50b520f5c2b28a0f13c6287c1e2926e87af1a14344866f0d1a1a3c58a919f16125364907923b16662bec53683c525fe168459585a909ee453c0c783d68f3b40fc10786890d1a1a3c015876124e60ecc2e4879d221a48ec2da85a924de156c2b28b27200a467a937ca13142213d44f1525b8d324c9281fd03f1a8a40fc9e044f589ea287a4a0d273076619dc8ea85ad141a250450c44f5a5fe28620b1c4f50a9e152c0b1843aa42b104c207854a97f750ac5fd51e38442104c36085f8908b0dd49c48241108946a645b88bb0bf1467e48f89210bf146360d880c890a321442ab517d8ab62c928afc041011144f62ad8af4a23b44742ac8555163d447658c855f164d445605d8a1aa21b443450e855f142944362b08565163d43d64fa90e18aca2a5a81fc68529c940f63178635152940d610f821d1f0140c65338a150282278a802c4f50a953a768188b2e84f352bc13c93d29c5b26e41658ad29c1f003412b4e03858e26b26b3c0a105452dbe3658b6e99bf05f457fd357048d22e609e8a58846708cc74e43918f560682039c70d072100ae01593f100e522d67fe8ff48f3b534421b843b001a019c3ce94a0910b09c412d8d388f3b5194089470986ca359a2d9c27d04c609bc7a3407380e625c42b29361137101ce01580730d0a04fc2d982cb00561a142b2936115a516ce015868500e604fc2b2936115f512c62d9930688532bbc1658ac6827f28241658a0e80e7401481f8073227a26e209bc34d052501ce015868300e603de26884d715fd01ce81e80cf07c60fb4802802b0d0619dc3ce8a130b8601cc8ea926d0412283450f924927be1c341a680f7143a282c36a87690d924ff43ac887b103e40d437c407380561a0c3ce8a13117222d481e90050d0a177c2ee85fb0bb619dc4f19237251649cc505834d06f60ecc50e86d51422031c0588073143e19a41e586af0542283417682e31c1e38bc1558e03050a519c66f84531c5901ce05881fd019e1da436480730df2113c23384b1015f4b6407d40738b4202c40fe85c3019e0f8c442887b0f521e44410884f026e02bc0d280fb09621c1c384813f00e610a492d479da07a401403b85650f3a08249ef90438ac24eb23cec201019e48dc945834d06f6) (q (ReplayFast.packedGroup 6 0x36ea16dc2a904764b2c34286ad09ba13849459273290654546ff932528061a4c1f682db23463f048c1930f0c22502c2d489a9135a26d423589ae9f830fb416d80370c1e53fc6dd8dcd04b2022a6ffd273264a500c7e58dff1f82116c8fa8fa8aa2b3d3c332951181c247a27e0d3251f825444a89c52d261d3f067e0951108ce08d2a88c45b1f510b6e40282710f761f7c16d54838d0a520c30991f9057a192c90583cb2a1b038415254ff806253faa84cb51084e2d62a7fc26f1b7736ec16d501783f607f44bb423ba5964a2c34282a90d5a1374a7f82bd23d203847a79509290642ac84890170476116c83f423b9eda180ca0593d70842358c6e88277047553fe34286ad09ba53fca84c611215641fc22f84451ac64b4484454ffa4e6084498b85c8a9fb1c5c1d854f98db61b642fc4175840a05d2a79c5b50b8d53b636e86fa82eb05d4080542b85ae50aaa75c4dd243953a605681c4a8c31cf40e3435587d20e141aa946117fd151e2a3806b0879539e36e855082e7128c0b954e5a14e146483f53cd886e4f34a6ec6250ecd535e1439278a9ab08dc160868f27992afe9fd8029257a01841604aa7954e268416b8abea99b004c00d808687eb08141fa48c38ede230a43ec87d0e5d532e4d88af305ae2c7258dcaf3076a2b9a2f5c5eb163553262aa8958a987179c9d64dc39b8641e4853852b1d7d1fc6028841e83a7194423c41d183a607443f84e598ffa1fe43f587ef1cb20cc2a50c75d0d514d2e3ad86fa90df011c90645758c7e2eb20edc46b0cf21dac32d85950e161a8443787f7104215d40ed84ae8337065c0cd8eb2a63b43f422d911aa48f04ac9a54b19859e491a327c64f16314a360df928c9c17195ca5049878402261a48dc71512350d7e1af8e0a8cfb19f498e54bf8c124c7a258c715096110ae374842aa97718a4a7f52d58b864b52921c4db248552e682e9055088a415aa59c4b9294538e610785ca892712842498e38a3171bcc37b90aaa2b7004400c8088a29352cc28f85211d89401632684789fcb3f948ad844f22dd3f9622d844323153d1e009801b01113cb603194a29537110c22d84552315222e4458a9b0a42141c7964f3d8c22502a3cfc79f07e13cee2d18e69907e202272bc5171cad370e6e18ec50a4a3ad26e1c5290a4e41fa698c20f2291343e06e81128c47188c128427384e63cea13ac27528552c663118e68910b2c648024371951227d41b88a9690e3188425c86908d4709d497a45b38a4a106213fc45f088e464a13ac8710d4509ce2d9888529f9099e30191ba84bb099c12e8d251a1e09a468b425d84e609d412e8d3884e734c46c242679b8609fc13382731e8d370e6e18f3d04d63e326e1c27704be3f92698c2611a6136866d08d011a0e144c6864da19b4214ac28a8dc29b43369c28b8da0a96741fc2918eb4a51b012429792cc9e773cec6af94b31a253ceea5c928d1e7552e613b825f1fad52d66af82751a25488675c8ebf1d6a488475e4c1580223052a59c27704c234b2a57d4af1b2a34641308d32a95f52bc7cd826b1e7d52be12f82771fdd4d969b294af08ae11946a954af9abe116483d407d80ae01f28bbd0fd1b02117c88d4b6d8c6a18cc5b64fc59f8a36546c584571b213f167e2846508be44b27e2cfc5226537de6fb91850a1245da6fbc5070a3e46ca6facdf5088e37da59cc6c1167152a63078798a943181c92e5497a92e4214221907aa92f113c22d9070a8cf519c6af845d20f5519e233845b1aa54bde241849520e5110697b946720f6110484252f7a0ea42042229096909b1dcc42692f6a92b1d94a47c12d09f551b600980210191230e31786a486af230c1ab542b8ee60fda461d42b06e2230a351c7730d45519e225845720e125064fc894125311cce099853a87230e443995275821a4b7291ec413002a10340138537829214da1abc35711a91fd61dd923d0fea49d2a2ac5ab28a3193425a84788fe31fc4a54516ba95239660ec839290f316bc39f41319cb204c443c84a5094245aaa27c5ad25b5512e042828c81df04e40ab835f05c605dc0778e0b0ea61fc63f887e8a60f07942e452b58b6a1d0a94ec5ad260d1eae1e387aa834f04e40d34b4d862a3c924c3c20303f6261a59dd2b501f52706a349232937f27044df4b39826613fa59ac5ab0e7d10cea7689c306d625d202dc05b0865288e0208084938315944b949bd944627044de4a2394460b3c1658b4c94472cd416b8b389383270416689d6937f288c4df8b4f05962cea4dfc9bf2539288ea2589dc92e7288ca288975059a25ca511ca3112fa0b2c511544b937e270aa1fc1290a6950d692481e5069150ae4618359117d24f6222856c86af24f41ab8938a83f121c2508e6ea8331d94016c12b00594ff608492dca7e7062ca8453e5841e037c26f8116a7b71dcc1f94deb8ee20fca6dfc621087d29c62458f0c8d3f37ac74b469b8d361a7c34b8dbe8d3736f434d8dca922f245c5384ed7860a3b5a9ecd3d908b6119c6c553d9a26611746ca53d1803e0bc29e6c621086d492e0f2924a922f245c0a08a42a7971b2c3648a4495ef48549e8468d83ca1a320d3c3c115ee4d9c0d3461f8c9a11f215bc09b013207da15ac765056a0adc30f53c1825e0e6417553ad80ce10ea8c6c09b23194e9608980dd05bd4e2605281f6a70f4a7c12b537b8352) (ReplayFast.packedGroup 6 0x3f40ea810297f31db40bc859917f1316618e939a988f0c1c7b643bd9ac642ac22f907e82f70ef40bd4c379f82341214fc29f184f02849c44c0386ee2f8636f870096df15e427c49a98d9a2942463c9a90d9a2dba462c8c7118a00a25e5c64908fd2ede111897f218e0c0c7874ba58a0e147c73d4b8ba78e2cba335c5ef0bc219aa576c5db08792b065778aed16111f8e1f586850ecd0c861b283c30d920c82386c3790e0116ee9ae81c48a2f0fa41f582e315810cbe01a819501710b963049457297d08562dd8c470e1a0b341f383eb0a2e0a842f683e9053e007c1798c59065e32446118bb72526320424884090c722e1410a8765191a1aa430e8bad0bfa2b7c57482e510b11c36623832f19222f2c1f2832f0eca1aa457c45bb865e324428b8c23176e0f9c9498c8109220fac5634517865e311c1f383e907d61c345618ac10a2e4e742dd45178fc631cc1f483eb15820f9c5618be10a2e16ee1718c588a2f1d7c1f383e907d60f946138c87192a0f4c1e885170e7e16ec56547e387d60f9c56183e5158a1d7c1d983b90e822b52197cc4707ce0fac1f2832f17a61c3456283b515851e56a748b7a865f311c5c287e31716098c02b8c7317a61c3461b8c951cf2300c0188795065e2e9273cc3e703d207bc1f287b307a60f44a1194609cb348247a7487b896611f23f1d36f18063254a2c879587ce0fa49ce943a8e1b2e141558c368cc747dc2e8c043029d173e32086628337066c6e981991c2d13be08f85170d6613ba1c9c19d09c50cbe049832f0ba2173c7d78296865f08940e887b70ba620ac14b41d1a79208920bdc35305c61b5438687690d9245ac3f1887b111a522418f86f90e621cbc28e85fd03a21fcc9f3839302f618d401d82250f7e1e542b2814283a31b24386876905c60d4c8b5888d0e62163c36a887b0df21f8c18f8e5903a20f7419286eb0fd60cbc1af82612a4a08c411193251cf1549699289fa83a30d4c17181d0a2d71f9c3f7916aa9ff061410585ad0391520e36e854a90ff21fc356532f8b56171a0c6c18d265d28e60208a38a70b4e143984719841a0fea2c5c377251d11de38c85f908ee162aa19c1e90b994eb60c787210759069e1b181a6a6b3148c5fa532f831200a2765c51b1d953506007932e93bf11844ef8d412816118c5ce4b798aca2de298dc18f26351c6638c871d0bf14a8e34184c2a417037c26251f98f8252fa898ce07180940ce28d8c8a8b4b11bc0cb881510821692817c4210a713e862918b7e9d97148c5f84643a86613a204bc5c30b7e025c32184749cff179433749df93be35043088e7f08c2333a62ac80518a939fe30a84611836118c5ce84c926f239fc65f8e8f8a5a171a73fce7f198e14cc18d8bf4939b11b44e68a3c9cff12646084e07900a31226fac6cd23cd11be2e185bf08dd36ee29792a697b714bc5ed4a3d8b7e28f2274c5bf0b821acc2744d4188aa11846474c118b7e1704359850f182244c42744c118b7e1c9c28785a29473027c014486d8b7e170428986b3147221b251ec7270b4528e695184e893e7026404f84c288db170c2df863f08d911be04a846e93bf118466949db8a06107a4e8c1970b4913ae2df85c1023e13aa4e6d1ef1079262e3088420930314cc3f844738c7e11ca44dc60f18211e961f486df0ecd16460548590863b01b418e46fd8dba1bf211dc6830b96079c262402b80561ab20eed1bf04ad067610883e50d0a4a2c93992cb0d5a13742709483033a0dd41bd9359113607748ea8c7d2a4a10ec11d87a50b9125fe747831b060a3b2a44ad02f2066114c6a047a58382078211dd2a124124b9c15e41dd91361a14945819d06f64b2c35684dd2a2a1384264823b24e60ecc1a680c7264a22540ee86c90f4a159451c47a58d921e942b289f28f4b1b242c780b10f364f2c51e85a912fe292a0eec1dd16111e6e03b816e83bb28742c7807714da05be1008139016206943d287a70f361e3c0b781dd01f525fe23586ef1cdd22564bb858f12fe262c4ef89cd13a207ec09c86cd13a616a44ed870b08d605e44238895034125de36485651301226e96585739cfe49ca0ced2cb24e608440ce873d0b910c76314843a833b1a1496586ad09ba545494592732906138411d83e518fa0c741bb819d011610ec2b98335067a1d9c32386730c2254aca3381e1113636ec13e807b00f209bc6fa8fb312ee122c7d24dbb9f4209c47034daf888636ba2b9d2cb18fa1a140ce843b01160aa434983ed23f20af413980e124164b9c2fd86110792031c6dd431da5961a143568c7d09ba4a2c939948309c20aa4108869307ca53fca9691f9057a0c749d6920b25ce17ec30883c9072e031c10883e52a6215cc13983ed1b77519c6ba91d91b7554c604581e0aa5f3f9c227856caa5b095495f80e503ee47a41ce92e68aa31b942a853af873e4eba747ce8f060e3dcaa86c68523f2543415e552b95321b2454b5525a68e522ca0b82ed003e0af419c82a50ca61d9aa91d34705d954862218d54aa3b4e6c88e5517aa2e256c365896aaa2f1b343648958a9ff005c070825523f14236852908d092238827e0c6bd0d721d9a6ffc6e10ece1af42a949a996c21b245af42db8c8e19ca11dc23b24e64a2c34282a90d260fb496586ad09c2520c99294031bfe0b6c74182710c0626a422d8e5e935318446e0940b1ba2)))) (q (q (ReplayFast.packedGroup 6 0x103420881bd0cda43928afc65b1209252693689488ad7103420884131b86424485390a10ad6255a4a4c5e1004617bc20680150822031433990e48d57240401180150186435c206841122be1aac86b85e10bde19bc1c992ce8d5704c44a4868507261aaa8afc6930bc217bc337840d0822439609889049cd716b42c34e5388d602c473585071ca5435e347840f082203a426350d58dba48522c3c1850b0d1f2e07487ca9bfb122c4a147b58f6a37f2270c4e100c6435c86a80dd0115435e86b808a9f3b3bf47ce831b22ad437e7f3845b06b1437686e83171929437686e8e9906023a2286ec2ff06323e0a86bc31d00c6457c9f250d5a726528c16050cb8e6e1d9a85fc20d08011386270808a9a8f3f0427f43a1a9ea0e8493b487f9a8e2b4a270c06322be4f94031843b0c4a179c2ed878121960f5c7a3915b2976103c27090bf07ca49cc9458767070615b41cd82f089c3138443f4ccd999a128c5e250d3958e2a2c1648b06a197432437d4fa3a1921c026fcd0cb1bf200e47d150cb806e00fc72950c98c4a1b746194f7988b60852391c5790e45382639c8c7c9bd337a412d8f789bd338241388de892ff1a0c796435992fe0d62860c6450c8e1d9a85fc2df1fd23fee1eb8ec8954f2a9c16a82d312e931ce7fd896e969f39c42fc864b23d1280e3248c7293df29ec0a089ee85a30b445014a318e6e14fa4bed3af0ecd0b464be82d114612a9e4b789fb05ae280a08bc20f022d05860b08a1a93872a9c5a782d505a6270a5a7c9dd05a22d3a85ecafb296e2cba85dd0bb1dde147c77f50bb8a42148c89b50b1a7261992826c6dd0dd20e0a810cf0f0a363c2280dc65307593f7631286dd087d3ebe24a8fae9f9304a42e84f499f9209941388f489f933f2412d90089f5f120c8b44fa98aee14ea050c64b01413dfe04a80b49e833dfc7a082651f493dfe138825b1fe93de61328dfa9eef037c06c847c9ee70f5c3564f4d95162bbc16889ac9da3529c06442a185560e2c56140a1a5ce0a8405082c09d9f4d2c3a04ec981ba0b026b8c085008a0a2a6b7d281083d076e26681da976f192ca43487b87ae1aa23e2c7c5131a01ec4b847c580f201dc4fa456d8dd2408220dd05306063b121accbb71f5108e62bb8b3880b301642518491217e08e4054901b083615b46b48d711fba015c1ac456d80b2128c24890bf047202a480d841b093a4304a69920904b203b482686971ade3f7464882ab0f9e1f7416e43599d92413211cc059094635c47ee841b093a430424890bf209a08e46b4805708a63b2485e9405203508e602c84a3209a35c47ee8491217e106c24e90c110f620147b98ecf050e42c411c901b0caa199425b856c8473099434b861d0bfa324415587cf0f8a1de43ee82390c6e0d64a2f487b8836128c24e80592182124485f87b71056324480d940510f53b3e20d8d71008a022402c84a3209a3f7424890bf00aa0174764901b0caa15b43324ec984ca324415587cf0f8a52626b8c41b0922128c02c90bf093a43046b7c61b10f7113c85e457d8ca215f423f461b89660c722ecc591258211ea2b6d1f30545106e25180592185101e05184b708f508f62be81d280b312942488059080e106c228823c8837106c76a853321d1101e227823d80b2127424884a5047a101c10b90df13023b42203cecd1302432a11ed0d513023b3a10bd46f09664784006800f18ba10ea02cc491093a01640078217026a34548f090d70ada51bc7d84217847a345410b423d863635ba10bcd6f0c0a08f443d852d080e016428184911ef63ddc08f86b30a8602a42768f4d0ef6085c32085d90c363dfa6b7c44f21dd21ee252844f21d1016611e849d0922129443d85e51ade016429690d521be3b2485d405990f617942488d7100b2434c7bc90c91d933b248f84f7988a235ba02ccd6f10f617742f2849100b247840068451219e10ec25990da80b335bc08f887b047a140c01a84910d660c6c7bc8d151eee3dd432a8f4d042e024c02c4f798bba179468a91e11eee3b2600684b3087535c624e90e3063634547bc4059881601642a1800b105e13b26b7c23d094a21ec2ee8d710a5a502c6b7823523c135c6a058d7090f708f42528ec910f6502c7d78d710a5a35ba7d7c87b047a437429684a5092212747d790d308fa12cc22890c8a1bb1294248849d10f63ebc86a847d096642ee22890ca90f704d424e8d151f62345476491e1046a114424890bb0636436c43d90cea1773ddc43d8f749d9312742488ec921b6438c877946f21753b2630a849d09220c6c7bb8f7928de3b2286bcf770636436a868d0ef2177113c8674ec99efe113c7ba423d847a004420f423da1a242ec7648071145604d432b80ad083a107c11e846721c942ee86e90bb1d9212446b6846721ad437676484a508ce43a2868d0bb09221294291850b21ce43ac6b690daa177177c20e4fafa1be4344a5590dc9d931244252841a9adb15dc27f441b883a4de420f85dd1ae235b4007841b295635ba682c305062e0c6c7644c95992a0c0c18a90ba992b3bfc17e8ed88faf090416040fda5e603f2157c7d7055d1cd61e386c90e690afe2cc82be99230aaca564ba18a4a2e82179d34705e53236281814d1b85321e3b592449903184c1494c738a7e52ac29d41d582ca1ba4908834b04820e1a0e4c3d907fd040e10381c881fb) (ReplayFast.packedGroup 6 0x7ac3ad858d0fd20f8436890d50b1e009c206801511aa234446488d30ede19e40be88c1075a0ecc97f88d70b6a232c0a5888a81a7103c48892150ec21044209854d03e2131c0f5875b0b1a1fa41f081e502aa43548b380b30b1e21542e693f109920d7c2b888cb11a2232445185b503fa034a2b8c911081e104c2a681e506be173426493f1016621543f483e102aa43548b3858f03f6035409080d3043316d42b289588243103c209854d03d6104490a875b0b1a43542b2896481a71034208846b1bf2034a06ac40f242a1d8420884130a9a07c426390d50aca2542069c1790b7e100c00588371076207c40187b12692034445488b11156237a005c1790432211c2b887510242504c96a882f01a603540054855a1aa0d7c3868565116616dc465470d92b216dc474435fa1aa1c321abc3c5274e4d9c9de40b386ae02cc1af88e50fdb16dc4aa85f30bc217bc2f4856111991aae32d8df686bf02cc1af856b8ab6155446545438aaa255a119c40f0822104c119435f8b6e156c4594233a336150c8c440b384661564119835706be17cc2f085ef0bd202cc4b185b512aa158c46640b3881a103c2088725128a15ac45793f112be19ac32d862f230202cc72e456b878e2514058840d081e39142218e4284670d5c1af84110ad6258411989550b6a16a44a2896312ba0f1c355894f08d64bfc723895f01624fc445746aba1ae020c0e4892b115e2c644af4233832617cc013801d0bc217bc2f480150a061aac1e081b3120224ac1fe837b06ee23340a588f304aa24dc17782328d57140c013840d002a23c447a81511ddd15ae1af856b0d561fb41e089008fdb064c2f98027002a0ff40a887ed05de0ddca6447ed90aa0c5445d46ab8ad6064c1ab835f0b6a1fb448083fd078e17cc013801512d60ddc46b814905de23722b5c35f117e15ac0c988eb11ea37f435548f5804e0054209850311e2141c0a88ef691e31034209850b0a4244ba477d1650a8645622b5c40d082614ec0c9856a91d710342078413225e150c89448bf881e104c72285431c911fb61e289248d57103c20884132272150c89f435786be103c208841322ce48542a690d50da21d6c3b0815503d607940f8858d098e0d5c3f483310fda1f9c3fc88bf11aa25944a888eb11d207ec0bc8be5125e06cc7fb86ab12d523ae86a88d50b6e15844ac48bf86be485420784130a9a079420881eb0eb6163401380150d5622fc47585bd029e0712475c5b70aca22ca45fd215081e104c2a681e50da2459c86a835702aa1fa419887e70ff21fb40f584110eb616340f88761117e103c20884c7004e00740118015118a251c49f81fb02f2237c5f289268d5716d435548bfa42a103c209854d03ca173426486d122ce43541ab81550fd20cc43f387f90fda20843fb81f10ec207ac3ad858f081e104426384130b1a237c45f88eb1fee49cc48048eb92a6091c4b348df83663fdc49248bf926224a4496889d88d6488a3f4c40f082643548b388bf0aca24e21abc34d06ad1aae86a86ab0e1b15842af88d48d5743544ac856511950d7e2c7840d081e104420983b30d5622748b392150a9a43543ad81eb0e1a16343f4853b126a2564465895706be1fb43d492ef11c605e49d347e9881a104c29d893512b2232c4ab895b2a2e0d7c38587690e6221d43f4489d8d5622744aa855b119506860ff8179034108ce09c823291bb23ac4b1813910a922ee20784131ef6150c7ba489d8e1a4aca42ac40f08263b4c2a18ecc8e1b07042b546ab8a06009c20680150826512444543458dbe0d12336c183075117de0d281fd16750d5e1fd83568b0f183c612456b804e00540a4453d8c7e122432f44d38dbe1c32260c60f04490ad63ad87408393103c208868309ba13020d9c1b303922404a7884d301ba0ad429e82c089a7037415a82c1002a483426942b5803a005459381cf011208341ff856b056a1d84013801d108a48540b3456b964e037415d94f10bd2073c9508a61217e22ec2ae89208a7b0a14269cb27039d06ce0e48901040e037401185ef081a104c93681b30b0e4f7426985f723aa4f7c15292eb25e20f5c963866d0a79134e0d9858724da008c2f7840d082642fc26983c9054a4bac978866d07ae14f629e95170ad5134e10383fe8367134c06e80230bde4f740d992f123aa0a920d9c2070ec21d74a7892c7067606cc44e44d381ba008c2f493dd29e24b1c95081c3039d072648086ab0392134c0ce88550b6e16e4335840d0826249448e890d22be37da46ccd0519292156192801d0bd2237412a885511b12376013840d002a104c945837b11d222cc0a485630a76238a42ac5e1002a2154952827289a7072448086ab09a622ea453c33d04a9134e26988fb0aba2982269c4d3108a237c49c858b84124f7a269c8a7254a134c03a92af0b162362269c4d311b223d42c5c8f104121002269c3670bc200548ee85f3004e237447d892106ee162c68b81c1079233f417883031ac907264808949114e07f42698925032617cc2f085ef0bd210442098211208249cc0e491a9233e0ecc98d920f1229134e45384d301622412269c8ef09a60b540ce891c89a7435c48480d1124a07f40ce891d09a619e4643890492931aac0c988a721ae008c00a80c30b6a16ac20684110826242448a890d1ca62412355c90112921aaa336c5e10bde)) (q (ReplayFast.packedGroup 6 0x6c10d821d0026512a195d4cd065623b2473d3610d5923962218e6491c72bfc43c48e180d652723d6c0b10f59237e8a1848d2299237645581c691b722f40e348d78152195415148d59f3e0c1c7b840e781ce00a2469d3bf022523462a5939b0dc20bba04dc09b26f523362d485c903ca03c2465c051025214c40a746218c425372005c00b169d23260059394918b002c51c4477801611da0c6c00b031916ee00585ba9183002c55f48bf8016493a45ec00b26b922ee00594f8916b002c9f948b380164d7a343c00b0d0d22c600593e8915f002c91f48ad801639c2455c00b26f922a600592c29123002c44848a58016498a389c00b0e250576005815c8ceb002c33a48a380164742014c00b005117e600585f8913b19942ec90052a210f566238f5882a7054c1ea489b83de1d9a0b1c5df02c5104628d841090f3165444e485587664372423c3c517f120ee38a8878906f00fc44d40c18dc20302282c1870a09130601f84c0903f1af45b748038c162e823f6c205285508ee26e823a8fd31b6437d477f813a4eba3a2c9df17d91c364ef8c4c8daf277c642468993be2e522fac9df196d17ce4ef8cb48bdf277c62f44cd93be30ea1dcc9df181d0ed64ef8bbe871f277c65c438d93be3292194c9df1965069e4ef8cba82fb002c15485e9257903be1dd80ee82c7179c8f141558406069a060c5e702c500960ff8f568043055401283b902fa0ee401285f1004211f425880c10bd2087410f8903120e244c23590271fd60aac833415582aa009448c83b5065203041dc85e3004217c4009930d09be19bc481847d23c229f48364329877216e40124155804a0ee493680c10d121fb42f483e30442087410f88a5123223fc067867b059e08143b992f520223f4462287f9071a0e3c3bf8329109e05542f988f8876b00941dc85e9059a49b447f4345a18a0164715432781be130a0bec4dd2619030601283b924da088410f83b913f223f41da88fe804b236c06088a524e6088410f83b913f217a42fa80250bc600842f8801328da23f447f89030bde4f94483847d064e44549fa890b0846163c2d5891309fe11ac66f912b02fa44fa193c9030442087c1dc89f911fa17a42f185f10cde24643a284cd1226165c66f40c1a4e60d143f680c111f2055c45b40c191fe05dc1a285e905961c340fe80cf01da0f8c1108021043a004c06088f9120602c47148e05176a0c9c36b434591fe1c340fe8221043a15b43f48803068a17044874803921e056445b47ed8772088410f89f911f91fa61dc8221043e27e40bb88fc868b17a416580cf07c6088410e877f0ff20fd41f88771069a0d1448f470da4e61c341db88fe8e1b088410f83b913f249cc2f7893a8daf30041f846ab8b324e9a1dcd2730442087c36b89230d560ee41e283a90306236a355c70d0bd2087410f86aa8e1b1a242f482210436087410f91c5060a3d441558f3e8daf49cc47f46aba0de3fc4155902c8d1317a4110821d043e406482582ab1fb519e64ef8c7687730ee447f432b843608741394329871e0ca419592588cd753f41e845f38da20d2a1dcc3b911f917be46d83b711f917a647b85e1a06a08749c9821f11420aec0f386d68b1b1e8c3fd83f08ae3163c96d456ba2a23e6418290b68aab1c543a142c38d120b0a285c5550a0e142c76e45559dca148487f41758ee205d22a1c20b0b6e071a29bc6df06f9141617383b0810f011c0434413a38a41ba208c51f0a1245d2207c51b0a3214148bc419b83364ae2206ce1d20e6128c8474403a2820fc21f0c77317010b4655382d086bf0d6449e8fe6846722d47fe84531fe508666be84451b09072622f903a82fb125c2898e728297444471d4121a2f6396c247916881ab401c95b916d0922397a069ca7d228a44d4243914e8167111475a402781ba1f5a00ac2d52485002e2078413002a15340f2800b0b91008e7938f090a1645d200ac00b25b6002c013840d002a104c29b802311ca17bc2f485e10be623340058027081a00542098955029604ec057cf271e12141478340238016008c91e856a80474b6c005c00b01664fc401180af01a5008e01180150b6e030a069c21902fa08ca057c2190466155405993f10392002c0568023002a030c0c981c3037616dc735930b07fe034c06a88ad0992240423580d1084e081409084ad08ba02ba059c219016608ca10cc21903262152119c7ed04332c9c005c00b0bc200548ee41b38eda05d200ec46122b9002e00e800a82fb15544a14121881a103c208841311dd03564a685b711c1034e47385b70a8500762078411016607249f8856b0b6e16a400e855b1166234446488a3084e11ac0588e60816715ac2db85b50b5219ac00e855b11a622cc46b88d10cb608cc23588c921ae020c45e8b1911450076013801d004600542ad88c4801724440058027003a008c00a88c521aa15944a5400b81a624442068413001602cc33580d51166234c46b85b70cb637dc46540d5a1aa03542b2870c81ab19ac20684130ac625ac355896881674bbc2da88b30ac2238a005c91101a6435405982e102fa158410c891101660b84069817d0ac2103c209854d03ca17340aa87e921aa163c06a812103f613241f08403081a10442358df9001620dc40f93490aca25ac497896925fe0f140d9417d8326103c90a87610822104c2a681f1098e) (q (ReplayFast.packedGroup 6 0x1db468883dc99df1da436486f899d350bc1464b3f967e33a42448cee967f128c2458db892cb348c6ae8fd504be3d9a384c709167d22a633489651151316662c842a9ee331f41284f6f822204240fb4e6185164dbc1484bed84622e1410e8e6094df2fb43b343d5826a0f523ceca6f0f3a2bf27abd41905d53d460bd8a0c9e8b35d4373831527b1245624489149e7f0e6c1764f31814e11ea702d1bf04a534de05e80bf0051348e7028d3704b6348a793c39b29153c6e78d8a0e88830f5c22048d987b623641e94f1b943e0f144f14f098c2219cc8f08715001e2f2a537c3c3078229ba6c6cd95089e3632335c66b07b53c1e72084a522413bde11882511db72e1494f4dffa94a52ec9f1843695372844581855d161116360f580ab02b90db61b6888a875f0ebc0c38943075514de29b86fa892f119c6aa44498b1a4f4a00ecfe51536112400e43699bfe15442fc436186ce0d841b48a328927124c88c84971c753b5e1f381f688cb22246a94459a2ee3b5c232845922053b5e6bd84571b093b4e8fb812d0a7536c62418e6e921308ac11485db12111136903844d232211946d8444d889611346e54eaf9d460d2a41cceaf10713b369b086a89cf71bec3b18e7a9d8f005c1274e7b8df653b473d4eaf8922471a0e9cd7d03a539ee3ad93cc9ce731642b64e51a0d639446a84e71a0d635441358fd09cdb3d7483582771aa139ae2a4853a9cc309246264e5da5a239b2729ceb3063641ba728c45f20c5313633386690e26313216dc73905b502ce76080b31d6d393e35684418d061102724c231170a095c7049386890324e424b84811c39391e30085fd20f9391645894c49c87118483d4e2b9a2a519a714c44f210537e60858df89c3711742289490844f02941134e0b8a8a1d9a702c26f04c63d126fec1bd184937e608291f71145279609e814113c9183e305860f1c163f326fbc51d1e61379634682b68137012404d4ddd91761bea370c6e10ecd376e90f92de917f02f445f4d7d8e42540215bc2b7019135c60c381f702560ec259dc01716751b86310843d0dc222a26b2c1390f55350e0068d05a3ba0a32681cfc110c93296652894299bf07a40fa81129977003c2ee91dc948329ec4f78a4099730dd41494cb7a37e093a65ac207038d32ce2ee91e0994b0d0419c8290992b1d6c1cd834a990f4a7c0ee4c858e761d9a63bc10f020e07da62fc6670cd21ce4626c6e30ecd0d1e3ad839b068d311e03282549183005c4604c459f223dbc1838e8a987700345c04c3191c210e2495c3f9125525ae114822b001a25aa612cc152465303e34282a90bd20fac45d876698034a7c12a48d1a46a23425fcc527015d230600688c097db4d3437285f886b33f9c1ac84571f61274e2f682a491cb2394728844f1cb5239622d88e4914b1a1415485e907d619a4452497992f215944e94be587d6188492b45158a2a14ac73d4bbf825a21925d0cddb1bce144c6ef4a7194e23c6a5cacddb1bca12246ee451d8a42148c28e917e9703188421d46e78dce3c2c68484471e211b9e373845f088a340a373cd0108a63c02371c6e70dc617e2328c6510ecd2dbe233844f19cd155e1ac855708be3f9a5a7c64b0bf12cee00f8166964f38f43778e409633487c29f4aff8e7a0f6a4b1d3b5036e06ac4b1439d873a0f4255fc7390ecd2a9e7d592c094fb228c45880aa94c31d943544a39947244cc22791289473110c22d913a916b19d4a524895804222d41d741c9912a28e40e48d42947311142238d488e2319cc38885f893130c74a46497da182432c339496da63247724b5c5db04a9229e31388a692d3027c23e80c90bca49441188b8503ee05740ee48c1803223024b3c1bb036207da492c10f12492596389934c924b0124492809b237d258e0b381f692c343dc18d8eda92bf049c4a1495d8c2219ca4a2c9452295229645d88a492b74824a6d49598636393a4abc335285d25561898f9e818b0adc0624953824e00a2396c7270e5a41ba20dc1790e164e121eac41b07a925464a8813d028225b24a8c979027226224a7c44f1c351f6e1eb8ec906c61f6a4a6c30f06263db24a5c18d0b11252631f945290bf04ac0b3441b8636106a0c8c3990321210e421885e928f00dc7bf44a78c7e129a4a2c31b1de9250e9a382ee927f0c5418b8ec4927b062c0c380289277526c9df49399c3241d42429072888311047969364926f458c97b908f090241f2461c67b059e230a46cc2072775235646c88d51d1924d614e818b266e47a2498c223124e09bc1388dcc925f0e5c44f492d8ece2384a59427b8c1e09ea495c3e5067a0cec9c4897c8c3307fc1b18618925308240c183c90389249e7b690ab04ee358a492c10f115d248e0fb88bd23f516361a693d504f252d2012c1ff0782163401249219f824a0a48fc1a923f52476470843a922b489c90c4913a89a177411749118a661a62486c01f0549242e006938e92130034129490780ea000a482c0430291240e16686a2920317b42ef866e91fb184433748fb801a51aa47cc41f083a003490d48f78b5638e234fc69f06363b5a0aac76d0b4202c40aa48f59ae2022a479c61526892346468815f0a9923c6252907c91df0c6c76346ab82f21aaa2f8d04f21360c147b245e38bc617c433748eb8272374a474c5cf23ca30c2195cec51d5e0c14743401b8656) (ReplayFast.packedGroup 6 0xd4e5058353143938ee1448360878b264c4c183c5134533867ba8ce088e31904238458d83e21632639cc731c761284251911e9c7738fc24f8e3a9c6b1c5c1e84d2394ca02c44d54c73a20a44042528e3485970b2c4b74b4d9f8213e24fbcc731341086610c8d231af50b2e4fd82cb13ed232634288c886c31c0c87a928b06c211241118b4c9e0718cc5974ed787ae4d9271bd02515293896956871b252537de4cc856312dd37a618e8de89b3700b41774be588ce366a161d2ab17ca0b0a6f4c42b086e529431283489adb1b7421e4b95a37e34da5b6d1f72379086622e8218969b2d34233845d1f1a49e48814b4d9a2e361493c845b1af525864b08f84893700b417844938936124c87e44bf928648d4093853888fb193423e8581097e07da28ecdf70a392abe22a90ae953b0c5c5a64945928a3e5a4f4cb4307862d8246ac141027a27a21ccc337073207da42ac85511a902be0579275011529c69f88ffb05bd06e60dc81af03ed23b6759906f060e412a455d0831d0d223e2f488ed05922462294c323143514469f88670815f02bc1f2851120e6022c7a394d322b604444558a9d120906468fb814e815f06442888043015e0222288d073111e022c08893c50a220f94935819109c249e4939940b0bbe3a8ca974511911e4f140c880af9fa241d2011c023015e14a4288488fa3fa2abc992927325160f94045907314e20444084819109c23f445b6838326964d8437d888f0db21b747648bbf1116487c8698de9151d2db685f951c955f29c429b8aab8e064432538ca7101164b7c2d4907302220424381853b26c253b4a048920829744440a5903b090e38da538ca71032213849458361206929c61c1819109c24e6c316ca710c5a2872538c5590aca285a4a6cee91f1a0c0c85948dd972a29c424884a31e050646a6981908e33193423c41918322456c045894d1e8e2aac482871903822372555c94d0e0625340c8915b120a41cc0458111008602247e883611886385482e926b035a416c55784a1094a415479e905e929b06448ad890520e6022c0888043011225341f2926b153b06ac1ff494d8322456c48290730116042408880430112017c9dd814f1e8e0e1c1be86df28b640147a9889f035a177ca05853483232534a0585df22b649e40c882ef0655064685b8190940b52ac2f68d6c929b064437d90c9292d1f4e76090ab060e4142217ceb7211e42220c8c19126f210ba2bdca67142110be8fe8fd120e610bc8a4819101162aac1b38a9d070510be8a4819120e63f4404584df0fa62aac7a7842e84d304bc0958ed705d90646134927903220e0c1b34191a0e609a49e2915b24f2022c08883e924d60cac1b3838724e64c942db85a9032109a62bd826886cf25347ad8eb106364182134c3830a762d7491a832b1c4a01141b3920d04d22812557cb6d155e18bc558457b87d241cc0458111021214fc29d812d07aa011497680890bbe018c935939b0af6140254ec40d18ba3d221eac3d508b63ec21b3c36706a22a72712ceb120c20c1c824442f885e3f9418d8f4091e3389470c88f120f13896807849f09423892807d0a5094638820b9c173201d1036810840c9f53192447e48dd87ca241410488dd251d19467d4853e8c9b193432848dd83562372555caab07a943161eb92f105bd40161f490048a6f14dc1c350b78dbe1bea4a6c94d1d0e0c44762508f86363d82841c3191ed941d61eb88c105bd0f561ea8f68a00b4b14802834aa0e74b740455005808640149964e43a0e6390c83a507388aa116c84b4e539ca63d72833c12912091cce09387329e131b7c78447a58f4a0df21eacec1063642aa195c3d506550da697c8368a09f153429692de890b413c83384851c49419e24e84831c39413e70f908b09224262242c485211d40ee8888e34a06b40d48818443221540d6227845b21f140b63a893329e934e6c9f2911d08f616a429f4c5d89663174a684f419bda3d7c2458f629bd33d247a084a31bd1409e9d68590a04340849a78e24a0431224810486590ca222a810c4911c3109a613490ab06263b0280cd2c125261f2a134c2691d360c4c7ec46c38b224eb4a1b46878ec21d743618686a02326b454582d5160d401e9b08ec8a00b081c4554ffda9ca147c28d907896bb462c82e86ef20c12aae5af8aab0c622d7273fc5db1cfd3fce29f853b0b5214027f8c76106950db6281836c9fd73b047b4830320a13f9683f90910916389a784c3772869002e2f0800a8b7700842dd48c38c923c22452c667114922d626d88c28bd717ac45a48c9a7f623221aac25906a905ce01c817282c717b40b148918bc2224279fc6bf1e7d24d607089349fb715dc29685dd08fe007c2ef84fe9fab0e5c2ef85dd27a20a9276dc6690cce4fc400d85f893df08c476d469da7e21a7249cc50313dd1cd63b4873486ab0f941aa4481890224e4845848b1c3d0dc618a83171dd90d861b083709bef14646fb451d8a3a40826fbc51f1bed16c629d853f0b6214027e8d3f101153ec683f8f5f06363ad27bed14b225a14ac77a4d6583f635925fcc31706023df2288c51117f245e27cfc01704a53e661b58b4894870d941b18a429eff34541494d2388a243e224dc4931a46126c71a4187830e31da0c5c01f03164d427bdc0570c3a4cc27bacd7b0946361a691c493220134469b381a487bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c92e4f0d843a01b401445838cd60ea21d1c58308fd029605283a313a6126a387c02d0e1d3c0e708903a8c9f193c3b34d3b9b96099469d4ea19d423c0c7864f31a152372c13190089d573b0422f8cf89d433cc418c8f0b1d5634047bd8ea09e633fe48c18da71ef640da781c319230937be24f85869b3735d46b48d1d88863472387cd9b0e1e250a6d0cda1207a3c0a2bfc57f1e612886510849122d1337e57183bb14c921c62a28870907320e46f74c3199be40346185085a10a396c740849f1cf942168429181094246d2842c4a5094645ea0a9d3eb02a536ce2ff936880df0cd40374d6b9abe11448424d1d9ad63472046c08d1cce11446d94fb5a3760c14876471da34a3ed418290d88b0b4fac94982a50e3a1612733ce671b9936ce7d69193060a4332046c44f08ce02346b5cd6b060a36ca874cfc3236e0c148744e7787ca40340e78cb69b5b4fc49d24da1a07a2a5a046c4670119339e22784671b5a08d46734d8d9b1a119c444c451227509ae13590aa8b03160423d446588ca222468d825b1a6936766d08e7699cb36946ce849119c923469cd88d08faf0f5c3eb8856a25b09049c95083a10626e2850c3d710ae0fac3b35083a6222cba623d45d2231250e8418942818b031c02480c48a1b149428690a095cf4b5c62382bc95b72b6c58f8b2102f62b9a06bc0cf01ae26ba895d1df1639225e44b8a8a9c0333741358e00a25345044f340e7a182039a88fc76123d14466024814ea22b27bc12b5111840203ea7f7cd9504c63fba84ed09d0a26429a679c27104fa33ca7bdc2631ef531361f48c4c927724ec47d491f83de247a83ad3b306112e269c090748d7b191c35e49538442254a5a7c21f169d246600d93f1123125a610e8968924b2e244924a7d810229f27bdc6971ef5106e2cc841a923f078c48f4f278eba3c9a885cafd26ee2cc2880c309265a0bd287fc30923a60bd287ccad513760b3c59849a783d607c44d348bd917a072a87bc147028a00a22ddc20b0b7543d6577933b160d439605889b09283192c4a09334a16340ec9d6901885e70bcc3b34eff87ae0af442b4e8d8c964cd46b38d9b128104be17782ed025e4a522aac5ab0aa9258685888d692ab0e1c1b0437186023d62186c24108550c2e45691e886130dc4184830b12aa3a32185c30d06163a621b8c96106e23e4418c8e8a86130c3c18483111dfd141e297850688c700b4175418188c2118c6ca40ab830202aa38fd0dd05d90ebe32383e70e3e0ebc86ec3e906724302678c7ad1001336666c8cd7063633c2707c9ef1c1d435e1358e9a810f01840434623a3321f2c31150d59e7e4f046434e8f99f23b042298eb6979f3a3c5e7854ca19347b471150bf860a4142859d4770bce4a5a857c1b7035649aa847c90b2741419e00893969fe73b4c7f944c5a0ce14d21cdc33907361d9a071c0e3098941e6777831b226d3d9e7b3858720f1420e1f382eaa0ef018ca5946638cc6071283ac01b28d22312839c285015d41c60318a229863233c618418787ce061a837c0dd1e652246448942e9b5336a42338f5788ba45a278fcf1f08ba548278fcd5308a241c26d4cda91b6e11146ce4dff8ada37fa694c5351a521402448d2c111213846a6a80e501d210e2448c891063a176ca854d699b4e0c146b4425f9eda3f6412f8d629a5350fc29f4c9d8dc60ba47089298926324c47e58f1f1a510ae664e952305723d5a834c3e506ea41760ee828c90a321441954d3d84ca09f469e505ba01a0772674c37519d116c676985b08a0f3f042834da184fa09c468d45159b4203cc28a43ab87564ac2824c503029a42ea287d07720fe143c83c503ba58216443e54dbda01a36f470650259ebe41ec13b8d52938348cc092c9c10246049463b5021846e4804a174fc79dde3bec22f8cfe91234b0418e889129860aea7dec24105193a4e1188b849c8b0a341c34dbd828a051c7224d219a423d9484b82771ab136ee4988d2904fa3f2a0bed36102fa47a26aecf67214609dc6ae4d9f9b7636f422d84671b3d36f66dd916f08ba36f23bac33706721dd444d81f68d231a4418b8dcd04be402a348c31704ee098469e4623a976093c3118065098d10d621a939a81cf1a443b340e381c6039a438d0c110e21d9a72fd2df09c5382e13f83171ae936ee231845508c2368a59bc56d166e480252bc315062e3c3a391c00f28391a464f786908d7b1cdc35e87228a0f36ec2bc8e0b0a0d269e05586748d7f4e748e986bf27711dd60fb83a70935166e0ca8e7c8033006494b45079f824a6a208c4110b3e1674559441194be166c52b440f881e10421d5c77516720eaa208c41122fe141c8d743ab87560ea435e89a684eb080c33d82749caf45ec73e848b23392fe63ad876114dd2cde59c8775113d15ae59b856a974313e43878b4c966f2fe47e382fd21d52a763ad87610ec629ba134c26905dd25164a28a9d1f7a0c647494a218916128c8d0490d966e0dac51040c5836a03121a9c35306a20dac570427fa9ee09fc8b0845323050bce32983a5121a0bca28acba10a2a395c72f500f94aa02c44c950058de61bdc7414ffb8e522bf27f2c7130e813ec65088b011f2f158c5844f85886e10e42f2940c9eeb3dd4676845b19c93dd622e84671cb53d267ee87009e8f28447a0c565161135b636d8d6c9c7f41bc836872720d1) (ReplayFast.packedGroup 6 0x461a396cdfd07390a669f8829902721f82387cdd912b237ca336c5b5221919460108fe4859b23fc16689188b632d7c2b28a348adb083ca6f45519fe64472265cad109962c4a2a3caed23c113f683c8f92873b014c96e40999a4a05ac74a405380a602641ce84fd27e239fc26f820f051a039c18e864711fa40f227ec4df27ae0a3418e8f4489f30cd413443bba0b60a32073cd0f27e20a3480680e7067a07721cec09927e2376a052c337014907862b68165014b02940fb416794d6167458e40998132014c146806d0c52302a04cc09906ea0834029828d02ce073c0f090d507fd059e04c820d07fe02641ba820d00a6059c08393f109be1c3c0f0416781320dd4029828d0486041c10681e1278200b463b88d102cd034e468885e81330264029828d09be0c740698379073a48ec05f841f1e8a070c96f439da77e13e41ce934b26c21d04768879d07750e761ed9361073a4bc227cd3bf26964e1a069c053051a470c06944979ad6113c24b43bb809a4f621ced34b0df61cfc36e81c3073a30540b38c7687571d743bf92f085b32b5457e82cd1661040e81f8af88133014c081828d201a083c68782d906f2026216cd1c310a90ade34b82dc84ff1544316410380a60a3408191c304fe0374a6283d1072e4d84978427f8206014c14683351e7e40341078c868207014c14680d389be0c740f04099a696321a047d4ed1c21014e0299423011e49a404c808f00a60a040698d1526ca012c8ee85dd1a2a4d5c9f883d71d9251347e2827f0b6e040a13fc79d05324a541dd83c115c5034e04c808f00a6012c140821b020e043c13f8d1523ba17742ef80d3289a521c04e8ec90eba0f5c728879d03064eec1d6815d29c1034e2ef8f8101a639443ce80bd056e14fa069c5df01a61e7471894e30cd9034e9f887e10bbe17747e38139053202f459b80d3056f259c33a85b081a7040c8e480d285333fec532427f8132023c119c5b50e8d05fe4c28cde8133023c939808f050202649ab82330e8e040c68a817e84670264346808f00a6012c14082331a2a47742ee817f017a259c32c82a31eee3f1413f89370f920eac4f4427fa7e203b4548827f1ef505fe3ce817e84670264047805300960a041a78ec91a2a47742ee944d26ae4a541198b1b229203b4548827f882e3a82119d0bb046505fe9f882331efa470449c8fc68133023c029804b050228ac04c91dd0bba177c26f91d704fe040ca7f817f030613fc0118b1b046509fe3a393f101921e74a7780d304662cdc64642338392394204cca2b00a6023c0258281043602648ee918d0bbe31dc6ba80bd29fe19d427c888b046502660298a2b021e041c047828127e20d3c7649321186e222c328408f811e014c9c68d9e811f023c029938d0a7e014c0478099045e177c9c6804b0502086c992810f020e0f6c46c80bd0cea2efc0118233a8ce07269f890d6811f0264029822f0bbe176c9c6804b050209640e191cb07b20fb410683751bca0e240838269056e0324047809d1afa16f429d854728ce03b412581c904fe1b9c32082990f9e1f7416c82ab060e08cc6974099813238e4029822f0bba0a0404c94851d92513427e85df0096086c37d932507021cb40f58eae8e5b31dc19b815d017a19aa328cf7b28cd0266029822f0bbe4e3402581c30e761cb40649465013202743288119041a0f44335818b1dae0e6a328c0530096032404e9465045e177c9c68c770ca20dd459d8e6b0ece0f5ca33472d80a64e346cf873b00a6012c0e1822f0bbe043c15b80c928ca027432893df221919461e8866b066e062a029c6510e5a014c8fa472d8ca24fc433888ad0a7e16d4456472b8e561cb48564c31a14a1ca48534ba1a0ca113c83546519a2a194258cceab1d692a469f883d71d922cda328d467152249a414088ad152219423f0d3f10fc119469f883d71d922cdc08a8d670ca2137c58c4b3795de3ab45834b1988f632ec23c4a91915a4fc45488d1516312a46456900d0a863454456924b201a2a4410693df06ea044c46780d90a7e14ec91a85a908f63d1c59f88dd01aa1174233830721852a4645681f907b522b64568a910b164432548d00d115a32d4706924b040e233c687949b298a0454515828127e24bbc2d68407166e4d2c37d8b810dba2e844458a911b512cde1e98c95070122b661892691456409430991dd001a30c445686fb0dba1b6c21e903c915b4fc4812861323ba003c618828104360e0433888ad166e4472456d33d0c964b9c7648c9d115940966189273186228ac14093f1204a4d2c9b087411d921e748248f7b1ca140966188a2b05024fc4812879d2092394486bc3d715e62c7476482cd1595409608a8a2b041e4c8408984071ace3ec2618c281221a4d8476493e1022a28ac92593f107b61bec36e820f09be4c846188ba11116409450a4c95992a2e04a8e464d8c9a3dda812ca670dcd406e3778b8a9caf4d5c82e4e1b850249ea6b3c0d510720c6446e429f9ace406c14f4d9d8c124bf4a5f4d9b8c4210f26bac79d27b133966ba8e1b1b352cfe59f8ce49137367481241219cae507c09043a3898e029c1d1889aa19b3b0486b8cf888e747bc04a8472a18b0cd4a209476a07b1b9c9ec831904fd40de9f890c49ff74b4c5354ff984324f64a33827f04960fbc7fd4f7ba4de2c7234fc69f21e23f341818f368c1f)) (q (ReplayFast.packedGroup 6 0x154424d89850bbe07840529007070115463ba856f022204242728355068e19c490f83ff130a02bc04091fb050a1cdc30886130bbe126c0528ec926c21542052c0a51d19126e0888109015e02048fd8895093621522b7c4e506aa0d1c90f92690add21c69cd88712401029605289408adf26142b744e586aa0d1c90f87750c2625640888109015e0a2c1188b8528e20c221aad32509ca0d544c2c3e9280e0e021aac35509ca15be065853686ab139407687750c22184c2ef810d02220424057835528e214fc886837904d2437a272c0ed0eea1844309870312b20434088810906aa51c429f910c86ab184430983e9042a501c5e98355239e0e04272856e8eeb4bbc399c671068f184c0758959068e010c9f8839b815e51fc14543478c2603ac334834706124a2ca6743478c2603ac33486a70c22177c86f870306da0d1c58f436d91160db491a889f267e2ce21a3c30918e225649f884d301160a2c1a0833f0ece0d1c1ec927d07a503ae1cd93f101d64e84a1e923b12151c3e47d8a228a2b418c22d906a81d703ac309861121bd03ae1cd93f10bbe03ac269d06705dd0e9e4d88b0111fa02c438740eb8736184435393f11fa20a142ef83e90672419c3b382f1074a2284075890524761742075c4d301d644342e2853e81d74fc483382f107d20ce43b383a724120f8c93584dd01d50f8e3ba826887370f8c9f886110d4e184c44287c50736399c22d8d691a350e6ea0485df003209cc28a82ef291642dc1cd9273070d14564c6812702661ccca2e8515151d00662ef85db003251da442c61128cd0f8e30894670c264fc414683e3110a32e41188b8509ba49cc108819d063a435404648858702090434543e38c22184c14694ed046e0dec85b86690bbe0f8c1ed923b11090f8e1f18f4492b30a4c1b0493ba46a4fac9d149398e8e4ebc39f44e782f2139a49bc3d70d52215a496c3d729463c7a48ed4d11b3d23fe44294ed221923f646689e28e270fac3b3922b0e260914a8648cd919a156c53448cf875639da466c56529da29b2447c0af06c10a8e151866a90f302bc08c4853837e27020a2c835028a14cc9924145815e20d407893f128ce367c4478853015e03c410683e5028a22c408981ad07fd214e9f88a95041a0f9452991fb01be2a349929273257616a41d98a8b2a3e2a6241ad3250d3249ca3d8d2ef1ea903c60218049009e083443c88cd06ee39dc13980f087c7474c67240f1906a23340a6820d06ee21e40248043022603341f2900d2496233c08a84c9039e003442984251fba27d45418a8d14a62a141f185c30cfa07ec0ab88230f6205e40bb8a93150e48e40788dbe90a720d40a6804310f2214c028820d27e24aec71b824a919b20d443c8383264a053429792010c5921e61f2804327c2026a429c835029a24cc2884835a73249ca40ec2eb05da007c4e947e3a7ca53b43c0456f842a2ecc5ff94a9186913965d984a118d911ae83f85871ed9091e045836082e34fc447e899b02e253b44d041718d5219dc9f893ed29421f8c4c786af132a13744cb88fd1336298447f89a302e226744668df682e31da41f185c3099211ac2ca82470e1620744108853106a1b5498088790ade26440b8898309ca459c105892c91ff4fc4a6c8df691fb3b349f8854113ed153e900854f223e50ba469c04328fd1bc62d484f3119a17243ad86f0915b38443e547cf8d4e22a2345c68b0aca04fa3e4c06327411d7622d845d1b5d039e0738d5e8d8741446a682771eb103e63e280f91aa919465a485651429193e81d8ec708fd185e1288e091ded16e619e8250877709b406343b1898e42c4361419f83fa02c40cf43ad867a193a1cec0db11a509fe0268ed084673edc79841a99fde09f41328d3282bb52ec6ff40e782d63b02065c0e7022a0e7404d815d01ce0de49f89423184a081c0d480cb1cfe4172073c15d073a1ecc1ce809b02ba4fc41d880210466039c1038d0f06f239fc1dd4233820e043ca1189c1035247dc5ca828c835b06f44e0415d835a05746cf41ad82ba04541ce809b035a0574479820706f2196472b85db23fd06b60ae839d184a04520aec39d01364f841bc80e7076209fc0ae934b25b61bec0d686d923a60eb4119427f876209fc073839d1302081c80681ca8763039c9cc839c84ff039c103839d020e47dc91d9118846738c49ec40e781360e744e0814d27c24fc41078d312576397c1ed879d0a664f6204dc09b022a026c10793f1046619c4698839d0f6639fc07387370b9108ce886827f24e609fc119809b00420e741d888f31b7a35d21d8c38104fe026c1ce8d31004236f4146831d04920ec430b86511ae90ec64858d410b7109fe04d839d201a492c13f821b0eba0e7413f804f23ba1774140809b2496350441683b10546073c7648ff107010ec61ce827f105a026c806866b07621dfe10692ba8763403441683d907621d6c94481291216013c8ee85db2496302c2a9862c84ff026c925900d073a0a3410e827f0ebb526c3ae94c484ff473404d900d07b608340e78ce920d2492c13f475d81b243da396c767067a4e1a2dcc05112a602320aec5b90e8d026e0ae872d073a309405e820701360084024868d1276233c87b93290eba47742ed891d29191d764c4828c82bb1cb4010839d0092041c08789c1123e07dc05e815d24e60e0239dc45108ce) (ReplayFast.packedGroup 6 0x38fc3958c308b73031c91d8c468aeb47fca33453d83d217240df8c2489e30fa43b183e5180d13067b78e93054510f6511840980c20a8a1f1c04d2a090ea60c186bf07510f360658292870b0cf445382ad070a4efc0e74369804200b417882e5127a4cda172d34707c50b760fd81ff141d0ade49e9294856304e445c42ad8eb627bc2dc42a98672250a14dc4f30b524faa0a9c3eb0cce19a49f8801b0d4e1c4c5fc8e1125824e4c78188ad203209140c78e25079a3b6c39e83cb0d72054a14bd49729a2519a12dc6690cce3772015c8e70c5a096c01585a9221900ae98585bd052e18440158e42852f31f42e681e903ce4fc400d867301121924951829723c230ec5e74297923a007212dc62d0b9a07a40f293f1003619a4333873729e60da47b98a6f261e25fca3341d1a05e14d2054cbf90a95024604487430ce50226323871080db1854a054055866a25aa000d0ef0f0a414c0368fe3110a3e0c00090db00aa1edc41b90c7042e434202ac00121b602444428f83011243c4304806d1fc6096c41587c3104a0a6c8678217280a12cc863901f007e1904a5682971c66001c004925303a215a47c285d50a8213c4873857721d614646f74001812222147c1808921e201b47f1825b015238cc0008489218e013487782a90f6e1eec3e187df29324c4c15b80551aee03b404242a9811243c40008489218e123487588851f0618240368fe304b654d44c08ed8800302444428f83011243c4304806d1fc6096c1548225000243bc2ba921329310aa604490f10f76216c2ba90ee843f043483840a9811243c44428f830c1201b47f1825b006e52fc3db87bf0f7647bc3c3885b171d02464428f83011243c4304806d1fc6096c0488e3300b252fc3df87bb0f0e216c05490db1292251a054c06d1fc60aac80f940521a102460368fe30556407c154809111ae436a048c08921e243bc34b806d1fc61874155901f055a22147c1860904b6084c6338c63081218fc04890c701521edc3dd87b91092216c3bc85750cba18dc24687070ed21b4c875884f1302223476c83150e6102a604e821f110a3e0c04490f10c1201b47f1825b18ca4894a9a8d771db24de491883bf21ed02463048915106d022604490c721de117c3ba4089a7ae38cc0548895218e262c0368fe31e7a35dc4428f831db205ac03e860321dd01b6877905300da1a5c8788089012238cc054c0f30ee9024682990ef00da1a5c87880890d2603b41dd406da1de173c03690f10112414c79e8d7701e61f2a036c09121de01b486784531aee011c04480ed28fd01b6877806d08ce35da036c09100da02240768fa6812322147c1905321de09c430190c709821eec42d853d088a436c86790ef08ae186c8714089910a3e0c82990ef04e2180c44d8d77115643c434b8089218e13043dd885b0a7a436c22290cf01521382044d0ef20a622ac878889b1aee018411888851f06319c631804701120a1485a82dd0122481471940918d2e09c43018037100a01643cc80b905ca1efc3dd86f50dda18ec31e87870fbe1d6405a82b70fb2024415842dda1de438c34a90db0152112c86740a9913635dc14290ef20a622ac878869700c222147c182710c0608746328629087a4844a178891055202a416e87dd0f722014a9a8e3305ea3b646fc947c8d2b22ac87888851f06414c877827109061a54225885910c2433c8f787c1063a4c1425580049157226c3bac7751aed226e23390ee912b116c8774885a1de34542e74871a8061cf428847d1819649ea3bac77521dd1f2e9eb8e328f0b118487147759e7a173e22d90c6877f242c02e800d123e06d493540b9a97e0b943dc85d3288d024e04987d10f0a216ca0d80b9077e173a3b8c28701951cce53882c48df334f47f6468f9ca624fc4554347815e15bc1c1867107ae1ab434783470bca192c57343478d2624641a38ddc8d1f15bc9848f7104e515be33883e526124fc4057856f04e60cd419e94bb2182257444d87c51a3915be0ce867081fb0b5c07e87ec8aa324341b283631449143e50a8a431f310d3e1a786a88a1b1dc437c44e594ae13f2262cac7160e0b3c4d6449b9cd210621d3c50f0a1a42720b9d05f1c2a05cc82a42a3851602ba0fcc037281e4c7a018c03700623372052d42126a6173a046c4e50119023e8728b00811b0a8c052849b0eea0d1c30985df03f2242c9d088851fd23ef41c091d3011e02321b6c3db1ae907e61a383a70ce2184c1a38611014a437c1eb81f906da532a1d3c2a3014a126c1a38885015e0a149d542a38c2202943ba80c7068e184c27288570546487c47e86710b6a13148a48af307820e9a151c551014a126c2728985068e215c3088775018e177c2ee8537098a14fc442873320ce17240f1819b0e720a8c177837910e244720cdc19b11f9131648593a1098915461a380a509ca215c904888489cb0d1c80144c58c22215ca33449b814a0d1c30984c52516126c42b89590516234c1b3449b814a0d1c2718775068e184c2ef867109ca126c90f90fe89371844309849b155513961a3867101d21a3c1f584c5014a1dd430886130bb6090418693b7051e48248338c3325ce24143e5903b140616ac68193ea898b0294123449b92b213140fc435581960786749828c814b1dd41a386130bbe0d5490f86710e6e13942b78111021202bc1ff8285130a))) (q (q (ReplayFast.packedGroup 6 0x1244239415f82be061e2308eba82bf057c2278eb682bf18542fd86d30a5a3af435983670d1e0cac2058e870426184476185df17b2085c75c863f02be3a6c30e88490f6e52fc6e984670d7e33e20afc31d046e51dca0b84bb02be0e5c2a74169850602ba0a8c06f00d6129424e818702d205440e88981231d074610b8981234d061e8d58217232505a624e806b063634547dc82171f59054679082171e2101be03787b8824b3f6c2968423001e0044502406f9d0601bc18d8de280df005c73a8499130239f200bcbc500d6085c0928de300a23a0c1828311062e38bc71e8e4b0442049c468830b02a214cc29881690bda177ca05801709ee24ec4a581eb03da01ba00bc1270442101c23f8017029206dc4b18337124505a6093830b23a63a8c7a98589080e05240db839882a33a0c1828e2f0287049c028814e81331144676406b83a21224248806b1cb6026401781251302378a092c31b1d05047e2e58f0a80d70744244805300d6460a03ec50311fd01ae0e8848900a600bc035831b1e1501ae0e884890906014c8b7802f042a0c5c0d6913280a70744241809900a646ac01793290a660c6c7904067813a48a2029c099005e182402989810872019c6e6816b061e44948ff85df026a019c6e6806b01da043c083807d292613e4805406b862a500c8aa406799a21afa029c053005e02640358bf3023e47fc99485df0a5a1afc0339201024a0c5ca018efa824b043c083830504d23b52033d1ff0bb62fcc033411f813201ac08f8d09021a2fcc0a9411f813251ec035c04d00d502660e8848d005e120c8d384911cfa331404c91b7035a0c5c46f409983a212348db81d1091a3cbc029c31b005f00bc0e8848d091245ec68a8fc2805f07442488483091200bc7d28e5b22de014c2c98f0a80a7074424484911cb6120c8b7805322660c648c14053809608540e1940301923054086810f020e027483d8da307ae47a49448f0b013205a4881805324f502669f885290fc2032c924402f83a2120c0178d151f7100be0e884910f7200bc68a8d2518321afa017c1d109221ee4026802f00d714cc29e81bf024a0542017c1d1005e345474a402f80e212443dc87d90bb6177c30a8fcb013211447d68f951f964ca42968fbf0d66047c2918c19005e01c40338541240213b441787970286064c17782ed29c2061ca344067809a151c21b806b00ce259c2b693808fb312448ff87b99a2a37ea0e8c1d11cde12948ce865714421ee42998a2b0d32468c3ed8fb28f73074473786571442345478c87b91f6507460e887d922d2127c8ce8cab08ba054c6db41d183a2465c0868db71eae1f660e891970fb23c6468a8fb30fba468a3efc10d077f0efc9d047dd995606b43edc31722851f663ec87b98636468a0e8cfaf099207443dc93288fb334547d947cb8a5a4ca23dcc4831f5e12648ce91a30a663c6468a831b1f651e7e9f893c283a3074424e8db083a3074473a4799a8c6257a15bc021056d129e30484a68b2714f442943bf8a7a0efa273c59309cd1e161f38d708c9b07d432640c58a7a03123b0c53d115d0aa63b082a88b030de405740a7814e1602185c75f1e4d0bde9f882f684ab09542f3821d0bb60c2c127447d8ec211f2322c76119490ebe32283ae8ef3081c45f4775820e24923acc02111790ae6a1882b88e3f17b438f4743841e4dfa39cc71516691cde028853125991cc647e951b13191cae0fd81fd03fe25d2389c3811f7a0e1a17bc2f725b91c46065837c85ef02347d5424985ee17e412482ee8c33080c1e0879f0c311c1e3088ba88deb3bbc22b8efa8ddb140c43245cb8636460a197d0cb0b9500d647a8290801300d419781950012050a369c4391e1e116c79a46bf821a054a32ec10d077518de25994d088ef13dc23b44398cba343421c8de70c6e04344ad46b9821a1a560239342887310e431bcf2508c23cd221cc65d1a1a18dc74c80371e6a180c79e8f370d2a52fc3db87bf0f7647bc3c3885b08723c4c2278f348d2b19743158d0c894f124404a94bf094e18fc24881f90b323672343cf3d0d5d001642c886123de1f0400293048cbb119c79a4637a3fa0a0c1438eed0c6e197434a8a1b0d721a1c57c46b99e120d4456f4695850e19747628f350d2e3cdc79e8f0f088a3e8c789468785060a1c77686371d8a0f5c9b787db126e230447a465d8c6e3b1479a865d26d518de79a93f1255247f414388f500c63c4c22286368cbb1a5c9b78f368c6f01b4787462b84b202ba220c0412a0910e610b8b8f1e390e4e259944483a312448cb41539446509c02e805f12cd02460488d150cd2502c14685b50b8e1a9c5f6829323c20044006842127e2250c0e88153048a22941c9838083a3392442a40918b6a074422086ad0cd2199c9f8801b09ba4bbc32e86870872024445d862c812319a4333922b0c6e18ac048443988721e046a14687a7e2006c54e89331bba1c4c345465da7e24bbca339067120a14fa220c6a70881074632e828503a21a9c76b41d184622e1432e866903a20a1414089ef0c521ce470593d88cbb1904353865d0e721c5c343828b17da41d2343c6690cba4d14518465d8cba1ecc29f465d8c821a9c334828b046227bc5c281d19db63f040e846419ee6393a31ec1cd033518de1e883d907ca2afa048d3f1003602422eac1cd11f9173e34384c68b7b) (ReplayFast.packedGroup 6 0x98e0468672845b136c26789c48277223c09d86eb070e0784057815f04c6073c09d86eb07062a2c11692730ada0eac00483ad050508b69f8822d02bd04ee58481e104c62a2c1358009015e057c06e8a1111fa083c2b6826502260c745808b6d265204ec373426b83c20024057815f01ba4fc41038659298a0f5c1418b070eea0b4c57794f124f60b9442842659516002413180af02be0374930820f247615b4089831d26c24bc43ba827f0dce284409c88cc84c73d34808823f833a057a116c19d1e99057e116815f142241047a0422d845a4fc444b422d898a057c11688fd21a649b42c58b0b161249cc1e48ae502f648dc56c422da1a6057c9f0822d0efe2c2c119ca1116123594a838b04845b057c50890d316024f847cb422b82124c2a114c193029a06a446386d28353064c09c88d51469057e59b93f1085103d62b08b42818b0de462c40b589663e12043d0231a11005e07a90a9016a41ec7b4800904b2021c224815f1d8210844c085db1aba4afc25280c5002d057e05a907b001209640438f690636249a07ac0b520f63cf4308844908421844004825923c2003400890b31fd502d620a8259015e519a049c15f1d81015e28f85210da5002612c80af000f0964139800300ae002401c809301ea001c13280b5261208cc34b84a308e234aca63822b19ea1be47ea83071a5d02d6001800700ae1804049800903520fac119835d0946202c404886310b60fec37c400781ea024c0048057000609cc12c8229000e4c2469d4007835234e437c835d1012216c4068789100e1f0c251803904b20c6490b92670602342416a82c90ba635cc11680b50bbe001c8e98325047d08a6139800301ea34e4049800900ae0964984823306ba201c4158c911a92531c1158fd5220d03d600186f9000609f4131827300ae002404980f301ea3a9412c8229063206a2114c039261240241ae84a3101a1e24a1c87771f9e3ffc94983971fbd03d612c94c68127015c001851f0df1015e001827304b2015c13e826324f23fd202bc00304e6096402b826524f234d202bc27304b249e46d140098012000c139825900ae099493d8cda80af0024139825924f633b2004c00304e6096493d9284800709cc12c83e7000649ec711400387ce09641398003261242a2001c4031ce208a41f38fd700ae096413992791fa60f94019860706ba128c403880d101620243e187970f12218c42d809300124334027822d0bbe09ac39492670cc20c042e985d70c76414436791d3024e1dbc192823f000603d415740038f123d0c001400980120654483440387ce08a412c827324f23f4c1f29309215210142019014880b09cc12c822b298e0f9c7ea87d288070d744068789094600cc03c943887f71ca493386610bae18c436743e784520964139927908be3f4a1f2c51f04d508a66b1825904e6357c93c8d5307ca433429582290022012c70083eb1ac2128c1ae83e71012175c35886b50d66216c6a68d5b05e20e243e68d3f125e499c73843eb84e6096498443e79abe09cc1f290cd0452012c70082591a5a49e46a9852b080a18741ae8807173634fc11583071a9a3f5418c8e7084530964114827287cb0964a63827284d7358c1358fd887170bdc06342a19df60a842338cfe85430f941c58eef05421a521dbd3230f6d0ad629286d285430a841db82b51dfa0f9c77a849d0906126437a8dd91de63be49bc85b725c90f9e77d82b51dfa04346ec84a309223bbc779821707cb113c77843b7a7e22c1c75982b51dfa1a5c77d42a1854233fa1c5c45b1df50ad677d82a119fe3cf422d8eee8543119c77d422f80a24cb210ac19306c604e4688840283eb00dc30480a483e7023c47e41e983c204143e841dd83c204140ee80cb298d07760f081e703e60fec10d804b1162049c06d810501be03740f881ed1a2a08bc0f485db03ba226490882b5087e3fe20f9c0dd1226086c02588b1024e07b40de94f10cd507a6082927b03c21dc414841e183d20f941f581e1126e07d20f4c2a1042a07a45c282311e7a0a320f7c72b130e44a20f0c1ef054208540f041efa8660f9410a81f303de261426042a187d62e1411883e50e6607d210acd1503d107d60fa84bb188507d61a684f083d33de40fa8c7907ce1d945c28231042a02840fa81e903de0fac1f28c51187e0aac5628ac307160edc63088fd28c61e5210acb8507ce0fac10a80ad282a2dec6288c3f0542318210ac4a7199a0852253cc51170a08c41f28a9107d60f9421443e98a32161a0fac4a7015a31441f481f518310fa666883e928c60c1463044bb87ca26121f4cbf307d22fac60c43e9894e02b462881f587d20f940fa941118dd07d63af83e70eca07d43b183e52a0639e41e894c50d524282253cc51170a0f9c1f58b7b178a31846118c3f0556145c56140d981b202bc21688a288e74d2c95a4439889e421a1cccdc708ce46d2185d027252505c60b8899e85070f5c97890d28187027c25980c329fe11ea130c4912431066602593ce832f09840cc81971c9509862cd914c83a3140c40f888a830f07fc5be415f82be116c75a415f8c2a3a1c0af825904ee098467c886f1d35057e0c386111d861854743815f1d7e113c2338eb719f2085c75c84a70d72374a0afc6111d86185474385df02be107c6b7932900223af46e98fdb09fe52fc75c85690f6e)) (q (ReplayFast.packedGroup 6 0x210421b8c8b0f8203cc325811b823631d418b8c050c2606562538c4882374c5c309913081e71f043ea85ff0b4a210421b8c8b0b8630e40ca921f27e23124402811b0e2230141558c2b25522e3407984b0832b30e44208437191616fc3bd84ef191231d40ca88fd24fe4bbc1c486710d7a4a7438844378b7e123c4e8434b8e561c645dc8bbd0696205404b8baf0c962ec4253831b0c262eaa1a5c445177616fc3bd84ef178214ac3538bb100821c442438bc30af208cc1a5854509ba10da295c8410a5619c439285a31786487c18c8bb48e572f1c2918cad191e182c37c4719876a0e3436b860b0b4b14ac37c4235834e08d42d28d150636306a2d2c61108422fd211ac6112816262c11a846716fd08d60d3826d04764c3c2818d150b7e08d4383831b181a305c24785a4846b069c1368d1523ea1844a059513046a1c1e18d8baa846b119c11a45af9a2a1d14214c31b077108ee38c87210dae18447d4870711864c3c8f0800d001e004c5e58f4f0b5e1a0c214823a8e43116c2fa45258b7e200c25085251e751c6638c8c5308b6119c6248f3d170d1c66324808d094f0f5c2e185c10cde19cc34989190e221c5425384dd161d1c462e185bf09ba2c4211ac235172d1be6245846f1022347a289c443193512c69f894eb0b52273a1c5c509191109b61c584b10ce209b4a22942909be23da136c4b1071619c49eb826d25de473460f903117c509b6258826d021e069c1c586712576170c28f84df161909b69eb838d0dae069c13685250a2614ac2f98329251a1d12136c26d099a025c40a88410ef6069c1c586710e4a13a419485a30be621c4946867906321d122d1c5bf090e168a275d2ef018d12c61dd838b87161374a2293f1034e170c2df85c1018e2c4458784b1247653b458b8b0d0d8e2c521c5cf730e1909b6275826d071513ae5db82f70b8616fc27580c709ba511437c8b108deb1a2422f85f489d74b3c9d841a78dea335438c8ba3034e2f349eb84eb192d1be6390929c8dcf08f420241a7834e1c42275c45f19a5069e2758cb1034e085c651871908a22e8a275c6f519aa1cac64b898b0c224c3c68a86d30a063084373848f1996544c66184eb062a20a463d8813262e1be2395c48b0dcd1c6637a8cd51e7a1c4664b845b19a51be604b8c408deb334c37a8467174511b6244846c8deb1bd45e686f9192e128c37346f9834e334c37c8cb1042e113c65146f98dea2f3424886e68deb1bd465886f91996123437346f983c2069a37ac1a70dd7043422046e78082315a1e6d2f1079a094207ac5c1168a16fc5a38a2d0de203d2017c02f200113ee020950920ad12f61738529097a138c3429495208a13ea370cf01089e3c2a367c04128cd1afe3ae86bf08a2113c6d146bf97ca457220dc1fd08350fae1f5922083930724a4b46b586c628521f5c1a914e90f3e251804080072b2c5798a15221a000c10680dd27c202bc08983ff0756100415dc3ff079e5194158c3eb0805000e10680dd27c202bc08983ff24f60eac20086b127e2003405f84031d920aec74883d705ee0f2c35a800305611ad667c8ec3249a38da358c1910086012408946638c7a19161eb91e910ad18ee3a38e350e7d102620493a08c63311431886d306070c0c0004631860a23ba300c601275d07860f086be8c430784388436983c20da21b7c1e106dd06460f08190879b07841e6432f83c20cba0a9c1e102a5181e0f090ae8c03078461345fb83c21dc2054c1e10151175e0f087ce8197078406541ad83c206b204dc1e10135174e0f090d48b9707846cd459b83c21cb214fc1e1053d118e0f084628b130784702454f83c2317a179c1e105e514f60f086628a0f0784283452983c22d3223ec1e108f912fe0f084be8a330784769402d83c200b228bc1e10ef106e60f081b889f3078438c44f783c230da278c1e1115113160f08abe897707847b744a783c229ba238c1e1190910fe0f0864488530784370440583c22e02201c1e118010fee0f08cb687d707848df43e783c225f21f2c1e112450eb60f0947086bb0784490435583c223821a5c1e10c410c860f09522863f078486042ff83c2351a173c1e1291d0b860f08fc0856b07849c5412d83c204b2157c1e114510a0e0f0926a84cb07848fd423f83c247da119c1e10ecd07de0f081f68453149c15a41f1943a18bc50d415f86221b4a09dc201265504be09789f8818b020c062407385fe0c04369404182760c94508804100e60dec584856312662c02039c073055e0c92020c15f16122c2c0208ad9064a05ec1c08ae503e2475447e41f180820c940af8381161608cc114415f80e60c941eb813b02be0dec87a82831d9101ce0208ad9064a0d3409d815f27e226b40398231048a08fc57782051e8e4b2c4528b0b27fe1ff43f5815b29da2c0a039c07302be0f5c15e92cf04ca4b2a039c1e102be0f5c15e85e101424b2c3ad864b0cd229bc6078a9a80830f5c0af813b04820b040f8835506960b8415e829503ce0c941ba8a9121ea2844577820306f22c241a680a116160f0c9ff86c90ffa1fe43f287ef06420c7c03981350272088c57288fd1f7a0b9c1cb92c900822322050c2bd245602849654355864a04ec1bc86e915350c967a38a110e021b74172c55b16050b4e0a086d2855f04ec87a8a9105070a04839835484d7158458042658c96) (q (ReplayFast.packedGroup 6 0x202c236841904f6480c1c6803307721d1404f8689043616e409488a3015d00de0d38015076a00dc3a291ff0c2a10a201bc5f3094e02541c781a70e4e00dc29883290d6613a441288731b6617d201bc5f508ce4de43444015802a069c04a838f006e17cc01c83b90e4e149468a86d6807300e4194851b04da210442e831711020c1433c84cd125e17ba01bc015034e02541c780370e421b5a01bc03906520494296838d006e28ac1dc40378b863ce440b8789092200e41948037063630bc1db8744807300e436b805b0be6029c29985ae814f00e436b805b0be628ac1dc831b062e1d1434c867880b712946084039807214aa00ac1a708de016c01c84a310da141c0d3846f0716016c01c860509461064405884104da046c0d3846f0716016c05387290072181425184191016210413686f9002a010462540158eae16fc0eb81df0e9a15dc11a8b5b0b8a16dc26e84df14ee2d9c4e48015155a116c02089df0eae1d4c2df874d109a1a9407a886727be21d49488b68814f00e430284a30832202c420826d0b7e029c08d857716b616d45b5411b88b6331a053c6050df2046a02dc05b014e12c41c5846f034e34540ca88cb02da2f445f8826d1082217418b8881060a0a845eb892f17b905b60d384b1014e345402d8195119605b411c8217047508e61c5846f012a069c2e08727094a09b4420885d0636220411c8bfc832b04942969379195a119c5c9405b814e12c41c5846f034e016c65384e9105220fc1368ca9130234540b6cbe90636303202dc0a709620e2c23781a7042e065402d816d06b908ee11d8c9a82db1bc40b6435da6f235bc65f84ef172d05b604a8739071611bc0d385c30b8205b4587423b889e331a0b6cd150b82137426f944f02da271c4ec865b13ad05b63ab81d703be1d342e0816d16ca2d645b187270b52005465e8c170c8652fa0b6c0b11502196c53f405b8b7e17045918591042e170c2df805b147616fc10b816d1a2a02b426e84df047626042a681eb147e28dc4bd8543016227b211dc7570b7e075c0ef874d197a305c2748a4712f620bc00a91f882db129451b405b80b630f40b68881108609b202dcd1509d220bc3e0854d0a96079437285c9130208ec5e88be7062252fc02d8bdf04b24afc5ea423b863630242278c1a82db459c65e8c991302016c5f7854b185a05ac0b686e5172e4a8463541959a2a203c3bd884109d209b411d8cbd063626045f740a7834e11bc1c580a7191213a4414883f04da322c2588c83012a065439c835c832b0e2c05384b11906170c2df85c1032a2ddc5b884b3147e520c5bc419588de0e2c0d380a7191213a42588c83080e0654414883f04da322c2e2853b0b6e1464944435d8b8616a42d6835d08ea2dd453c865b01622dcc9f889ce88eb16b42d484df03e50d762e185c116b22d4425994830b61029e2588c83071611bc04a81a70b82029c6458727094a28f4420885d110230e411cc5910e722d842798b64814f12c4641857728a2101c2e2835d014e12cc23a8c7e814f029c27c854903ed06560d38c0508de0e2c2588c83032a159c64484a519160c6c5f183050a5e08e462d4567894a322c274831b105e209c5f187c110620c1418b94bf18b631d409381c10ace1bbc64745678b82159c03d8905171912c61c581a708de12440ca85c31e7220543bd84e923de216440b87c10f12124431f86050eae075c0ef874d096215e44a394bf002a197a2bccd15182614b49bc8c1b08ce2e0a258c4910b863ce440a8841147a1dec2748cbd0962345460b44b18b863ce440b8789092200dc18d8c2f17e20ede0c987368717069c28184a70716147c76587f119150e2e281846f034e0e2c28f83b7130212c46418bdb0bda1c8ca5544b18b8618146fa43b78a06147c29185c317c628ac0928bd126f24d645f48fa1076e48921c5c4b10a3e0e2a295c4a310d912c628189810a4612c2283c041189d016e2e185c100b513be2298c98896335bc5f744a78a36069a237c095094e324c258846f1942113c66744b1812a069c291851b17ee2604664446f812a129c6498217195e069c2588b9f09de18546678c1d0a0e1edc8f7882508de13a42478cc126f214b46644507812a3152277c095094e502c64944b1812a119c66744a7812a10de22d8cce84db129451e423b981a305c0928c12846b170c2df85c116a62d542798b50832b010462440f380821c3204ac23b01e608d413681a7012a0654305851f0df20aae22d8bc6832b2ee45f18c8b091e11bc40b87c10f6630147038c8e812b069c136823504760aac04a8195086e11d62278c8e886f110c0ca42ab876a0aac36b419598fe0aac5dd4095811a129c11d80f3046a09b40d385c30b7e12c428384371772322404a850909d220a440984750c72065221bc08d094e069c136823501e608ec258850707ce18941558bc1174a13a421b88290e4a204ca398097169e2eba258cbe305562e9a253c6a7245910de0d3851f04da1acc2748825069721cc6d98bc68557182c28f86f8847708d411d8c830237116c65640f3846a08ec13681a70e5603cc22d8c8281e7069c136823b046a148c39585ff0696169404a87190b8616fc07987bd102a11bc04b8475091e30e431c811b191503ce38c834b0e5617fc2d28841086e322c0798817012e30e418c8c75011a4c5a079c5ff0b4a) (ReplayFast.packedGroup 6 0x521c2ee816d021e47fc126416d814202bc9f882df07ae05b212ac0a1015e4fc416f83d704aa05b632c827f02d9095605080af06c20f5c53893f105be40dc159810f04aa09fc9dd833b0c410956050810f049b0284057836114e2386c9f882df07ae529c81b82b30d7e49541aa90de82db02bc6cf40a184aa3fa4162816d07ae1aa4333866904f2313412686e3014109e613c837f111d09e612a8fe902da06ba12ac255216e09e47f4825507ae1aa404682c502da31f415dc6a915ce192c6ee42b1811a2d3a13ccf731fd109560578954844f089c12a825b07b61e746c6425ba47623fa12ac2cd0235089e12a8379044d095638086df044e0d2a128c4531dbd089e1138a0b0ab62b72113c37b04a2089c2ad8a0e84a3243c57a8497035e2c9416b88ff239a26ca113c37b25de23f416e834d0ab622dc35f83c11a2a0a34118815b0fce1fe49ed8a1b035f096c766400784b202bc0038259015e0d8412c896b24e600641fc82270792095412881ed035e0caa128c25924e60fe412842559e7e4f041584227a4e60fe412c896b00320ae4195825924e60fe400c8227035609469a582b0844f0ae44b5832b1216229c37d41af9216350420193af04a9069e18b83708033096405781af001208740d383d71806188c8cc896b0892089c1ff81e303ce08347dd92c12032195438d82510bf200641d84251801209648cc83d70db60bcc1d84227a3320f5c1fc8227203209441fd82ad0bca07b41d142278c460f2c11392c104a20fec1d08ef6844f1954113839f0561069e0d786830d52002412c81a70bca27bc3148c7d18061c541ae41a7835e1a0c354800904b2069c1bb8347114a09420d3c259015e069c13c41af86ca21ec0d7408799e6021a0d7d28b04b202bc003925f04b2138c93983f906ee0f5c0578e77020e0aec11983ab049e0fec0d7839c85771d6c15688a7001a0aea1b2d25f04b202bc108927308020d940ce861700110d9612c930909c60bdc73f83d7079a00221aec64f0c450d56024823f1e190d2e1668292865308141008a0e85c30d3493e8709069a1c0a166cd150d7d0aae9f88246839b081c9aa80211a6e07340a38758802b4dd400a428385ee4bc213dc12728e909b60a682070d61029e9b080a6847b14d41708d28814f029c354423b8476117422d8dca847746042338da48473253c711409996de026473241bb9db61cfa02ec05d098d00d69f881bb006908d64dd89a5136a238c4d74229a7e213aa110c2291bdd057e187815e8437128c2c341e98c1616ca0efc13907820a820eed1c31c89075e01183ea838f27c41b289e6802b00543d741c3854638ea0ddc063052106c6960889c834f4c2443d4195843608840b6832a830b166c146416d859a17a2094c105051a07a4148411b86f60a4a07ac0b111f9029e9f888fb27ae53b49a585cb14461afa04bcb33012b159450f4067a042529c786405ba60e1532029c57f047a17141aa8404807b12cc03186e6807316b40c2820b038d00de2528040802b005401b803d174e069c3838d15007100f600a8095006e2f2401c81a7007a2f0435980530a0614cc2748bc3104a1c9c1a540538fe200e201bc039009a276c01c804d083e00e4033852d012e119c01c80670a5a025c2278053006e029c5f340378072019c2968037012a069c10b80f517322e4c02d8b9e81eb00e435c8036814f00e40d38b9100da0c6c6044097806e00e404a81a7199e331c02d8cad042e327c22886eb1739019e0298039034e019c2338bf506364e3460d406780a614e401b81e1034e014c01c8b7f06364e345c14053806e00e43ef80970a62014c0338b96812f4ca401c405388ce00dc01c8095199e314c0208053042e114464f4067834e1acc01c8095173a2e7c28486ef09d22094439898126822e6201ec8cb0073069c033803d007240ca01ec03d0073117401c403d802a2ee404b85b9034e00dc04a8c9300ce322c02d8c830e4e00e42e185bf007a31fc259853f16e21ce45ba403d88a6323a01cc09700ce005404a81a700722ee46498c8b171a00f402d84411905016e24689cc807b00e403380f48073069c28f8039012e019c0538b99007a16e45f8403d812a019c6648037007a016c654809f18ba144a053c095034e046c01e80a7086d046e04b803908b616e45fa40f5a066069a053c60b014d03ce24f8040814f127c24d8a3c812f4b7c033c067012e029c5f18593006d029e0d38097063231d404b8067034e0c6c1898c0518d2500c04ec5fb24f5025e04b845d08b62e7204bc03703c2019e00a82ab1771016e236881115ad00e600a82aa806f069c01c85230e8a00541da8039006e069c284928d065100e601b8015076a069c01c86d7009a016c19484e91052204c99485330e8a0c6433c80670386133404b92e50719016e01b8015076a00e43e586d68073069c00a83b500720ee418d8745060a0c5c2f7922f0cf100e637a8015076a012c10d8037034e02541c786050b7e00e43a2805b0652029c0dd81b103860a0c33c8729060e17bc0998029118a02741c684cd091223a2053c21b01e612241c6809f1712041408580af025a228a02dc04b0b7e13a46e4838d0632027c9148678807300541da804b006e02540df85b903ba042c1324037834e02541c78605002a0ed42f984a7006e1b5c24f8c11147a0ca441e884123de))))) (q (q (q (ReplayFast.packedGroup 6 0x74c27c834301a5074e1e981d32961065629e85b70395062e68a9100826704349854105815e020497780c9251647343818104825f04ac81888dc825701041954105a0621c2400c4023815e01fc04093f126de240433892ef004610b473094f122020bdc9b783d10e7a24f471c84c126b619aa011d3f10ce2008c0829268804702bc04093f10ce24bbc0648023020b1cf496f40c9841e4ff41324023a7e224043388e7f00460e04064936f10a90326057807f05ee020415b820f06d20ce438f8109020a1a74197402385ee41cc7c0820f27e219c4977890126de02bc1bd85812576008c0a683d105da2152011d3f10ce24bbc0a68f3d05ee2404057807f010204bc38b818b0e7a03240ca893d1146160c099893b0256008c5e584bb1ef612040eb41db93861594168403b80c200ec4c087032816176c4658fa71816016c31641b78c6a2c220d5c1ab036e07da0e7c1831c6106b653d814d054105de526807713b905b624e806e82b301ac8da4157862a0c5c369410f840e236a080d40b0bb630ca07dc7a5070d03ae00d8e7f0c22022411993250b92078c0f380eb256a19ac86e84be81d7031c308842323d6004433182a90cd5033e38180cf0d0a1ab496593f1003603ac85b934b29da377415d86490c9622b445082c320e6089a067d2cb27e2006c0d78c7c8143033c08092d92691019e30481f8807700ec00c8067042e03ea033c0671e7a006468a80a106363e3c7c584911be103ee68a831b1f12113c7c640a18076006468a804106363d6a043cd1500db011c1cd406780da019a01dc0a11b123cf4893803b00da41840208f0700cf043421e403b8032021c89380a11b12043c01d81e11c8100ee68a8f91224a180c01d94bf0f6e1efc3dd91ef0f0e216c07d8b8f00cd043e12c886f001103ee22791248143119c8924087a24a3cf42338d8880cf445c10b910e803303ec775810f00323b8c0438edd1dd202846eb87cb00cd03ee07d8cfd08ce3ba2043c0871dd603ec0ab4087810e055e22e8cfc810f021c6eb80191dc6078408740878946021a08ec3a50549043e758811d1a2a043c6eb8ee71dba1284020411d821e375c7738e8b1d623ba4138811d1dba12841f4411d9d62043c6eb8ee702ae043c6eb8eb11dd23b9c020848f023a3b820abc0371dd5047607d8cfd00323b8c10b8250821f043c76e8ee700323b8c08e8eb10082121c77083931dbe03ec2238cfc823b3b9c0878edd1dd6127c043410f9dce043c77093d71dd61234043410f80323b8c10b8edf089e3ba200ccee909920062033ceeb00ce33f49bc81e10a71019e36984531dbe4e3474580670f6e4892033d38d1d16084c10b8ee10c7e4ca42818ee50d66102c02685fd104a212430e8e9f1c0608dc2a084ed023a019a07dcf3d1dba3ba407d84571dc503ee9b78ee901f64fc4758804100063cf476e828b088a018476f861b1dc2122c5118dd681f73ac40208f3d1dba39fc32e8dd709163b8431b84451dbd028677480870922128c24e8ee11dba3b8c10b844f1dbd021e0208eb0803311847714015829a1b4a001c0a100060064057836106ee2a140438a8705c627d40ab834d002a1a4c1eb821124e617241d9858f01f62a4c9cf87f30fde1fac44683310e961b442388a991c6e4fe207dc5ad26420f62043c0a1000600644fa80150d26475447e81fb0272084493985c907660f2c54c876b010e2a4c2d48a8f029a033636686d2810f2a642c781790e1638dc1c8400381420f5c94592730006021c06680fb1d9103360018015019a0b544b840fba5e203744958382810f0c8c00a4003a21a48ec00a86930142000c6d080cd251602bc004927304220f5c1ce83850466021c19d83350c024bc4484807b1ccd021e9398211119e093a001d10d0006005406682d501421a4c74e893312ed000e00a80cd05921a4c05083ed01f6021c001912a810f03340578dbb298e1b4c09c808681f7140c09e86d3106a0282066c0a124e62a5c0668a9913ea03ec54786c7027a496c36940fb815e033454c801501421a4c087856d151a368402081db01f5043e4fa80cd1532005454b876f014249cc1d98693131a080491d88fd264a16a40208e3701ea0afc54940fbaa0e2a4a066c0a1152e084467b4015814249cc1d9928b069a084400a8a9513ea4fc44c687c50b9a1724264858f008223fc0b78087a47623f200ac0a107ae006400a8087165e03341e583c9166223f407d8a1b1aca2ca42ae9239209a2c9207dd28b0141033693980a0810f028400c83d7251649cc1c183cb0199005600a88fd010e02841eb927d00320e0c97780cd8ade1aa2043c0a1002a23f400c95291435005600a80cd010d036e0588040819b028400c8f73099208440ce94010b9244342d480410b6a08d4163887e810f286c00a89b7014201d492f89b71f7602841eb80cd23d20b04949928b24e624ac3118b1301a2021a066c0a1019a021e574817724e60ecc26489b703fa010405880fb0f1a1e8ca9393f6802b064c050801927e208340578a1b2516005408981cf01b636840048041070a01ec129864d1cfe371200ac0af27e202849398a1b015a49ec00a81ad0272021a00ac0a124e60ecc9f88a1b03f62ba40bb83df041a064c1eb88791c7203342c7801502ae056456f8b250dd211c41ec40a1814202bc087820f1b59043e050903704aa) (ReplayFast.packedGroup 6 0x164c23d80410a6620e2089c3c713560d8c7fb88010f521aac4da86f10ab626ca06dcd4112161c941ed88fd01da01dc98a93a101b6338a07bd3f1137201dc08988fd078e04e4a75804101ee2c5407a85a101a217da089c725000621ec089947324fa0dd493983c915c20bb457582e32476026c00041138226410c50e411387ae21ec32b82e129d64fc42b2813f141e25c450f95150d920f0c10283dd0e0a1c2c94e8a1881c3009c00183d707021f5c12081d50dd2038415e82330ca6047206ecd451435009e001801f019600b497794f1003e000c1eb8ec9048a090c978802705060a4c06e91cf1a2a086422c843b096601040cc80b681bb007c1eb8ec9015a0d2c00140ad8dfa08da016c10f022e000c1eb80270702007c08b802d07ae000c0138bfb1d920914121926118163dfc10c402d822e0f5c7648003004e0a0c9f885e1024602b40b49073114607c401691cf22461e7c020402d80060f5c764824325e2037401385e1041a044c0168353129902b6056810f82164a2a056c11720de02b40878a1d0daa0f5c978829500063b24121823101ba009c2f091cf0256145c8ed412b941e287c47e8f1b05ba3fdc3fe88010ff21fac3d487ef02b60ccc1ca8a1703b228340d1859f0b32285414d8a188247045c50e8a1f021e0f5c978829d1ea1045e001801f01961c0a089c23f0ec2228c089410f803e0f5c0018027021e2b8438180cb0005043e1eb8003004e1594505402f967e119c017410b80b6540c68a94670bf6000a073c65b0ed61b2408588830d421d3c073410b8d921d543a8887d19dd039e938872e81c7010424b405b841a016c1ff8377000e4f840a289f5000602bc1958f3f0f8e3c5447e839d02721014747405ba7e2007c02d82591b42000c7b4827307060cd406cc6c3060a249a04dd01d2979016e04d93f1000636844fa814501cd00a6014801f26f2419c91d89048053007c02d94d700523cf406c86af128a038c265804081c7016ca6b868e81b300a402380d920d6478496880e281b33cf4014887b09c501769398af880b71c0c68a937901b214cc298862d00ba016a06ccd1506110176014831d054500a6a0585dd01b200a408587df021a288ca13920900ba53fc23f410b815e042c68a80d91e7a043c1848285003e18f49c99325126d043e00f940b0bba011c04290672412017423f93731209042e06c937928161774023801f010a482402e85a908fd0406020906a81b300a425c80d881c7113c83240d987ae2e82014c02907ae034c230906a805303644f980470042502c2ee80e300c6040401486750d2a037c193810b056a4902071c0212416419c07140d99a2a4de42e3853306121a1c92f80af050a4f949c9869510ae036205cc60901710416001906a81b341ac069844b20c90176031805c81a7426c0698ebb01b20c6c7b240d99a2a390a069c0d311e6390a069ce43131617c484b909b0dde4264721810501b23d9408785310a66424c84a86b3268221dc3e094bf089e387c84080d31ab2018c117922f039a1a52087c1431c85041612c80af1a41036672180d92126142484d40d981b235642818fc881b3425c7b282772136146c2849095212604948458dc11eca425c301928d0e6e387c242819303f1034e23390968193140c6e192a7074d0306381866c81574c7422a84612205008e818814d0031007e01180af041e007ca81810501564de4060837b0b0249d496e81090b921fa413493e5029a04bc332857f0cd62152060d10d0157041400f9503041e008c057808127e202ac820927306ea0ecc06491cd01a616a4087808325ba03040848269022e23f406c88fd1fce04e434f901b0da5045e057801f01560dd408792dd0212083c04180c104d2020408280c92a0604aa087c0ab015e410431640d3a64a02ae10792bb020a083c96e8109075a043400f907300461e741ed82a111fa043c069863d12c2010409c80aa821f041496e83db11fa083c08483ad0f3a0a8426f85a9021d041609992ef003e083c057807f01024f94115810504da4de401c85bb022e236409181650f020b9c445937920e60722091c01f07024de41369503015e01fca7687e310be0d7a08bc03925de4104494837515b6222c8a4812d07ae0bfa082c5b725bd007e00f811727ca19940578105004602040918149026216dc47f4123815e04140408123029348ec20f41238082045c00f93e50cca04140c9928b015e008c12c807f02462b047a494968247010482c8e1520be019c7ad8e5d2971045e0998105803e02bc04093cf251604141ed879d015e0204107801f02460a8408b88fc82474cb41328149024607b406e829e822f04d400f93e50cca4a2c08283db0f3a008c09c8a11015720e43cf8d151f39007e082928b015e10b4107807f010249d49f280ab0f3a0f6c47e801f03d607b40c683e50542043e09c80d9a7e2286c50884f51425034e1ed879d021e0a8200fc0ab24ea4a2c08283db0f3a4f94057842d0102007c06c890514fa045c150903101a6043e0cd83d725e20a62069c03d0b5228e46598478803f007c9fe928b020a02ac1ed879d24ea4f9410780af010207dc2f5818b147102ae93a93e5020a4a2c057842d041e008c03f808111664c2c08484bb032a0f4c91d826d26f2043c01c80d3015629f42c689a70bd61e1494391cf03a202dc27d40d3807a)) (q (ReplayFast.packedGroup 6 0x5069eb80af0006519a088c14d12a20062086c1b71515026e00680631a09005604d801481ff0b3c07f410b937a156c4b94109804a020c9f8808b0e62029c10894011cf60262041c025264a4a2c1bb923b04124b1c1e4869901064fc404587c50207000c67c8d4d060e358a041c083064103be040806a81070bac041846281db17b417482a681c3419c9d086071209020634b800a80df2bec2a883ef00dd01fe85691bb01de46ec085810d015e0444084808100fe03b40708fcd02063a148dd88050f7e1e1c3db882508b6461410b91a5128e123c8f0854726f246e42ef85410a0614b48d99201282609a4000410da376116c22791850d2a4652081d1bb0206288c031810b889e4652081d1bb021a03be23091ac81c346ec22d8d15230903163048266817706ac485406f8cf6240a02ec06f1d01009650d917d1436009491d80ba804b23f40fd80251662017457c810301760314005933910021fdc42385990d6e4c0c2488b0680bb009459888fd251601741bb8b2f0d92359459495070029017694580e100ba2cba070c025166223f42b18d65163a03163788b2880bb0dec0038a94804b23f40fd800b004a24cc8e68af929e626dc1b1812f07e2132403b8801030a1e449c8402591fa04e40fd800b163a05340628adf06a2008c02e81ad01c22be41c083d107e2009436e871710022ca49978233104216ac0c7891b099212d433b92df08d22c4c97489b681c3042c070405d876604bc02e40c5963a03141d9812f15f20ff41bb8b2f0d960052062c14d11fa04e4062810f01c3002c4db80c70392374a062c1ad02ca1ba40a68b1d11fa04e40058af907a20d8c38b802504662ca42d5818f12364fac06289b7160e031c0e481671bc1031610782af08f9002e1eb800300160314077837514362be40a08b250dd2073409781d30466038438b885707a247340d64141943603142ae8b2e81df4a2c0778857032a0314a1240ef818a2cbc0058003061a0582062c0030016286c1bc86df20820f5c9c18857018a45f2005c1d325de002c9398af901de286c0978473035903be005927307020742005c1d325de23f40e88adf0006002c57c90410796286c5978ae901de042c4db400b8766074c97788fd03a20d341eb83ed03fe0f4438b82330016163c2da85ab163a2ca40a081a10f421e8c41987fb07e637ac3a48b2f09ce1b74592400b83a60fb40e8838107ae08cc36d86d90e7e17242e392df011a079c005885683a72cc40168a1a83a3286c2ad8b250aca1bf459741cd94364bbc0168b30839303d45834149a4024e6c2a28c4d245610d444f8e72828f18c40a38311029106ee5c58b08836b2c74590865b160106be35f8053005d03fe4f28aca81fb15c40da80fd01fe297c2ca81af14b903fe0da80fd0b42165c07f8abc836b03f42088a590b422ae207fc0ff035f27842b4855b037503fe07e85a1140e15a42ad81b481fb4b842c793250b1e07242ce859701fe06bc4cc80b109ae2a8455b89ff00ee0d8c07e41af8b1e07242ce859701fe2a4c0e694f30de2280400d84e3035e156454b41cd8392163c2ce859701fe2a4ca79801b09c643840d7c83b25761bec0f186db011a11da07fca9301fe2a8437889fb0ab62a8a07fca9301fe266405884d72642171c4ff81e303ce137403b92e3156a11a433280d122221e2c40d934925ae2b2a07fc1ff15261bc40d7896f1402135c05893210b8e078c0f384dd25c627f4234866501a2109c25688230f2603fc96b82ca835f2a4c38a932103c6298c87081af0df507260e48a970aca27820e4c9e10ab653b452d41bb94b61bc452e41b5957a1bc455d41af8db606ea0d4c1b5037e17220d3c00706f901ce03988ec807f0ecc9dc8e30806700cc01f8d1283471d1c2de88f11615066e0d391c481bb065406e4199878e1aaa033c49100cd04fe09f8195804e1f82041d3f1010503e605780f8831b0874124418b809a339a0c2c3630c31056e32583ae82930bec1898e88828f1b4c00082f90c61051607a89b8828740b435141338006357a098d46711f2125a095c8fd029a04aa097c3c111f904b609792dd0e06345409682a300764a2c560412f825e3454204812c825f34540208366825b1c0c0208b5d05261124558412b83520062091cd6d0df504761e992ef07a1014e259805281e3148400c40d586260c4474b404f93e20d8c53940498c361afa009c003009e010c14980cb0092010c02780030526004c389868a8027010c001804f051a03540a3804907ae0144009800f06da1fa40d786fb10ae189c08e85b529e60ac449c40d584b60532024c043009e000c1498003009e010c006837500920a3443d9273033a3922024c00306ea0f5c027804300a2012400780f124e61e64992921f0d3216a402085d901aa1ed459f845d060a0d12078c00306f603c41089273264a420c1eb8003009e010c0288049001e003490f8699257643e402086c901aa15f40c2411da3d2079c3d841178c760f6a089c6850d021a0c7cf861e81ef01046a7402b8056171a06dc22d16ae13444e540838d0a1a0c8224015a0620052016c0830e4a44342b280f7005a4a2c939925f264a0d3408583b3247613242c789b911fa1e6c020402d965e42f457d802d1a95020e12d88fd02720f1c001872520820f6c1508d41029a036c08993f125ba1d0c96f80830ce2) (q (ReplayFast.packedGroup 6 0x33c0879153004e16e4725906b020a00dc8a64105804e16e472583cf275244ca067c105019e04da087c0cf13164f6206fc0df2265033e01480ce820f44cc05680f981f200a4557914681f306048a340df89460402013c02720d5033e9ec8aaf1472451c01787c8815b10548358041019a127c056914c819b454c065c02b018b00bc1dd40ad83c24f6204fcf61089e3da2036c069013e34549f8806c813f00ac354907707ae525a034c02b0d5d0156140805480b7016c22d8e7480b739d472a8467089e33ac7318695004e034a01ac671005700ac26e805b006a4fc40108f3d206a01a4945870f11ca0b8401a94970082008481a93f11a460fbc57f8a3880d33cf401a949700824fc472c8f3d006a008481a870f25b6239409080f50dee1c0c4dc405b806a00841a58068806b4fc401082470042016c6f48683006a10ac37480ad17da027a01ac237006902b6010805b243a37a202dc05b27e2006c01a8629046e0c74a1788910d0603a432584f104c64a8c325802128e619cc18584d31901016e062805b29d60c7202dc0ad00b6184ca3c803480b7032c010805b0525032e01080cb018a033411b8290819b30cc70481608197031435380cb098a027a01ac0210069032e37293f10036175c131864b00421ba44488e60818b02bc03440ad80420a2a04fc31f04c502760108958811b027c056406f8c1a0312013c027005e023400f802f019601bc001809d063a037c1eb84c325ca367a04ec291013a0a32037c01f021e04fc9f8802507ae00bc905801d1b5621a49eb84cf0d3601bc0b58f22819700bc00f93570d1a043c9f880250006081c97780410a220dbc08c80cf0252196c18e844c80af015c6d385231a0102f601792dc816b05043a040a98352309204cc1cf0f3901ce02986be80d300841b0402f803e137c03980bd019604f401780b5028603e468a8361013238ec9cd8acf00d2095c2ed85e5083a02a4378852d285a041a034c00d00d2413c20f40b5819603e4065802f0dfa04f4039810f09be007c1b086bf063a37a41478223035e473c066402f827a032c03984df003e05240a583610d7e0c7405a828f044600ba0a5c0cb01f1052668a80cb003e25620a1cd150196137c18e81c2827b032c19240f9a7e203e433841158c5e18cc54b4109952e159481540f981824b7a065c01f019603e2083c107091e129439d8db8820f0e640ac849108ce36d207cc10f0a6d03be59f846700d6400205ec073041e007c687407380e6000c00f80bd092d02fe32d8142817b137c18e800901de00840398107041e043c9f880f925de02fc05e8e370bd606e49dd884b20d903e626f801f277e10ec2ed857481df01cc00f836080e7007c0398f7f020e083c26f829105260c7402580f912d24fc4a1180ef28cd03e6039801f1efe009ca3340ef808203bc12540eb87920ea2037c06f0fe214cc2e340db85262a5a056c1a9262901be06980f911fa036c8b8802121fa45bc05680eb004a0424013811505ba18bc03741158212036c8b8802129e1042607580ad01a6036c8b8802121fa45bc37b928b217903ae7b980d2815b036c8b880eb003a008405640f981b645c401082e121f903ae069800301b645c40108e6081b7195c069916f0d5e0202067d3f1004e0b62066c14b18e619247bb8f3325be31cc249814b1cb212cc81a40c980420a4a05dc13d0199026e02b91730a463c12048c1a92465013e0e3836b009d022e286888716f9019603280ba811338b41f8405b9a2a367a010c25b00424fc400d80890cd2199c02d8091261e1904353808b1bba0e040a4911c811715cc044c05b01160dd401093f10036067463e809b0c22345479e91f50112383c146409b80b6022c939802101361a9c63e8211033a53ac9f8837500360324067861323ba022400684050d7d033e14682570ba6019403480bb0aad032602d8c7d06ea00849f88287211e419ca68894306bd022e01080c90116008402d8d1512ba3cf48fa8647051a003488a80cf0701032602d80c91a2a257479e831f067a0a32064c021011731f4a75879d07b6022a04dc0210c82184401086730cfe1ab2046c01f0229022e51c94d127b10086338808d29e60234010867101361554977808b0c2215cc309814d0192222c59c83588193532c347408d811a008204dc0210ce21cf404685c680430084045c05b00e7007c06540218cde19c49778fab011649cc01084e302b61c7c0bf92c110ae412c20987b300e5008633786490ce2022c97780c7004239fc044922d256a4c3c04d80d309024fbc06d409b811649cc7d593630c89022e338873d0b8e19c439e92df0ce215cc33786490e7a4bbc7d58901018e138c1e892c125f6215c045930f019210c4580408b8cde1924338873d0ae64bbc1e892fb1f560b6c91689010bc6022ca7680eb0479022e1e8831f0c92016c1c090dd0dd20cf4282866b0a0207b42e7809b0b95016e07c805b126614da02dc05b0006022c987946681f319c429b925f02ce000c29b819d0d26016c00d86a709ba49cc00481090706153c992808d04c60f9c86e904d02ba03e20b3c537033a0ab418f802b0d4e49cc262826282cb069c1c1416180c6172a0a0c17f0e2e1e7202dc141015e4fc408a81612612016c17b84c9069a195c7c08009004a000c4fa8a8904ea2a0a0b0c0af201a39fc837820f0b11) (ReplayFast.packedGroup 6 0x441481a84e10516186c18e90fb0956001410f80b6800b18fc13880051759023e00e805a8077345402d803b017a023c06680db08c2444a06dc08f039e11840b6812c819b120c09640bda236113c07991088077016c01d82a2811f023c02d409b86360062047cf3d224603cc3c1405b811e345c02d8d151af5023e11184491b0a088c6c487030dde036a02dc05b00c2361a02dc05b0152023a02dc41500b5023e20a805b082a023c02580f70912063c6bf408f9a2e35ec00c808f1b06149c2248dee811f35ec07b8489092a35fc0398d8080b7195c67080f680470f6c06683d280370d8c1f681930036016c011401b83260fb403080df06c607fc047801b0e05023e09c8193025e163c2d4808f02f206841ab87a302821fec3f683f1028e0092047cb2d02160554582401b8326008402d80df07b6077c09c812f035a0d342e481e7011e0fc440087a90036026c05e81a08037064c010805b01be0f6c0ef85c903ce023c6a08ea712160f6c01081a3119601449a5801a8137064c1ed809a817b16642cb8b0a813700842de8b2c811f064c6a083db0042000c1eb814703a607a40df80bd05821e6401281d10b0a0a042b582d70b32042a02dc193004205340ef83db0c76163c02d814700fa05aa02dc193025e06dc03e808e80174bbc38180210016037c977814d00b628ac20f86fb001a00446b682a92a5d016e977814d02d203e450881db09ae016c04d80b113d503e6977814d00421ce450a851d11161714a7681c28167222c37694430a52062448d400b82d24bbc00581db00c2058c07c811700ee009426d80d300c21c9403185b509560534533818b02ba4de40598c5d0231062e66b8561011d002e07c800b05ae05a408e8717034e1b7489e416980c23b3a0b1d2ef11f9051e015887a822300aca6c410980fe373a065c02b29410326023818a8183078c73640bd8352000a04ec1690221018605e802100c200749458d1528ce00ac0c14061813a008403080c0817b018401080bd003a030617a80e1028d02f604e80bd0c2600ac55340bd804200ac01a806303ad018601a802100c202f45f092ef105a030436092011a2a058c88e40c18042018400e80bd0c260d849b680c1001a00442e482f103ca10fc010831f1e9606341a440bd80c2184c4b680610c2600ac2f6866e80c3042406482ef0d7600ac010928b0dfe01840f68009152e07345ae40618212032417780210d761bfc91a895900424a2c8e7802b00c20754065850b0a760d9c01280bd05ae1942064c021111e067406441d78182171a084c021111e0084149810900c20cfc1a0802117c202bc065928b1e960d9c01581d6821300842158be105460a3c12e810883df40145934145828a2c220f6c28b003a0a420f5c02b259507a60099326805f009c233802e83c700bc13e80268123049c04841e1a5de031a0edd50f018d07660359264817b02f44bc408d817a02320ebc0bd137d075605e8fa6822302f408840e1817a03820e9c0bd126d051605e814483a302f488541cf817a0f8a0e6c0bd03b5072605e8efe82ef02f40bb41c7817a0efa0e1c0bd097906fe05e8644802f02f400b41b9817a07ca0dbc0bd042906be05e8730835b02f40f740c3817a030a0b8c0bd02e1023e05e808e835302f43eb41a7817a428206bc0bd01ad006e00d894a833b02f48334197817a403a0cac0bd0789063e05e9504830b02f44a84183817a215a0c0c0bd0f8905fe05e901682d702f4a654169817a10ca0b3c01b15ed058605e940282bb02f4904415b817a4502063c0bd018d056605e898c82a702f44cd414b817a260a0a4c0bd1325050e05e89b0828302f44dd413f817a25c209ec0bd135504de05e89b8826302f44d24129817a2662090c0bd13a9042e05e89b4810f02f44d14085817a25d2031c0bd09c5017e05e899c803702f400d4033806607a200fc01f02a50116370844308b63c4200ec01d003e527c022808500c6021ca4b401d808a007c042806300be345400e405f803e527c03681692756007ca4f806d008a0214031805f0242539c945810a8243007ca4f806d251626fa08ccdd31d823b0c75c8e4723cd043e01586a8820f41fc22d90aa81e7007c34a40cb803e4e82017c0c51b1600bc6cb80211a2a18446bc8d1908420c3c150402f804e17f40628d8b005e338c0878d510d2e032c68c88050f76216c13081068197031468a8d8a818b10549ec402f821e03146c980cb1a3200bc06381bf1b320c6c15040c5818a365c6a8810f01e6362c020848d020f363c10b8d8c81e7354406280f31b2d031606580210056031401382931b41032e08780cb020e04646c78489271a362a08cc04b021e00bca8240cb8196365a062c10f014e03146cb802701023542087c1811b21041e0208d50820300ac08086a90d0621eca6c8105a6f204c2080c02b069e4a2c1fc86a929421cfc43d93ed00d208a4a2a840d0df64aec7d840f980563b3206fc5b50c75033e01593ec819b060c2a140ad8d6a28541a88b3c804f02b4879802122a6009c06f80ad21e600848a980cd0052365407c82171111009e0138e4b019e0f8c0838e4a819f02b4879802122a603360358100815b04040668105226603e425180ad1c950336082913301f204040668e4b019e122c8a180531471033e06782a1032e1752082cd15019e0a841878f9a819f)))) (q (q (ReplayFast.packedGroup 6 0x4a2c04e804f00e6019c3b982d7078233c41fa40678112019c287405b80b6022e05180a50e06163c04492ef0072061448b808b145e0ff40b080f503dd022e04a89170c5e061426483ed02b60b5c2b280b70fda0f842af88010eaa27ac3d68319011502de2af850e8143029438185ab01124bbc01c88fd160204ac0bf86d315820f2c05040a580c24c94977863a814753cc47f40a18d960bec5b487f51681019e2b08a3280b7006437986d2803b007471540398b6a15ea018d2ef0112053200bd23b25de005c0188a4500ee0482018d2ef0185005e06580cd002e016c2b0923b01424bbc1b18b4a802f02dc06680a304b248ec010803b28ce02dc0c9801714564ca46898cdd0c1200c403380a51aae34fc2c887f10071033691d80b726f206742e880828197032c0ce80b725de48ec52285d126f24522065d2ef2476291405b8a11002e105c6a940a3911e48ec05b92ef004200ec05180c38ac2287a050c0b725de4a2c010803b000e48ec05b928b004200ec93992ef01460284365925b00f502f600b88f0816f4bbc05b928b143e000c1bd8b332476158c59040b7a5de025a05ac0ff030902ae08a8024814f16440d8400b80160722051c00b0369028600581ba8103002c04040258016009204cc00b01b9025e00581d0812b002c5204093801605da042c00b0305018e005816a809b002c031403d8016293a00bc07d010a013401e8017012634546f64093809a389c2338cdd0636024a01ec04d002e119c04a849d01a612440428097007a0c6c0498d57042e3552049d40b1302024a01ecd63211200f48484097809a113c00b4095893a034c248804d002e34542278f63042e3d8200bcd151c463da40b680d3002e52fc3db8825010a05440358125213e42ac18d85091d825204028853326e24142042c04d010a388424c80d3091a387410b8238810b195c042408f863601ea026c04d083e48ec06340858076129424e908d2146034c10b8e288093012447e83c7010a1a3c046c01b029902160059273016a0742024c00b010a01241e192ef24e6082c9b98183013238c40e281cb126a004c2db808d0bb24dc40c8871d01d22b32042c00b25de021493981d0810b00ec347801b011e3db4042803e811f4bbc18b819b1bda4dc402890471ebd0126347803b00921ca401f801b010b049c0a785d100a20ef200dc0890036000c020808524e64a2c1bd83b3069a023c0058025012e18bc26a80e6811f002c01281bb1666287409b876b04024c9491d85a911fa051415f8b2a810b006c044804a8037002c04480610076023c0468025012a06ec91d80c707b6021447e801b1422196c07a8140812b022404a85651421025600580610076009432d8094811f002c0448061007649cc945800703b606ec0478b0b02824c942db80f52191023e005808900c200ec94580070376009432d86c900f604d491d932511fa16a40bf87ab160902360058fe0800f002c1bb837b000e38da044d2ef0b6a0184992863a810b389c70b831906020c5c6e98e13105a37b2041c3d5003a519a03ec061007501ee0838d152156119c2278d6301e610ba039c00b1c99012e00581d1005a037201fc2230336104c000c2fd000100ee01d8d6108ce42a201dd0a9007603cc21c403ba0fa116c854402b82be03547e6400b8096002c001803f007600ac0c08d611aae33746af849114220434a7682e4807f53ac01f4069829201ec042403f80160aac005869300fa494401f8209021e044c30f8009014627d40418a9703ee0e0c2ae9518807f01a426480cb00fa4bbc005802b0cca000c1a684690d2601cc33b86850226002401f817115062a34544832901ae0224257407d8016043c089861f1a82002447e800b000600ec0d788eb13e901ce00580fa80db03c4002403b8076012e00580ae80933dac7ae87291ed900ee01d81db014e49cc005838680770d84005c03b001600ac024932910f6519a024c147001601a400f821f02ba525c96d94fa8077002c06392db0b6e031c005c1eb021e1a04a758147052e051ca75800b0076050458b808d143d00eea75810f02220412005cd150076002c09f804b027a0dec024404b80e601262b2813680171c94a75800b00d2345406b803b069a051c087867709920124047832900da01f4507804b03660fdc229902880fb0d3406b806d065201dc2ad80a103662bd456686f100fa2bca036caf1142601dc036408fa9d6345401d814706f60dd4047808d0aca2c52047ca11143a282c364817b1c4e28348ea80f4811b01a4a75800b01ae051c264804902761e2c40d844f0cf9002e0a3806929d61324005808d1a2a00ec1a68ac9026228240688077036640e4562408d828e043c34094eb052d002e0a3810f0d0253ac14b814700d253ac2648d1500760d34564813114122b54068813b25de0404005878f11fa2b1456987ff030d01ce00d88fd247615840a1406d836605d458b800b1629012e3b68a1e8093012468a804b011e0a3403480e31c06043a025c08f009201a4036806b042e051c24b4049811e1b3c034808f00da00ac0358049009601cc842404b80d2076c046804b01861afa024c06d00d601a404780490519023e067806d021e53ac3408f2d028e0a5c023936102ba187c0b3806b153501b60158147215100ee0368292800b00ec02d808f20aa02ac7c3910300c2) (ReplayFast.packedGroup 6 0x6e009832c803300640108013007e000404090b9060a455a00cc0190036001400c8021010208ea00dc00528cd006600c891100a5006612c802103b600141118dd1260a1eec42d801300321a7c19586d30d2e0c146ea805901721b243304015802600141ad400180260c5c00040138026001411180570046004e00992730026088c00282931972046c14683f905720f2c1e4801b0029004e009805d00b60df2011c05b0069004e0118013012200140ab802e8027004c11180050526008401180250092009c0148051008d00a634786971f39008e01481db004500a60098223000a0a4c146833500a2049c13d803302fa0772011c223000a0a4c1468335004209646e8804f0f6e20ac08e8029071200c404c800d0046025c05d8062806300ec0478ea92836374a014c3971039004e01480050446004c06083171261004e01c80450042010c014800504463ef4146824300624e7405489350092254c00985148087010c022802900ca049c862805f0099019602180030052001472883151631017e0028691007101360028223295e00e2021c045000a088c14689570d7d00c6002822302ae031427e4029805200c402181c100a500c60148031273a0e5c91a80610086064c0de81c101d614d42078063015a05ca01ac165007100ce8e985e7273a095c9238064806300a40308223006a0cd40188005000600ec0218193037a070401c80bd1ffa2594232825f00661c9c40588410b4d010e0468028806b0174018c029000a088c01892ef006a2114896824105120cdc0d58cfb01ca24b415e4035800a00a401881bd23b20704977819304b20184111804306ea183c11287bd10c601340428cfb1ffa02f47b3858708d600d480981f51c3100c6014804306ea00c41ed405b866a016a02ec0050446015e2248038808b00141b0804384460014149402983b6010c01480210106000c12c845d000a088c02b804504363362021c04308ce047a021c0051a020c6c6d34029844600a412c800306cd00a61118005052600e2002c029038e010c002822305ea00fc0108049004e020403f83052171010e0148043008f006c9b84029800a055c014805f08b6009a015d0bf2155007e02c804080330c6c1814005800a011c00d841e801700b40084005800a038411190de800b03840ce862b00720014005837512860f5c041400b81c2001400c819d055241cc0ae838100160cdc1cb892f05e2179c076939329a2154c29d911c803303840029073033a18ac01c858106f60bac1cb800b8016020a002c15f00c2088c3158071003200ac002831b0442448402e8071000a128c00f8e4080bf088c272405d8c5601c4002806d0b0d016e00480398006056401c8007015e27d403b805a807327d401c82030006017402f923b00d201ac033826a80d700e41e18069802e017e02e800313ea00e4101800d004a30a497a880100d2297c02f8ab280d300e44fa8203000601746148a8b00cf009407e84d9017d017e01280fd09b21eb202ec9f500ba48ec2b0812880bb27d401c800d010e06540a580250406000c97a88010f5206642b0805f02521bc42ad815280b702ac6af4053a64a008496d8116809f01bc112404d810a00ea022c1091a160c6c693403d8282287c03a8a98807300f401c807900d100f601280390c6602bc0994039807227ec2ad856115461bc45504039954a00e4550856113f500e60a48025153e27ec100800d24762aa452a81970ed6196ca6082be805700ac7c7809b224d00d636486c5268100465088025002200d45078007143900d601c813f05ae01f2008c00d007200d4008813f11fa1df450f40398cb6003450f4035941e4c9401a800d0ede04fc00880f50b5249cc47e8a1f14320ecc0fe82be806b003450f8a15001a00d409f801101ea031c3638e848023003401a8a1f0cb600ec0068a1f027e0b3c04c800324e6162c5048845079228747a88a0a801f064c006800f029a004403b8a1527960b4a008c193001e0534003800d122e1b4c03b89a91429003e99280390b52163c00784c9069a00f401287690d9202c41e3841b00220dcc0d281391431003e01c85a90b1e00f41e384c9000e01c405880450f4e2064049865b0952117c007404581624fdc0d281790272292201cc007001a00e403b8a50807316a4006803900ee292a01cc039007b01dc508403980e202c401c8139001a00f4317800f804249cc0ed800e807302c40bc85a90b1e1324006819f0f4e20644358077007a18bc45a8a2708ba12a4053806a80230f1c3d6865b11261cd2007c05d1ee9001e108924906f60084001800d000e00ea006c0a3014a17143d880a500c216ac04492ef03c2011401c804d26f210746b7841f0bba177c006800f002211fc27f804f01920762027c09500c2109409189170c5e05448d8404d81124bbc02280a50072028c02781e1009a16ac2e2805b28aa12dc27b805280b7025403080ef015e0a149c980b50819014e05180a501124bbc029888b03722392022c0a5014601840f0805b00ce2374029804480cf02942d58089083a35bc20f85dd0bbe003c008847f09fe3c5c6ef84911e55016e05180a50b5617140448b0100b64d84a7687e9038602cc9bc8d6f1a0e119c794405b81123ec2027c7030116006402780a107fa2b02027c08b0032028c05287030b1e022426492ef00b6)) (q (ReplayFast.packedGroup 3 0x1e0038014800b1b2400994c70009004e364807a8013000c00994c70006040c009805500110056000800d0095000600e801908b6119c000801501e6004a007c00f24bd0006000809e803300047b4401580023d7a009c0011a2500167b68001800200e400a8013000a088c13782711ccd005600a800100710056009800504460362000c00504460a4c00c80150002009a00ac019002a088c00280131cce117400990c3060a460a00ac1db0042006400a80131f69005600a89110032088c00990e90036007c18280371d05007e00d8013003e38ba00dc013005500560ed80210032006c1118013002a3fac22881510081) (q (ReplayFast.packedGroup 2 0x2c00180af0072002403a803d000a2872005c00f00160042007c019002a003400e801b002e287c47e932524be003c585858f099205ba008c01900c200940038013002a00ec1ba865b264a2c2456c801102f6158c5728b01079216a447e8d65160900761a6801880370ecc0094019a5160052009d2730029) (ReplayFast.packedGroup 0 0xd0006050409f802d0001000e00680070032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32473 : (runProg 6 (evenMask 217) (s32473,get4 s32473 0) p32473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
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
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h76 h86 h88 h90 h100 h102 h108 h112 h116 h122 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,Z7375,(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z4931 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6190,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2544 49),(R Z6918 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z179,Z3861,(R Z7532 u88 88),Z179⟩,⟨Z998,Z5182,Z998,Z998⟩,⟨Z1925,Z6538,Z1925,Z1925⟩,⟨(R u127 Z2837 127),(R Z7034 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z378,(R (R Z4272 u22 22) u86 86),Z7648,Z378⟩,⟨(R u26 Z1295 26),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2135,Z6738,Z2135,Z2135⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z7128,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4750 u76 76),(R Z7766 u116 116),(R u79 Z646 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5962,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2339,Z6822,Z2339,Z2339⟩,⟨Z3328,Z7225,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,Z7427,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4955 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6231 u122 122),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),(R Z6955 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R (R Z7556 u88 88) u122 122),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),Z5261,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1942,Z6595,Z1942,Z1942⟩,⟨Z2880,Z7058,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4308 u22 22) u86 86),(R Z7684 u122 122),(R u1 Z426 1)⟩,⟨(R u26 Z1311 26),(R (R Z5402 u22 22) u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u44 Z2151 44),Z6757,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3166 127),(R Z7155 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,Z4782,(R Z7815 u116 116),Z694⟩,⟨Z1483,(R Z6026 u122 122),Z1483,Z1483⟩,⟨Z2368,Z6842,Z2368,Z2368⟩,⟨Z3451,Z7248,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R Z7471 u116 116),(R u65 Z62 65)⟩,⟨Z948,(R Z5039 u76 76),Z948,Z948⟩,⟨(R u36 Z1819 36),(R Z6347 u122 122),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2707 49),(R Z6981 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4076 u76 76),Z7590,(R Z294 u86 86)⟩,⟨(R Z1180 u88 88),(R (R Z5314 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2024 u111 111),Z6667,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2958 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4593 u102 102),Z7708,(R u26 Z478 26)⟩,⟨Z1382,(R Z5678 u102 102),Z1382,Z1382⟩,⟨Z2189,Z6783,Z2189,Z2189⟩,⟨(R (R Z3225 u122 122) u128 128),Z7178,(R (R Z3225 u122 122) u128 128),(R (R Z3225 u122 122) u128 128)⟩⟩,⟨⟨Z716,Z4853,Z716,Z716⟩,⟨(R u26 Z1512 26),Z6079,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6868 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3496,(R Z7282 u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R (R Z7511 u88 88) u122 122),(R u65 Z117 65)⟩,⟨Z974,(R (R Z5073 u22 22) u86 86),Z974,Z974⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6438 u116 116),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2777 u22 22),Z7001,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z4160,Z7616,(R u79 Z340 79)⟩,⟨Z1235,(R (R Z5350 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u112 Z2076 112),Z6719,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u127 Z3056 127),Z7110,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4688,(R Z7740 u122 122),(R u79 Z555 79)⟩,⟨(R u26 Z1405 26),(R Z5801 u102 102),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6804 u88 88),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3257 127),(R Z7206 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4904 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6130,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6897,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3551,Z7330,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7395 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6199,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6929 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3866,(R (R Z7538 u88 88) u122 122),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1017 u88 88),(R (R Z5197 u22 22) u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1930,Z6547,Z1930,Z1930⟩,⟨(R u127 Z2847 127),Z7040,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z386,(R (R Z4284 u22 22) u86 86),Z7653,Z386⟩,⟨(R u26 Z1299 26),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 Z2139 44),(R Z6745 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3126 63),Z7133,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4761,Z7774,(R u79 Z657 79)⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,⟨(R Z2344 u111 111),(R Z6828 u122 122),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3380,Z7229,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,Z7437,(R u65 Z34 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4980 u76 76),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u36 Z1771 36),Z6250,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2636 113),Z6960,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3992,(R (R Z7564 u88 88) u116 116),(R u65 Z239 65)⟩,⟨Z1129,Z5267,Z1129,Z1129⟩,⟨Z1950,Z6615,Z1950,Z1950⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z7068 u88 88),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4340,Z7688,(R u65 Z441 65)⟩,⟨Z1355,(R (R Z5409 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2155,(R Z6763 u122 122),Z2155,Z2155⟩,⟨Z3195,(R Z7160 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z702,(R (R Z4787 u22 22) u86 86),(R Z7830 u116 116),Z702⟩,⟨Z1494,Z6034,Z1494,Z1494⟩,⟨(R u112 Z2375 112),Z6848,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3456,(R Z7256 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R Z7489 u88 88),(R u65 Z66 65)⟩,⟨Z952,(R Z5049 u76 76),Z952,Z952⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6363 u88 88),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2732 113),Z6986,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4092 u76 76),Z7599,(R (R Z298 u86 86) u102 102)⟩,⟨Z1189,(R (R Z5319 u22 22) u86 86),Z1189,Z1189⟩,⟨Z2030,Z6695,Z2030,Z2030⟩,⟨(R u26 Z2978 26),Z7096,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4612 u102 102),Z7716,(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,Z5736,Z1392,Z1392⟩,⟨Z2231,(R Z6790 u116 116),Z2231,Z2231⟩,⟨(R u63 Z3232 63),Z7186,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z720,(R Z4871 u102 102),Z720,Z720⟩,⟨Z1529,Z6095,Z1529,Z1529⟩,⟨(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R Z6880 u122 122),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128)⟩,⟨Z3505,(R Z7290 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R Z7518 u88 88),(R u65 Z128 65)⟩,⟨Z979,(R (R Z5082 u22 22) u86 86),Z979,Z979⟩,⟨Z1871,Z6455,Z1871,Z1871⟩,⟨Z2790,Z7009,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z4184,(R Z7627 u116 116),(R u79 Z346 79)⟩,⟨Z1274,(R (R Z5360 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2104,Z6723,Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R Z7115 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,Z4724,(R Z7745 u116 116),Z579⟩,⟨(R u26 Z1409 26),(R Z5809 u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2295,Z6808,Z2295,Z2295⟩,⟨(R u63 Z3265 63),(R (R Z7212 u88 88) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4912 u76 76) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6139,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z6901,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3574,Z7343,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z7400 u88 88),(R u65 Z21 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6210,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6943 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R (R Z7545 u88 88) u122 122),(R u1 Z195 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5202 u22 22) u86 86),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1934,Z6562,Z1934,Z1934⟩,⟨Z2855,Z7044,Z2855,Z2855⟩⟩,⟨⟨Z397,(R (R Z4292 u22 22) u86 86),Z7663,Z397⟩,⟨(R u26 Z1303 26),(R (R Z5392 u22 22) u86 86),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2143,Z6749,Z2143,Z2143⟩,⟨(R u127 Z3151 127),(R Z7142 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4771,(R Z7794 u116 116),Z669⟩,⟨Z1469,Z5995,Z1469,Z1469⟩,⟨Z2354,Z6832,Z2354,Z2354⟩,⟨Z3397,(R Z7237 u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,Z7445,(R u1 Z38 1)⟩,⟨Z917,(R Z5009 u76 76),Z917,Z917⟩,⟨Z1785,Z6286,Z1785,Z1785⟩,⟨Z2665,Z6969,Z2665,Z2665⟩⟩,⟨⟨Z262,Z4044,Z7568,Z262⟩,⟨Z1155,(R Z5283 u102 102),Z1155,Z1155⟩,⟨Z2002,(R Z6627 u122 122),Z2002,Z2002⟩,⟨Z2912,(R Z7083 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z4368,Z7693,(R u65 Z450 65)⟩,⟨Z1364,(R (R Z5416 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2171,Z6767,Z2171,Z2171⟩,⟨Z3200,(R Z7169 u122 122),Z3200,Z3200⟩⟩,⟨⟨Z706,(R (R Z4792 u22 22) u86 86),(R Z7840 u116 116),Z706⟩,⟨Z1499,(R Z6047 u88 88),Z1499,Z1499⟩,⟨Z2381,Z6854,Z2381,Z2381⟩,⟨Z3463,(R Z7264 u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R (R Z7498 u88 88) u116 116),(R u65 Z70 65)⟩,⟨Z965,(R Z5056 u76 76),Z965,Z965⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z6390 u88 88) u116 116),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2743 113),Z6992,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4104 u76 76),Z7605,(R u15 Z309 15)⟩,⟨Z1199,(R (R Z5324 u22 22) u86 86),Z1199,Z1199⟩,⟨(R u36 Z2037 36),(R (R Z6706 u116 116) u122 122),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3018,Z7100,Z3018,Z3018⟩⟩,⟨⟨(R Z510 u90 90),Z4644,(R Z7729 u122 122),(R Z510 u90 90)⟩,⟨(R u26 Z1397 26),(R Z5789 u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6795 u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3238 63),Z7191,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4881,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6103,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2510 49),Z6884,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3521,(R Z7309 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3832,(R Z7522 u88 88),Z141⟩,⟨Z983,Z5141,Z983,Z983⟩,⟨Z1894,(R Z6490 u122 122),Z1894,Z1894⟩,⟨(R (R Z2803 u86 86) u102 102),Z7014,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z359,Z4204,(R Z7632 u122 122),Z359⟩,⟨(R Z1286 u90 90),(R (R Z5365 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2109,(R Z6730 u122 122),Z2109,Z2109⟩,⟨Z3086,Z7119,Z3086,Z3086⟩⟩,⟨⟨Z618,(R (R (R Z4735 u22 22) u76 76) u86 86),Z7752,Z618⟩,⟨Z1413,Z5818,Z1413,Z1413⟩,⟨Z2317,Z6814,Z2317,Z2317⟩,⟨(R u63 Z3271 63),Z7216,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4919 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1627,Z6155,Z1627,Z1627⟩,⟨(R u113 Z2536 113),Z6905,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3591,(R Z7352 u122 122),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,Z7412,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1737,(R Z6222 u116 116),Z1737,Z1737⟩,⟨Z2594,(R Z6949 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R Z7550 u88 88),(R u65 Z221 65)⟩,⟨(R Z1048 u22 22),(R (R Z5207 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1938,Z6579,Z1938,Z1938⟩,⟨Z2874,(R Z7052 u122 122),Z2874,Z2874⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4302 u22 22) u86 86),Z7669,(R Z404 u88 88)⟩,⟨(R u26 Z1307 26),(R (R Z5397 u22 22) u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u44 Z2147 44),Z6753,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3162 127),(R Z7149 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,Z4777,Z7801,Z690⟩,⟨Z1479,Z6015,Z1479,Z1479⟩,⟨Z2358,(R Z6838 u122 122),Z2358,Z2358⟩,⟨Z3433,Z7244,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7454,(R u1 Z42 1)⟩,⟨Z939,(R (R Z5028 u76 76) u102 102),Z939,Z939⟩,⟨(R Z1813 u100 100),Z6311,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,Z6975,Z2700,Z2700⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4059 u22 22) u76 76) u86 86),Z7586,(R Z272 u22 22)⟩,⟨Z1174,Z5297,Z1174,Z1174⟩,⟨Z2009,Z6647,Z2009,Z2009⟩,⟨(R u113 Z2952 113),(R Z7087 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u26 Z471 26),Z4464,Z7697,(R u26 Z471 26)⟩,⟨Z1371,Z5496,Z1371,Z1371⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6776 u116 116),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3212,Z7173,Z3212,Z3212⟩⟩,⟨⟨Z711,(R (R Z4797 u22 22) u86 86),(R Z7851 u122 122),Z711⟩,⟨Z1504,Z6063,Z1504,Z1504⟩,⟨(R u112 Z2390 112),Z6861,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3489,(R Z7275 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R Z7504 u88 88),(R u1 Z92 1)⟩,⟨Z970,Z5066,Z970,Z970⟩,⟨(R u36 Z1831 36),Z6410,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2761,Z6997,Z2761,Z2761⟩⟩,⟨⟨(R u79 Z328 79),Z4124,Z7610,(R u79 Z328 79)⟩,⟨(R Z1203 u22 22),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2046,Z6714,Z2046,Z2046⟩,⟨(R u127 Z3045 127),(R Z7106 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4668,Z7733,(R u15 Z519 15)⟩,⟨Z1401,(R Z5796 u102 102),Z1401,Z1401⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6799 u88 88),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3247 63),(R Z7202 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4893,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6114 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6890,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,(R (R Z7319 u88 88) u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3854,(R Z7527 u88 88),(R u36 Z160 36)⟩,⟨Z987,Z5165,Z987,Z987⟩,⟨(R Z1918 u102 102),(R Z6522 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),(R Z7021 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z372,(R (R Z4262 u22 22) u86 86),Z7643,Z372⟩,⟨(R u26 Z1291 26),(R (R Z5370 u22 22) u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2130,(R Z6734 u88 88),Z2130,Z2130⟩,⟨Z3093,Z7124,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z622 15),(R Z4744 u76 76),(R Z7758 u122 122),(R u15 Z622 15)⟩,⟨Z1429,Z5845,Z1429,Z1429⟩,⟨Z2327,Z6818,Z2327,Z2327⟩,⟨Z3320,Z7220,Z3320,Z3320⟩⟩,⟨⟨Z758,(R Z4924 u76 76),Z758,Z758⟩,⟨Z1644,(R Z6166 u122 122),Z1644,Z1644⟩,⟨(R u113 Z2540 113),Z6909,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3614,(R Z7361 u122 122),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7380 u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R Z4934 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1659,Z6194,Z1659,Z1659⟩,⟨(R u49 Z2545 49),Z6919,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3862,(R Z7535 u88 88),(R Z188 u76 76)⟩,⟨Z999,(R (R Z5193 u22 22) u86 86),Z999,Z999⟩,⟨Z1927,Z6539,Z1927,Z1927⟩,⟨(R u127 Z2840 127),(R (R Z7035 u116 116) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z379,(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z7649 u116 116),Z379⟩,⟨(R u26 Z1296 26),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2136,Z6739,Z2136,Z2136⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z7129,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),Z4751,(R (R Z7767 u116 116) u122 122),(R u79 Z647 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5963,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2341,Z6825,Z2341,Z2341⟩,⟨Z3352,(R Z7226 u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R Z7431 u116 116),(R u65 Z30 65)⟩,⟨Z864,(R Z4963 u76 76),Z864,Z864⟩,⟨(R Z1763 u102 102),(R Z6238 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2633 113),(R (R Z6956 u88 88) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3976 u76 76),(R (R Z7561 u88 88) u116 116),(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),Z5262,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1943,(R Z6599 u122 122),Z1943,Z1943⟩,⟨Z2883,Z7060,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4310 u22 22) u86 86),(R Z7685 u116 116),(R u65 Z434 65)⟩,⟨(R u26 Z1314 26),(R (R Z5403 u22 22) u86 86),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u44 Z2152 44),Z6760,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3175,Z7156,Z3175,Z3175⟩⟩,⟨⟨Z695,Z4783,(R (R Z7816 u116 116) u122 122),Z695⟩,⟨Z1490,(R Z6027 u122 122),Z1490,Z1490⟩,⟨(R Z2369 u48 48),(R Z6845 u116 116),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3452,Z7249,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,Z7472,(R u65 Z63 65)⟩,⟨Z949,(R Z5040 u76 76),Z949,Z949⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6354 u88 88),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2719 49),Z6982,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4080 u76 76),(R Z7594 u116 116),(R Z295 u102 102)⟩,⟨Z1181,(R (R Z5315 u22 22) u86 86),Z1181,Z1181⟩,⟨(R Z2027 u111 111),(R Z6671 u122 122),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2961 u122 122),(R Z7093 u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z481,(R Z4596 u102 102),(R Z7709 u116 116),Z481⟩,⟨Z1383,(R Z5718 u102 102),Z1383,Z1383⟩,⟨(R u44 Z2191 44),Z6784,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3226 u122 122) u128 128),Z7179,(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩,⟨⟨Z717,Z4857,Z717,Z717⟩,⟨(R u26 Z1513 26),Z6087,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6873 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3498,(R Z7287 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R Z7512 u88 88),(R u65 Z118 65)⟩,⟨Z976,(R (R Z5076 u22 22) u86 86),Z976,Z976⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6445 u122 122),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2778 u22 22),Z7002,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),Z4164,(R Z7617 u122 122),(R u79 Z341 79)⟩,⟨(R u26 Z1236 26),(R (R Z5352 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6720,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3057 127),Z7111,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4692,Z7741,(R u79 Z556 79)⟩,⟨(R u26 Z1406 26),(R Z5804 u102 102),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u44 Z2258 44),(R (R Z6805 u88 88) u122 122),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3259 127),(R Z7207 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6131,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6898 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3563,(R Z7331 u122 122),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R Z7396 u116 116) u122 122),(R u1 Z18 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6202,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z6930,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3868,(R Z7539 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R (R Z5199 u22 22) u86 86) u102 102),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1931,Z6555,Z1931,Z1931⟩,⟨(R u127 Z2849 127),Z7041,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z390,(R (R Z4286 u22 22) u86 86),(R Z7657 u116 116),Z390⟩,⟨(R u26 Z1300 26),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 Z2140 44),Z6746,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3127 63),(R Z7134 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4766,(R Z7779 u116 116),(R u79 Z658 79)⟩,⟨Z1452,Z5990,Z1452,Z1452⟩,⟨(R Z2345 u111 111),Z6829,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3392,Z7230,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3703,(R Z7441 u116 116),Z35⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4989 u76 76),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u36 Z1772 36),Z6255,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2645 u116 116),Z6961,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z244,Z4000,(R (R (R Z7565 u88 88) u116 116) u122 122),Z244⟩,⟨Z1130,(R Z5278 u102 102),Z1130,Z1130⟩,⟨Z1977,(R Z6618 u116 116),Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u128 128),Z7072,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4348,Z7689,(R u65 Z446 65)⟩,⟨Z1356,(R (R Z5410 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2156,Z6764,Z2156,Z2156⟩,⟨Z3196,Z7161,Z3196,Z3196⟩⟩,⟨⟨Z703,(R (R Z4788 u22 22) u86 86),(R (R Z7831 u116 116) u122 122),Z703⟩,⟨Z1495,Z6035,Z1495,Z1495⟩,⟨(R u112 Z2377 112),Z6849,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3458,Z7257,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R Z7490 u88 88),(R u65 Z67 65)⟩,⟨Z960,(R Z5050 u76 76),Z960,Z960⟩,⟨(R u36 Z1824 36),(R Z6371 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2733 113),(R Z6989 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4096 u76 76),Z7601,(R (R Z299 u86 86) u102 102)⟩,⟨Z1190,(R (R Z5320 u22 22) u86 86),Z1190,Z1190⟩,⟨(R u36 Z2031 36),(R Z6699 u122 122),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u26 Z2981 26),Z7097,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4616 u102 102),(R Z7717 u122 122),(R Z507 u76 76)⟩,⟨Z1393,Z5737,Z1393,Z1393⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6792 u122 122),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3233 63),(R Z7187 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z721,(R Z4873 u102 102),Z721,Z721⟩,⟨Z1530,(R Z6098 u122 122),Z1530,Z1530⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),(R Z6881 u116 116),(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3506,(R (R Z7291 u116 116) u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R (R Z7519 u88 88) u116 116),(R u65 Z129 65)⟩,⟨Z980,(R (R Z5085 u22 22) u86 86),Z980,Z980⟩,⟨Z1873,Z6471,Z1873,Z1873⟩,⟨(R Z2800 u102 102),Z7010,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z349,Z4188,(R Z7629 u122 122),Z349⟩,⟨(R Z1282 u90 90),(R (R Z5361 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2105,Z6724,Z2105,Z2105⟩,⟨Z3071,Z7116,Z3071,Z3071⟩⟩,⟨⟨(R u44 Z580 44),Z4732,Z7746,(R u44 Z580 44)⟩,⟨(R u26 Z1410 26),(R Z5810 u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2300,Z6809,Z2300,Z2300⟩,⟨(R u63 Z3266 63),(R Z7213 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4914 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6142,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6902,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3575,Z7345,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R Z7401 u88 88),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6211,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2574 113),(R Z6946 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R Z7546 u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z5203 u22 22) u86 86),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1935,Z6563,Z1935,Z1935⟩,⟨Z2859,Z7046,Z2859,Z2859⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4294 u22 22) u86 86),(R Z7664 u116 116),(R Z400 u88 88)⟩,⟨(R u26 Z1304 26),(R (R Z5394 u22 22) u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2144,(R Z6750 u88 88),Z2144,Z2144⟩,⟨(R u127 Z3152 127),(R Z7144 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4773,(R (R Z7795 u116 116) u122 122),Z671⟩,⟨Z1470,Z5999,Z1470,Z1470⟩,⟨Z2355,Z6835,Z2355,Z2355⟩,⟨Z3399,Z7238,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7450 u116 116),(R u1 Z39 1)⟩,⟨Z922,(R Z5010 u76 76),Z922,Z922⟩,⟨Z1791,(R Z6290 u122 122),Z1791,Z1791⟩,⟨(R u36 Z2666 36),(R Z6970 u122 122),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4052 u76 76),(R Z7575 u116 116),(R Z268 u22 22)⟩,⟨Z1167,(R Z5284 u102 102),Z1167,Z1167⟩,⟨Z2004,Z6631,Z2004,Z2004⟩,⟨(R u49 Z2920 49),(R Z7084 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4428,(R Z7694 u116 116),(R u65 Z452 65)⟩,⟨Z1366,(R (R Z5417 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2180,Z6768,Z2180,Z2180⟩,⟨Z3201,(R Z7170 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z707,(R (R Z4793 u22 22) u86 86),(R Z7842 u122 122),Z707⟩,⟨Z1500,Z6054,Z1500,Z1500⟩,⟨Z2384,(R Z6855 u122 122),Z2384,Z2384⟩,⟨Z3465,(R Z7269 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R (R Z7500 u88 88) u122 122),(R u65 Z71 65)⟩,⟨Z966,(R (R Z5057 u22 22) u86 86),Z966,Z966⟩,⟨(R u36 Z1828 36),(R (R Z6391 u88 88) u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2744 113),Z6993,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4112 u76 76),Z7606,(R u15 Z315 15)⟩,⟨Z1200,(R (R Z5325 u22 22) u86 86),Z1200,Z1200⟩,⟨Z2040,(R (R Z6707 u116 116) u122 122),Z2040,Z2040⟩,⟨(R u63 Z3019 63),Z7101,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4648,(R Z7730 u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),(R Z5790 u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2241 u111 111),(R Z6796 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3239 63),Z7193,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4887,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6106,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6887 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3524,(R Z7310 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3842,(R Z7523 u88 88),(R u36 Z148 36)⟩,⟨Z984,Z5146,Z984,Z984⟩,⟨Z1896,Z6494,Z1896,Z1896⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7015 u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z365,Z4232,(R Z7640 u116 116),Z365⟩,⟨Z1287,(R (R Z5366 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2110,Z6731,Z2110,Z2110⟩,⟨(R u44 Z3087 44),Z7120,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4736 u76 76),(R Z7753 u122 122),(R u15 Z619 15)⟩,⟨Z1414,Z5820,Z1414,Z1414⟩,⟨Z2318,(R Z6815 u116 116),Z2318,Z2318⟩,⟨(R u63 Z3273 63),Z7217,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4920 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,(R Z6158 u116 116),Z1629,Z1629⟩,⟨(R u113 Z2537 113),Z6906,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3593,Z7353,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,Z7413,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1758,(R Z6223 u116 116),Z1758,Z1758⟩,⟨(R u49 Z2597 49),(R Z6950 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R (R Z7551 u88 88) u122 122),(R u65 Z225 65)⟩,⟨Z1049,Z5236,Z1049,Z1049⟩,⟨Z1939,Z6587,Z1939,Z1939⟩,⟨Z2875,(R Z7054 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4303 u22 22) u86 86),(R Z7670 u116 116),(R Z405 u88 88)⟩,⟨(R u26 Z1308 26),(R (R Z5398 u22 22) u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u44 Z2148 44),Z6754,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3163 127),Z7150,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,Z4778,Z7806,Z691⟩,⟨Z1480,(R Z6018 u116 116),Z1480,Z1480⟩,⟨Z2365,Z6839,Z2365,Z2365⟩,⟨Z3434,(R Z7245 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R Z7458 u116 116),(R u1 Z43 1)⟩,⟨Z940,(R Z5031 u76 76),Z940,Z940⟩,⟨(R Z1814 u100 100),Z6323,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2701 49),Z6978,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7587 u122 122),(R Z273 u22 22)⟩,⟨(R Z1176 u88 88),Z5302,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2010,(R Z6651 u122 122),Z2010,Z2010⟩,⟨(R u113 Z2953 113),(R Z7088 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,Z4470,(R Z7702 u116 116),Z472⟩,⟨Z1375,Z5506,Z1375,Z1375⟩,⟨(R (R Z2186 u108 108) u122 122),Z6777,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3213,(R Z7174 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z712,(R (R Z4798 u22 22) u86 86),(R (R Z7852 u116 116) u122 122),Z712⟩,⟨(R u26 Z1506 26),Z6067,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2393,(R Z6862 u122 122),Z2393,Z2393⟩,⟨Z3491,Z7276,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R Z7508 u88 88),(R u1 Z104 1)⟩,⟨Z971,Z5067,Z971,Z971⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6411,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2767,(R Z6998 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4126 u22 22) u86 86),(R Z7611 u122 122),(R u79 Z331 79)⟩,⟨(R Z1204 u22 22),(R (R Z5345 u22 22) u86 86),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u36 Z2049 36),Z6715,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3049 127),Z7107,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4672,Z7734,(R u15 Z531 15)⟩,⟨Z1402,(R Z5797 u102 102),Z1402,Z1402⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6800 u88 88),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3253 127),(R Z7203 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4896,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6118,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),Z6891,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3545,Z7321,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3858,(R (R Z7528 u88 88) u116 116),(R u36 Z161 36)⟩,⟨Z988,Z5175,Z988,Z988⟩,⟨(R Z1919 u102 102),(R Z6531 u122 122),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),(R Z7026 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z375,(R (R Z4264 u22 22) u86 86),Z7644,Z375⟩,⟨(R u26 Z1292 26),(R (R Z5371 u22 22) u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2131,Z6735,Z2131,Z2131⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z7125 u116 116),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4746 u76 76),(R Z7763 u116 116),(R u15 Z630 15)⟩,⟨Z1438,Z5954,Z1438,Z1438⟩,⟨Z2328,Z6819,Z2328,Z2328⟩,⟨Z3324,Z7221,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),(R Z4926 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1653 u88 88),Z6170,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2541,(R Z6914 u116 116),Z2541,Z2541⟩,⟨Z3615,Z7363,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7381,(R u1 Z7 1)⟩,⟨(R u15 Z766 15),(R Z4935 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6195,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6921,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3863,(R (R Z7536 u88 88) u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨Z1004,(R (R Z5195 u22 22) u86 86),Z1004,Z1004⟩,⟨Z1928,Z6543,Z1928,Z1928⟩,⟨(R u127 Z2841 127),(R Z7036 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z380,(R (R (R Z4280 u22 22) u86 86) u102 102),Z7650,Z380⟩,⟨(R u26 Z1297 26),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 Z2137 44),Z6740,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3124,Z7130,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4752 u22 22) u86 86),(R Z7768 u122 122),(R u79 Z648 79)⟩,⟨(R Z1445 u76 76),Z5966,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2342 u111 111),(R Z6826 u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3375,Z7227,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,Z7434,(R u65 Z31 65)⟩,⟨(R Z887 u22 22),(R Z4964 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1765,Z6242,Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6957 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3986 u22 22) u86 86),(R Z7562 u88 88),(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),Z5263,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1944,Z6603,Z1944,Z1944⟩,⟨Z2884,(R Z7065 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4312 u22 22) u86 86),(R (R Z7686 u116 116) u122 122),(R u65 Z437 65)⟩,⟨Z1341,(R (R Z5405 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2153,(R Z6761 u116 116),Z2153,Z2153⟩,⟨Z3177,(R Z7157 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z696,(R (R Z4784 u22 22) u86 86),(R Z7817 u122 122),Z696⟩,⟨Z1491,Z6030,Z1491,Z1491⟩,⟨(R Z2370 u48 48),Z6846,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3454,(R Z7254 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R Z7486 u116 116),(R u65 Z64 65)⟩,⟨Z950,(R Z5041 u76 76),Z950,Z950⟩,⟨(R u36 Z1821 36),(R Z6359 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2727 113),Z6983,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4086 u76 76) u102 102),Z7595,(R (R Z296 u86 86) u102 102)⟩,⟨Z1187,(R (R Z5316 u22 22) u86 86),Z1187,Z1187⟩,⟨(R Z2028 u111 111),(R Z6690 u116 116),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u26 Z2972 26),(R (R Z7094 u88 88) u122 122),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z492,(R Z4600 u102 102),Z7710,Z492⟩,⟨Z1389,(R Z5719 u102 102),Z1389,Z1389⟩,⟨Z2229,Z6785,Z2229,Z2229⟩,⟨(R Z3227 u128 128),Z7184,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z718,(R Z4868 u102 102),Z718,Z718⟩,⟨Z1516,(R Z6090 u116 116),Z1516,Z1516⟩,⟨(R u112 Z2495 112),(R Z6878 u116 116),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3500,Z7288,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R Z7513 u88 88),(R u65 Z126 65)⟩,⟨Z977,(R (R Z5077 u22 22) u86 86),Z977,Z977⟩,⟨(R u36 Z1837 36),(R Z6446 u122 122),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2779 u22 22),(R Z7006 u116 116),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z4168,(R Z7620 u116 116),(R u79 Z343 79)⟩,⟨Z1248,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1248,Z1248⟩,⟨Z2083,Z6721,Z2083,Z2083⟩,⟨(R u127 Z3061 127),Z7112,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4704,Z7742,(R u79 Z557 79)⟩,⟨(R u26 Z1407 26),(R Z5806 u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6806,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3261 127),(R Z7208 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4906 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6134,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6899,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3566,(R Z7340 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7397 u122 122),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6203,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6931 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3873,(R Z7542 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5200 u22 22) u86 86),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1932,(R Z6558 u116 116),Z1932,Z1932⟩,⟨(R u127 Z2850 127),Z7042,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z392,(R (R Z4288 u22 22) u86 86),Z7658,Z392⟩,⟨(R u26 Z1301 26),(R (R Z5390 u22 22) u86 86),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2141,(R Z6747 u122 122),Z2141,Z2141⟩,⟨(R u63 Z3128 63),Z7135,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4768 u22 22) u86 86),Z7780,(R u79 Z659 79)⟩,⟨Z1464,Z5991,Z1464,Z1464⟩,⟨(R Z2347 u111 111),Z6830,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3393,(R Z7235 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,(R Z7443 u122 122),(R u1 Z36 1)⟩,⟨(R Z914 u90 90),(R (R Z5003 u76 76) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u36 Z1774 36),Z6271,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u36 Z2653 36),Z6962,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z247,Z4024,(R (R Z7566 u88 88) u122 122),Z247⟩,⟨Z1136,(R Z5280 u102 102),Z1136,Z1136⟩,⟨Z1999,(R Z6619 u116 116),Z1999,Z1999⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z7080,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4352,Z7690,(R u65 Z447 65)⟩,⟨Z1362,(R (R Z5411 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2167,(R Z6765 u88 88),Z2167,Z2167⟩,⟨Z3197,(R Z7162 u122 122),Z3197,Z3197⟩⟩,⟨⟨Z704,(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z7832 u122 122),Z704⟩,⟨Z1496,Z6038,Z1496,Z1496⟩,⟨(R u112 Z2378 112),Z6850,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3460,(R Z7262 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R Z7491 u88 88),(R u65 Z68 65)⟩,⟨Z961,(R Z5054 u76 76),Z961,Z961⟩,⟨(R u36 Z1825 36),(R Z6375 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2738 113),Z6990,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,(R Z4098 u76 76),(R Z7602 u116 116),Z300⟩,⟨Z1191,(R (R Z5321 u22 22) u86 86),Z1191,Z1191⟩,⟨Z2033,(R Z6702 u116 116),Z2033,Z2033⟩,⟨(R u26 Z2984 26),Z7098,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4624,(R Z7727 u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1394,Z5740,Z1394,Z1394⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6793 u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3235 63),Z7189,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z722,(R Z4874 u102 102),Z722,Z722⟩,⟨Z1536,(R Z6099 u122 122),Z1536,Z1536⟩,⟨(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),(R (R Z6882 u116 116) u122 122),(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128)⟩,⟨Z3517,(R Z7292 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R Z7520 u88 88),(R u65 Z130 65)⟩,⟨Z981,(R (R Z5086 u22 22) u86 86),Z981,Z981⟩,⟨Z1892,Z6478,Z1892,Z1892⟩,⟨(R Z2801 u86 86),Z7012,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z353,(R (R Z4190 u22 22) u86 86),(R Z7630 u116 116),Z353⟩,⟨(R Z1283 u90 90),(R (R Z5362 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2107,(R Z6728 u116 116),Z2107,Z2107⟩,⟨Z3080,(R Z7117 u122 122),Z3080,Z3080⟩⟩,⟨⟨(R u44 Z581 44),(R Z4733 u76 76),(R Z7747 u122 122),(R u44 Z581 44)⟩,⟨Z1411,(R Z5814 u102 102),Z1411,Z1411⟩,⟨Z2315,Z6810,Z2315,Z2315⟩,⟨(R u63 Z3268 63),(R (R Z7214 u88 88) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4916 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1606,Z6143,Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R Z6903 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3578,Z7346,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R (R Z7408 u88 88) u116 116),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4945 u22 22) u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1712,Z6218,Z1712,Z1712⟩,⟨(R u113 Z2577 113),(R Z6947 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R Z7548 u88 88),(R u1 Z201 1)⟩,⟨Z1023,(R (R Z5205 u22 22) u86 86),Z1023,Z1023⟩,⟨Z1936,(R Z6566 u122 122),Z1936,Z1936⟩,⟨Z2871,(R Z7050 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4296 u22 22) u86 86),Z7665,(R Z402 u88 88)⟩,⟨(R u26 Z1305 26),(R (R Z5395 u22 22) u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2145,Z6751,Z2145,Z2145⟩,⟨(R u127 Z3153 127),Z7145,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,(R Z4775 u102 102),(R Z7796 u122 122),Z688⟩,⟨Z1471,Z6003,Z1471,Z1471⟩,⟨Z2356,(R Z6836 u116 116),Z2356,Z2356⟩,⟨Z3418,Z7239,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z7451,(R u1 Z40 1)⟩,⟨Z927,(R (R Z5022 u76 76) u102 102),Z927,Z927⟩,⟨Z1808,Z6302,Z1808,Z1808⟩,⟨(R u36 Z2667 36),Z6972,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4057 u22 22) u76 76) u86 86),(R Z7577 u122 122),(R Z270 u22 22)⟩,⟨Z1168,Z5285,Z1168,Z1168⟩,⟨Z2006,Z6639,Z2006,Z2006⟩,⟨(R u49 Z2921 49),(R Z7085 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,Z4444,Z7695,Z459⟩,⟨Z1369,Z5458,Z1369,Z1369⟩,⟨(R (R Z2183 u108 108) u122 122),Z6769,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3203,(R (R Z7171 u116 116) u122 122),Z3203,Z3203⟩⟩,⟨⟨Z708,(R (R Z4794 u22 22) u86 86),(R Z7849 u116 116),Z708⟩,⟨(R u26 Z1501 26),Z6059,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u112 Z2386 112),Z6859,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3467,Z7270,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7502 u88 88),Z88⟩,⟨Z967,Z5062,Z967,Z967⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6395 u88 88),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2745 113),Z6994,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4116 u76 76),Z7608,(R u15 Z318 15)⟩,⟨Z1201,(R (R Z5326 u22 22) u86 86),Z1201,Z1201⟩,⟨(R u36 Z2042 36),(R Z6711 u122 122),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3025 63),(R Z7104 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4652,(R (R Z7731 u116 116) u122 122),Z512⟩,⟨Z1399,(R Z5791 u102 102),Z1399,Z1399⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6797 u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3241 63),(R Z7199 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4888,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1549 u90 90),Z6107,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2515 49),Z6888,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3525,(R Z7316 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z158,Z3847,(R Z7524 u88 88),Z158⟩,⟨Z985,(R Z5158 u102 102),Z985,Z985⟩,⟨Z1897,Z6495,Z1897,Z1897⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7019 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z366,Z4248,Z7641,Z366⟩,⟨(R u26 Z1289 26),(R (R Z5367 u22 22) u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2112,Z6732,Z2112,Z2112⟩,⟨Z3089,Z7121,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z620 15),(R Z4740 u76 76),Z7755,(R u15 Z620 15)⟩,⟨Z1425,Z5822,Z1425,Z1425⟩,⟨Z2319,Z6816,Z2319,Z2319⟩,⟨Z3317,Z7218,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1630,(R Z6159 u116 116),Z1630,Z1630⟩,⟨(R u113 Z2538 113),Z6907,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3595,(R Z7359 u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,Z7421,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6227,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2598 49),(R Z6951 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R Z7553 u88 88),(R u65 Z226 65)⟩,⟨Z1063,Z5245,Z1063,Z1063⟩,⟨Z1940,(R Z6590 u116 116),Z1940,Z1940⟩,⟨Z2877,Z7055,Z2877,Z2877⟩⟩,⟨⟨Z406,(R (R Z4304 u22 22) u86 86),Z7671,Z406⟩,⟨(R u26 Z1309 26),(R (R Z5400 u22 22) u86 86),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u44 Z2149 44),Z6755,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3164 127),(R Z7151 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,Z4779,(R Z7812 u116 116),Z692⟩,⟨Z1481,(R Z6019 u116 116),Z1481,Z1481⟩,⟨Z2366,Z6840,Z2366,Z2366⟩,⟨Z3436,Z7246,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,Z7459,(R u1 Z44 1)⟩,⟨Z941,(R Z5035 u76 76),Z941,Z941⟩,⟨(R Z1815 u100 100),Z6327,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2705 49),(R Z6979 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z275,(R Z4064 u76 76),Z7588,Z275⟩,⟨(R Z1177 u88 88),Z5306,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2013,Z6659,Z2013,Z2013⟩,⟨(R u113 Z2955 113),(R Z7089 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4548,Z7703,(R u26 Z475 26)⟩,⟨Z1376,Z5601,Z1376,Z1376⟩,⟨(R Z2187 u122 122),(R Z6778 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3223,Z7176,Z3223,Z3223⟩⟩,⟨⟨Z714,Z4807,Z714,Z714⟩,⟨(R u26 Z1507 26),Z6071,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2399 u102 102),(R Z6866 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3493,(R Z7277 u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R (R Z7509 u88 88) u116 116),(R u65 Z115 65)⟩,⟨Z972,Z5068,Z972,Z972⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6414,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R Z2775 u22 22),Z6999,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4128 u22 22) u86 86),Z7612,(R u79 Z334 79)⟩,⟨(R Z1205 u22 22),(R (R Z5346 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u112 Z2064 112),(R Z6717 u88 88),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u127 Z3050 127),Z7108,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4676,(R Z7738 u116 116),(R u79 Z550 79)⟩,⟨Z1403,(R Z5799 u102 102),Z1403,Z1403⟩,⟨(R u44 Z2252 44),(R Z6802 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3254 127),(R Z7204 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4901,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6119,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6893,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3546,Z7322,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z162,Z3859,(R Z7529 u88 88),Z162⟩,⟨Z989,Z5176,Z989,Z989⟩,⟨(R Z1920 u102 102),Z6534,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),(R Z7031 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z376,(R (R Z4266 u22 22) u86 86),Z7645,Z376⟩,⟨(R u26 Z1293 26),(R (R Z5372 u22 22) u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2133,Z6736,Z2133,Z2133⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7126,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4748 u76 76),Z7764,(R u15 Z634 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5958,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2329,Z6820,Z2329,Z2329⟩,⟨Z3325,Z7223,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R Z4929 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1655 u128 128),Z6175,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u49 Z2542 49),Z6915,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3616,(R Z7367 u116 116),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,Z7393,(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R Z4936 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6198,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6922,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3864,(R Z7537 u88 88),(R Z190 u100 100)⟩,⟨Z1010,(R (R Z5196 u22 22) u86 86),Z1010,Z1010⟩,⟨Z1929,Z6546,Z1929,Z1929⟩,⟨(R u127 Z2846 127),(R Z7039 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z383,(R (R Z4282 u22 22) u86 86),(R Z7651 u122 122),Z383⟩,⟨(R u26 Z1298 26),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2138 44),Z6742,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3125 63),Z7131,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4757,(R Z7773 u116 116),(R u79 Z656 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5975 u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2343 u111 111),Z6827,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3378,Z7228,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3699,Z7436,(R u65 Z32 65)⟩,⟨Z906,(R Z4965 u76 76),Z906,Z906⟩,⟨(R u36 Z1770 36),Z6246,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2635 113),(R (R Z6958 u88 88) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3988 u22 22) u86 86),(R (R Z7563 u88 88) u122 122),(R u65 Z238 65)⟩,⟨Z1075,Z5266,Z1075,Z1075⟩,⟨Z1946,Z6607,Z1946,Z1946⟩,⟨Z2888,Z7066,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z440 65),(R Z4336 u102 102),(R Z7687 u122 122),(R u65 Z440 65)⟩,⟨Z1343,(R (R Z5406 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2154,Z6762,Z2154,Z2154⟩,⟨Z3194,Z7159,Z3194,Z3194⟩⟩,⟨⟨Z697,(R (R Z4786 u22 22) u86 86),(R Z7827 u116 116),Z697⟩,⟨Z1492,Z6031,Z1492,Z1492⟩,⟨(R Z2374 u48 48),(R Z6847 u122 122),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3455,Z7255,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R Z7488 u122 122),(R u65 Z65 65)⟩,⟨Z951,(R Z5048 u76 76),Z951,Z951⟩,⟨(R u36 Z1822 36),(R Z6362 u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2731 113),Z6984,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4088 u76 76) u102 102),(R Z7596 u122 122),(R (R Z297 u86 86) u102 102)⟩,⟨Z1188,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1188,Z1188⟩,⟨(R Z2029 u111 111),(R Z6691 u116 116),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2977,Z7095,Z2977,Z2977⟩⟩,⟨⟨Z503,(R Z4604 u102 102),(R Z7715 u116 116),Z503⟩,⟨Z1390,(R Z5720 u102 102),Z1390,Z1390⟩,⟨Z2230,Z6786,Z2230,Z2230⟩,⟨(R (R Z3229 u122 122) u128 128),(R Z7185 u116 116),(R (R Z3229 u122 122) u128 128),(R (R Z3229 u122 122) u128 128)⟩⟩,⟨⟨Z719,(R Z4870 u102 102),Z719,Z719⟩,⟨(R u26 Z1519 26),(R Z6091 u116 116),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),Z6879,(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128)⟩,⟨Z3501,(R Z7289 u122 122),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R Z7514 u88 88),(R u65 Z127 65)⟩,⟨Z978,(R (R Z5081 u22 22) u86 86),Z978,Z978⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6447 u122 122),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2781,Z7007,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z344 79),Z4172,(R Z7622 u122 122),(R u79 Z344 79)⟩,⟨Z1273,(R (R Z5356 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2084,Z6722,Z2084,Z2084⟩,⟨(R u127 Z3062 127),Z7114,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4708,Z7744,(R Z562 u76 76)⟩,⟨(R u26 Z1408 26),(R Z5808 u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R (R u44 Z2265 44) u48 48),Z6807,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7211 u88 88),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4910 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6135,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6900 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,Z7341,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7399 u88 88),(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6207,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z6933,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z194,Z3874,(R Z7544 u88 88),Z194⟩,⟨(R Z1020 u116 116),(R (R Z5201 u22 22) u86 86),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1933,(R Z6559 u116 116),Z1933,Z1933⟩,⟨(R u127 Z2852 127),Z7043,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z394,(R (R Z4290 u22 22) u86 86),(R Z7659 u122 122),Z394⟩,⟨(R u26 Z1302 26),(R (R Z5391 u22 22) u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2142,Z6748,Z2142,Z2142⟩,⟨(R u63 Z3140 63),(R Z7136 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4769,(R Z7791 u116 116),(R u79 Z660 79)⟩,⟨Z1465,Z5994,Z1465,Z1465⟩,⟨Z2348,Z6831,Z2348,Z2348⟩,⟨Z3395,Z7236,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,Z7444,(R u1 Z37 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5005 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1784,(R Z6282 u116 116),Z1784,Z1784⟩,⟨(R u36 Z2664 36),(R Z6968 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z256,Z4028,Z7567,Z256⟩,⟨Z1153,(R Z5282 u102 102),Z1153,Z1153⟩,⟨Z2001,Z6623,Z2001,Z2001⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R Z7082 u88 88),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4364,Z7691,(R u65 Z449 65)⟩,⟨Z1363,(R (R Z5415 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2169,Z6766,Z2169,Z2169⟩,⟨Z3199,(R Z7167 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z705,(R (R Z4791 u22 22) u86 86),(R Z7839 u122 122),Z705⟩,⟨Z1497,Z6043,Z1497,Z1497⟩,⟨Z2380,(R Z6853 u116 116),Z2380,Z2380⟩,⟨Z3462,Z7263,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R Z7494 u88 88),(R u65 Z69 65)⟩,⟨Z964,(R Z5055 u76 76),Z964,Z964⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z6379 u88 88),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2739 113),(R Z6991 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4100 u76 76),(R Z7604 u122 122),(R u15 Z308 15)⟩,⟨Z1192,(R (R Z5322 u22 22) u86 86),Z1192,Z1192⟩,⟨(R u36 Z2036 36),(R Z6703 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2986,Z7099,Z2986,Z2986⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4628,Z7728,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1395 26),Z5750,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6794 u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3237 63),Z7190,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z723,Z4876,Z723,Z723⟩,⟨Z1542,Z6102,Z1542,Z1542⟩,⟨(R u49 Z2509 49),(R Z6883 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3519,(R Z7304 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3831,(R (R Z7521 u88 88) u122 122),Z139⟩,⟨Z982,(R (R Z5087 u22 22) u86 86),Z982,Z982⟩,⟨Z1893,(R Z6482 u116 116),Z1893,Z1893⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7013 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z356,(R (R Z4192 u22 22) u86 86),(R (R Z7631 u116 116) u122 122),Z356⟩,⟨(R Z1285 u90 90),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2108,Z6729,Z2108,Z2108⟩,⟨(R u44 Z3085 44),Z7118,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z586,(R Z4734 u76 76),(R Z7751 u116 116),Z586⟩,⟨Z1412,(R Z5816 u102 102),Z1412,Z1412⟩,⟨Z2316,Z6812,Z2316,Z2316⟩,⟨(R u63 Z3269 63),Z7215,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4918 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1617,Z6147,Z1617,Z1617⟩,⟨(R u113 Z2535 113),Z6904,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3589,(R Z7350 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R (R Z7410 u88 88) u122 122),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1723 36),Z6219,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2593 u116 116) u122 122),(R Z6948 u88 88),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R (R Z7549 u88 88) u116 116),(R u1 Z213 1)⟩,⟨(R Z1046 u22 22),(R (R Z5206 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1937,(R Z6567 u122 122),Z1937,Z1937⟩,⟨Z2872,Z7051,Z2872,Z2872⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4301 u22 22) u86 86),(R Z7666 u122 122),(R Z403 u88 88)⟩,⟨(R u26 Z1306 26),(R (R Z5396 u22 22) u86 86),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2146,Z6752,Z2146,Z2146⟩,⟨(R u127 Z3154 127),Z7146,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,Z4776,(R Z7800 u116 116),Z689⟩,⟨Z1478,Z6007,Z1478,Z1478⟩,⟨Z2357,Z6837,Z2357,Z2357⟩,⟨Z3420,Z7241,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R Z7452 u122 122),(R u1 Z41 1)⟩,⟨Z936,(R (R Z5024 u76 76) u102 102),Z936,Z936⟩,⟨(R Z1812 u100 100),Z6310,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2669,Z6974,Z2669,Z2669⟩⟩,⟨⟨(R Z271 u22 22),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7584,(R Z271 u22 22)⟩,⟨Z1171,Z5295,Z1171,Z1171⟩,⟨Z2007,(R Z6643 u116 116),Z2007,Z2007⟩,⟨(R u49 Z2932 49),(R Z7086 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z465 26),Z4448,(R Z7696 u122 122),(R u26 Z465 26)⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨(R Z2184 u108 108),Z6775,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3211,(R Z7172 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z709,(R (R Z4796 u22 22) u86 86),(R (R Z7850 u116 116) u122 122),Z709⟩,⟨Z1503,Z6062,Z1503,Z1503⟩,⟨(R u112 Z2387 112),(R Z6860 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3488,(R Z7271 u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R Z7503 u88 88),(R u1 Z91 1)⟩,⟨Z969,(R Z5064 u102 102),Z969,Z969⟩,⟨(R u36 Z1830 36),(R (R Z6399 u88 88) u122 122),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2753,Z6995,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),(R Z4120 u76 76),(R Z7609 u116 116),(R u15 Z320 15)⟩,⟨Z1202,(R (R Z5341 u22 22) u86 86),Z1202,Z1202⟩,⟨(R u36 Z2043 36),Z6713,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3037 63),Z7105,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4656,(R Z7732 u122 122),(R u15 Z518 15)⟩,⟨Z1400,(R Z5793 u102 102),Z1400,Z1400⟩,⟨(R u44 Z2246 44),(R Z6798 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3244 63),Z7200,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4891,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1550 u86 86),Z6111,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2518 49),Z6889,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3536,(R (R Z7317 u88 88) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3849,(R Z7525 u88 88),(R u36 Z159 36)⟩,⟨Z986,(R Z5160 u102 102),Z986,Z986⟩,⟨Z1911,Z6507,Z1911,Z1911⟩,⟨Z2806,Z7020,Z2806,Z2806⟩⟩,⟨⟨Z369,(R (R Z4254 u22 22) u86 86),(R Z7642 u122 122),Z369⟩,⟨(R u26 Z1290 26),(R (R Z5368 u22 22) u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2115,Z6733,Z2115,Z2115⟩,⟨(R u44 Z3091 44),Z7122,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4742 u76 76) u102 102),Z7757,(R u15 Z621 15)⟩,⟨Z1427,Z5838,Z1427,Z1427⟩,⟨Z2326,(R Z6817 u122 122),Z2326,Z2326⟩,⟨Z3319,Z7219,Z3319,Z3319⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4922 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1631,Z6163,Z1631,Z1631⟩,⟨(R u113 Z2539 113),Z6908,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3613,Z7360,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7422 u122 122),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6230 u122 122),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z6952 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R (R Z7554 u88 88) u116 116),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R Z5259 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1941,(R Z6591 u116 116),Z1941,Z1941⟩,⟨Z2878,Z7056,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4306 u22 22) u86 86),Z7683,(R u1 Z415 1)⟩,⟨(R u26 Z1310 26),(R (R Z5401 u22 22) u86 86),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u44 Z2150 44),Z6756,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3165 127),Z7154,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,Z4781,Z7813,Z693⟩,⟨Z1482,Z6023,Z1482,Z1482⟩,⟨Z2367,Z6841,Z2367,Z2367⟩,⟨Z3437,(R Z7247 u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,(R Z7465 u116 116),(R u1 Z45 1)⟩,⟨Z943,(R Z5037 u76 76),Z943,Z943⟩,⟨Z1817,(R Z6338 u116 116),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6980,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z284,(R Z4072 u76 76),Z7589,Z284⟩,⟨(R Z1179 u88 88),Z5310,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2019,(R Z6663 u116 116),Z2019,Z2019⟩,⟨(R u113 Z2956 113),(R Z7091 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4592 u102 102),Z7706,(R u26 Z476 26)⟩,⟨Z1381,Z5606,Z1381,Z1381⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6779 u88 88),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R Z3224 u122 122) u128 128),Z7177,(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩,⟨⟨Z715,Z4811,Z715,Z715⟩,⟨Z1510,Z6075,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6867,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3495,(R Z7280 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R Z7510 u88 88),(R u65 Z116 65)⟩,⟨Z973,Z5072,Z973,Z973⟩,⟨(R u36 Z1834 36),Z6423,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2776 u22 22),(R Z7000 u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z4140,Z7614,(R u79 Z335 79)⟩,⟨(R Z1208 u22 22),(R (R Z5349 u22 22) u86 86),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u112 Z2065 112),Z6718,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 Z3051 127),Z7109,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4684,Z7739,(R u79 Z551 79)⟩,⟨Z1404,(R Z5800 u102 102),Z1404,Z1404⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z6803 u88 88) u116 116),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3256 127),(R Z7205 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4903,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6123,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6895,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3547,(R Z7329 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z173,Z3860,(R (R Z7530 u88 88) u122 122),Z173⟩,⟨Z990,Z5180,Z990,Z990⟩,⟨(R Z1922 u102 102),Z6535,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),Z7032,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z377,(R (R Z4270 u22 22) u86 86),Z7646,Z377⟩,⟨(R u26 Z1294 26),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2134,Z6737,Z2134,Z2134⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7127 u122 122),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4749 u76 76),(R Z7765 u122 122),(R u79 Z645 79)⟩,⟨(R Z1442 u90 90),Z5959,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2330,Z6821,Z2330,Z2330⟩,⟨Z3327,(R Z7224 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),(R Z4930 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6186,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2543 49),(R Z6916 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3617,(R Z7374 u116 116),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32473 ok32473)
