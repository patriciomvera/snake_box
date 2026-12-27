import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s30112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 108858631045180) (lf 57349)) (node (lf 1319057) (lf 810727103401459728) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 1004393985764278284) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 909804095509331980) (lf 7584210991) (lf 7584210991))) (node (node (lf 900799099506311300) (lf 3359103) (lf 8117513259410799607882) (lf 900799099506311300)) (node (lf 102816619602099) (lf 10469605404) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571270) (lf 11946156082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 101165002326036) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 1335372) (lf 10805715081) (lf 10805715081)) (node (lf 136901614297269) (lf 123157785346106) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605853) (lf 1004421478253002834) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104597410012) (lf 115454224334884) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10537361547) (lf 1080973874818842696) (lf 10537361547) (lf 10537361547)) (node (lf 127007486189767) (lf 1008905279020630068) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852597349) (lf 7748515291257270468616) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 11408998442) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3490139) (lf 1099008059235991612) (lf 1597579)) (node (lf 819750800901554310) (lf 900805692213133336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102157552558725185994768402) (lf 1004403881905946644) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657386792662171752) (lf 108861046964236) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624270987) (lf 1008913528579162128) (lf 14764802140) (lf 13624270987)) (node (lf 29140480991253) (lf 7896107269240841109532) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332425) (lf 108858027065404) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528306077785) (lf 8117459186528457113620) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (node (lf 137451504222362) (lf 14630469708) (lf 137451504222362) (lf 137451504222362)) (node (lf 139103322218653) (lf 8117197971152999383048) (lf 139103322218653) (lf 139103322218653)) (node (lf 137455464202462) (lf 108858631045156) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 85837127663781805736280084) (lf 117660831105108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933166964745) (lf 981894675970031688) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 7969939270536971042824) (lf 6912794663) (lf 6912794663)) (node (lf 3195187) (lf 8707854088174666743850) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 134153572876356) (lf 10000343173)) (node (lf 2885984269) (lf 16107044888) (lf 2885984269) (lf 2885984269)) (node (lf 64327135158341) (lf 778276) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 8117540246923703418892) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771571798154) (lf 119859854393368) (lf 9003002018643323879512) (lf 85771571798154)) (node (lf 134702591025331) (lf 98967723868206) (lf 134702591025331) (lf 134702591025331)) (node (lf 1117015867454570696) (lf 1004421477313478724) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056315) (lf 9002983966861419020308) (lf 2056315) (lf 2056315))) (node (node (lf 98966046916740) (lf 1080971125033140276) (lf 98966046916740) (lf 98966046916740)) (node (lf 1507488) (lf 123159664394326) (lf 1507488) (lf 1507488)) (node (lf 12986944728738600517664) (lf 74770817515528) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3383707) (lf 1062968266563715108) (lf 3383707) (lf 3383707))) (node (node (lf 270363) (lf 1135030264486920288) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 1135026961187029068) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 828739301008506892) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 9002956961756329164850) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 118760544075846) (lf 13355835527)) (node (lf 11745419407) (lf 117653516222488) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 14966636582) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187076642734132) (lf 1098959680723779604) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13892706443) (lf 981891931620196380) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 1099000918181838922) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 1098971775351734308) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759285257) (lf 927848738104918074) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681079912863791333380) (lf 837768491838160948) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 7305739390291907379208) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 1098969576328626214) (lf 3375385) (lf 3375385))) (node (node (lf 1269903) (lf 100065222246416) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 122608834625599) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 765688906493804556) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260747) (lf 12348883000) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 14496235580) (lf 77978150488493595035746308)) (node (lf 319523) (lf 9297996761853464100880) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 1004410478438940684) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 76972793757708) (lf 16175194319) (lf 16175194319))) (node (node (lf 109960827576452) (lf 3506559) (lf 8707854105766852788298) (lf 109960827576452)) (node (lf 8929061901273753084066) (lf 119857237147676) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 1004423675128807474) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 945837291111677972) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 1597524) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 13422395464) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 1004423677678944344) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056863) (lf 134148203708452) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 13086916684) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 8265123228703135580212) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 8707745983091911983112) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 1098971775351881770) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3375457) (lf 7969885260326791331908) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1134992876326060056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970954113218) (lf 9932890132) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194349) (lf 7969903243938975268876) (lf 16175194349) (lf 16175194349))) (node (node (lf 7453250302387237781643) (lf 1597464) (lf 16375513192) (lf 7453250302387237781643)) (node (lf 33538930286613) (lf 1116978477548535836) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972287513) (lf 1826876) (lf 48933972287513) (lf 48933972287513)) (node (lf 66527500640313) (lf 118757188632596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46731190542357) (lf 927848737299611694) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860085) (lf 16912449612) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297944732) (lf 6567707497755597504520) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 1062960569982205988) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 136352529055828) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 8265105225299742343240) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 972852293282758664) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 101167015591986) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 8707809066472044118084) (lf 13221666949)) (node (lf 7315218445) (lf 98961684070424) (lf 7315218445) (lf 7315218445)) (node (lf 51133264076821) (lf 122610042732580) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056519836713138) (lf 9003001976861882023948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973579) (lf 138551552344088) (lf 9003074078436385194076) (lf 1140973579)) (node (lf 134152768102578) (lf 123156980039726) (lf 134152768102578) (lf 134152768102578)) (node (lf 1117015867454570696) (lf 1004413780866187334) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8255135803) (lf 1098959680724336660) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 878304194132918326) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 123159932829786) (lf 614467) (lf 614467)) (node (lf 123709890961569) (lf 74773770305544) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326217) (lf 129749620686884) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 9663873040) (lf 221207) (lf 221207)) (node (lf 50032947060747) (lf 1135020364117213262) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040960235) (lf 9395535884) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 990893079265771576) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 134153707094086) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 138546787287064) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215052822) (lf 91266445205542) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028069) (lf 9002758786880050085908) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7600842263877932630150) (lf 11678277678) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107986675685277862) (lf 109963377180726) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029609626) (lf 14967046232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 11945787428) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054144109948558278664) (lf 1080966176089964602) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 125357748953282) (lf 7600959377255090946100) (lf 125357748953282) (lf 125357748953282)) (node (lf 1925351) (lf 891787497708158984) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 108862791794726) (lf 3490073) (lf 3490073))) (node (node (lf 1826959) (lf 113259361976336) (lf 1826959) (lf 1826959)) (node (lf 59928551710733) (lf 1004393985495842824) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 7748398199865981878284) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457357) (lf 9002956965054864048184) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 16375513148) (lf 1335429)) (node (lf 1400995) (lf 1008885487811264528) (lf 1400995) (lf 1400995)) (node (lf 50033618231379) (lf 1004418175020449804) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 7453367388276404027404) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033287691) (lf 13087408144) (lf 118761349382226) (lf 5033287691)) (node (lf 1482805) (lf 138548935098396) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 1004410481391730744) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880279) (lf 107762072190996) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 119860189937736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51132995575837) (lf 630578717038575624) (lf 51132995575837) (lf 51132995575837)) (node (lf 909407) (lf 945863679390810148) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 131954482479180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 100061195894838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 891787499989942280) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 8707773023381373927466) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 7969903274725300846660) (lf 4630585349)) (node (lf 129205167055019) (lf 12482723864) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 122607492284452) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 115458116829196) (lf 7852679219) (lf 7852679219))) (node (node (lf 42333143965709) (lf 107214866432024) (lf 9002984000946279481426) (lf 42333143965709)) (node (lf 64325255864341) (lf 1080949679992766492) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769369) (lf 122610311200828) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775554745) (lf 134150351650836) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980732527781374738436) (lf 1008913530592428078) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094074909) (lf 136353267253326) (lf 4094074909) (lf 4094074909)) (node (lf 778327) (lf 7748299118475156291592) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 852004) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 1080981571400237142) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125705) (lf 117653516222540) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500755017) (lf 666609713080860684) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424567) (lf 1062947375842558002) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 8707836088069808390212) (lf 4764803079)) (node (lf 7315365901) (lf 963872580610506776) (lf 7315365901) (lf 7315365901)) (node (lf 64327672045637) (lf 134155384815652) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 765693303332306964) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723147) (lf 878300893853155356) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 102266661453876) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1004421477447696454) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980598971) (lf 11140382756) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 131956428636256) (lf 1663171) (lf 1663171)) (node (lf 123709958062240) (lf 765686707470549000) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457297) (lf 93469628776486) (lf 3457297) (lf 3457297))) (node (node (lf 516111) (lf 85771570872336) (lf 516111) (lf 516111)) (node (lf 99740291233317385855918146) (lf 1135026961187029076) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 1098955282677268492) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 7748515317645549535288) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 1062958370959196230) (lf 40133852274697)) (node (lf 16174669969) (lf 1135026961187029016) (lf 16174669969) (lf 16174669969)) (node (lf 119311441748119) (lf 891806191083634730) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982863588) (lf 801722101559345172) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224988445433233416) (lf 12080144436) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 1826920) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792886373586534460) (lf 101159096746020) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107194376) (lf 109962102145096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 125357547602052) (lf 981883680853688372) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990891) (lf 972852292208787464) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 134151559610406) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 123154966773776) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468941) (lf 1004411577682149384) (lf 59929625468941) (lf 59929625468941)) (node (lf 131957302051044) (lf 97865930522636) (lf 131957302051044) (lf 131957302051044)) (node (lf 3408207) (lf 909834881834975292) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1062968266563715132) (lf 1335431)) (node (lf 10847144912193109418018) (lf 1008885487811330064) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 50033483997203) (lf 1062972117002059788) (lf 50033483997203) (lf 50033483997203)) (node (lf 1974385) (lf 8117450174931155845132) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 107212048007184) (lf 120960775323736) (lf 10403029131)) (node (lf 64325255864371) (lf 8043591149838238384156) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348761) (lf 14966784056) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577650871) (lf 882786897804951572) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 16643981347) (lf 14161207443) (lf 14161207443)) (node (lf 138001260044443) (lf 138551887888456) (lf 138001260044443) (lf 138001260044443)) (node (lf 105181121517887267174711324) (lf 7231754255613330292744) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056415) (lf 1062957271447273508) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 981897981551394894) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166964805) (lf 9298239979323086733370) (lf 48933166964805) (lf 48933166964805)) (node (lf 134156258156740) (lf 120955406614536) (lf 134156258156740) (lf 134156258156740)) (node (lf 3359023) (lf 129753781469226) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 118760409858116) (lf 2483200005)) (node (lf 1053937981793255562) (lf 688152) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972369429) (lf 122608700391460) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 129751768203276) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720901) (lf 113262784528408) (lf 1098993765584797778) (lf 86321394720901)) (node (lf 64324987297813) (lf 9298140883638609985564) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 1004413780731969604) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905708437688) (lf 8707809040083765051412) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 99516339626117) (lf 837768497676632116) (lf 99516339626117) (lf 99516339626117)) (node (lf 516155) (lf 15033172052) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 9002677715489687502856) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 990907372917112868) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084564) (lf 1080983770423492698) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 110514207752328) (lf 136347495596108) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282160193960349040712) (lf 8117234002149041668108) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277113) (lf 118759201898546) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134560903) (lf 3424627) (lf 9003002007648207601732) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 963880277192015896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974726248130400632900) (lf 1004410480183771174) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187077582389332) (lf 945837291111481364) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 107212853313564) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 12080283700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 13556768842) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 11408850980) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 1135007172595253302) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042086981) (lf 138554572243056) (lf 55531042086981) (lf 55531042086981)) (node (lf 843843) (lf 97865662087176) (lf 843843) (lf 843843)) (node (lf 3178773) (lf 882796790993616934) (lf 3178773) (lf 3178773))) (node (node (lf 1319063) (lf 702640712344371216) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 9150593984532266614870) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 7748380185467472363532) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 8707755016679445807160) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205143287027277828) (lf 3416479) (lf 13556842570) (lf 9740205143287027277828)) (node (lf 32439284441139) (lf 98966515908636) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 122607492366386) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 7969795161945964691476) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956877) (lf 12483584058) (lf 9731956877) (lf 9731956877)) (node (lf 66524279119897) (lf 109963645616186) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605909) (lf 16375513151) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527069) (lf 1098979471933243428) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959644179) (lf 963880284506996808) (lf 3959644179) (lf 3959644179)) (node (lf 98531217785703672605851654) (lf 927840484922605620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 1098953083654209544) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 97867943788586) (lf 3440927) (lf 3440927))) (node (node (lf 6509830161) (lf 6641611572038928285712) (lf 6509830161) (lf 6509830161)) (node (lf 61028197556295) (lf 1004418174752014344) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 7748461250260765179916) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 990899676335603772) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 13556596796) (lf 155653)) (node (lf 15100813457) (lf 7896017190651223769104) (lf 15100813457) (lf 15100813457)) (node (lf 131405532684431) (lf 1004400582834143244) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 9395732492) (lf 7449731119) (lf 7449731119))) (node (node (lf 900799099506311300) (lf 3383707) (lf 9002956974950468698186) (lf 900799099506311300)) (node (lf 102816485367955) (lf 113260167282716) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191327264458147414166) (lf 14966734898) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 7748461254658811691028) (lf 8121147479) (lf 8121147479))) (node (node (lf 720655664502898824) (lf 1597516) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622839) (lf 131953878499386) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767885) (lf 1004423677276291154) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056891) (lf 118753161871396) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 1117002671837872200) (lf 12550643867) (lf 12550643867)) (node (lf 113812943986823) (lf 1080962874132299828) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047258181) (lf 7969876220142187741192) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 972870983906459690) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3244381) (lf 7453376426261984362564) (lf 1335443)) (node (lf 1035927981531652258) (lf 963856087935844376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102158438002440724053245970) (lf 122605479100436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200723052) (lf 891789699013197836) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476885643) (lf 1080971122617221136) (lf 129757136912476) (lf 11476885643)) (node (lf 64324987412517) (lf 85767544733724) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769429) (lf 122608834625596) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077753) (lf 111060607123476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46730922074131) (lf 16913031292) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126002723126591642) (lf 15033172044) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138553499295962) (lf 630578721601978376) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067577) (lf 13556596772) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280076) (lf 119859854393428) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 1008916274136907848) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 8117513223126915891208) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 9003001993354556440618) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 7969939303522319876164) (lf 13221568645)) (node (lf 7315218469) (lf 16643981336) (lf 7315218469) (lf 7315218469)) (node (lf 46734814781461) (lf 1826852) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 972854492306014220) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771370446980) (lf 123158389325848) (lf 1062968266563846232) (lf 85771370446980)) (node (lf 134702322573461) (lf 109962840309806) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159866687688) (lf 1004423676336767044) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389615707) (lf 990873288862040084) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733704834072708) (lf 1135006073083625524) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1597507) (lf 131955757547606) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095537184) (lf 882780298319003656) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178761) (lf 1098997064119549988) (lf 3178761) (lf 3178761))) (node (node (lf 270359) (lf 1117024662070427760) (lf 270359) (lf 270359)) (node (lf 50033081294923) (lf 1117015860944044108) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742795) (lf 76969840771084) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 9003001997752602951730) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 120959567364166) (lf 11208417415)) (node (lf 16040452263) (lf 119852807913496) (lf 16040452263) (lf 16040452263)) (node (lf 65426781003847) (lf 1004418176765280294) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028083) (lf 7231871355800711905300) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 1008913529384468508) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 136351522422836) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 14093639762) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 828760191729549348) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48929945329673) (lf 963877535123947578) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926681115941660810297348) (lf 837768492375031860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 101164197019656) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 107763280150566) (lf 3408153) (lf 3408153))) (node (node (lf 1826971) (lf 102264245534736) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 1004379691844468744) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 7231889365801174908940) (lf 8389533805) (lf 8389533805)) (node (lf 3293515) (lf 129754720993336) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 14764703804) (lf 1106053)) (node (lf 352291) (lf 900799095949033488) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 1004411577950584844) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194287) (lf 1062926485121630220) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 107212047581200) (lf 9003002010946742485066) (lf 1138699)) (node (lf 8929043885775664726162) (lf 123155772080156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 1062972119552196658) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 972858889278554132) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 14362894422) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 113263120072776) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555702301) (lf 1062972122102333528) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007735) (lf 891820483057057828) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 117660831105100) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 9298140896832749518900) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693605) (lf 9002893888271801679880) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 107763548586026) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3408225) (lf 891820485338775620) (lf 872488965)) (node (lf 1400875) (lf 11677319192) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 14966489108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175186156) (lf 8117477196528920117260) (lf 16175186156) (lf 16175186156))) (node (node (lf 1155085) (lf 107214061027352) (lf 134156257230956) (lf 1155085)) (node (lf 64325524332597) (lf 1134992876326453276) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426865689) (lf 122609640030268) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950812216) (lf 120956211920916) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801155093) (lf 107214061338670) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124061) (lf 13825114190) (lf 4094124061) (lf 4094124061)) (node (lf 138553499295900) (lf 666607515668217864) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034785) (lf 14093533220) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230805) (lf 138551552344148) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745161) (lf 9150548940839411433544) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 9003001974662858768392) (lf 15503777959) (lf 15503777959)) (node (lf 3522869) (lf 9002839868166017318962) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 3375473) (lf 9002956971651933814852) (lf 1105927)) (node (lf 4093943821) (lf 963869282075574296) (lf 4093943821) (lf 4093943821)) (node (lf 64327403610181) (lf 122610311200804) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 1062926485121990668) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 10940022812) (lf 1099008059235991656) (lf 1140973575)) (node (lf 1098979476296319124) (lf 131953073193006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136354476007624) (lf 13288333382) (lf 136354476007624) (lf 136354476007624)) (node (lf 16980599027) (lf 9003074038853966594068) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 107214598144054) (lf 5838675991) (lf 5838675991)) (node (lf 680003) (lf 131956025983066) (lf 680003) (lf 680003)) (node (lf 123709958095064) (lf 1062924286098178056) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375377) (lf 134148204068900) (lf 3375377) (lf 3375377))) (node (node (lf 221199) (lf 810727101253746704) (lf 221199) (lf 221199)) (node (lf 58829979639883) (lf 8855446074954330406990) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846266603) (lf 945832893064970252) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 101162049568824) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 3449251) (lf 972886378143219782) (lf 1122313)) (node (lf 1071952929991475342) (lf 1008923970718318616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038389123694614) (lf 1062972118746890278) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028021) (lf 93468420816916) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 13087653934) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277846) (lf 12214435894) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956382669815962) (lf 14764728412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 972875381952888868) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210772) (lf 1080971125435793466) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 109964384813188) (lf 8043681235024925491252) (lf 109964384813188) (lf 109964384813188)) (node (lf 1990887) (lf 909801896486076424) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 115459861659686) (lf 3391773) (lf 3391773))) (node (node (lf 999887088542466190) (lf 9664364560) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 59929625468997) (lf 1004400582565707784) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091621) (lf 8117333081340843999244) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490125) (lf 1062950674377801784) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1062964968028782652) (lf 1597573)) (node (lf 1466531) (lf 1080943082922934288) (lf 1466531) (lf 1466531)) (node (lf 63227757764691) (lf 1004421473555382284) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911023) (lf 107761535320076) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033385995) (lf 878301992559493136) (lf 120960372670546) (lf 5033385995)) (node (lf 33538930286643) (lf 7379508363183486566428) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106603545) (lf 1004411580903374904) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577880247) (lf 7748515297854340235284) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 123158724870216) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 6272523563778688778248) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 972885277557686308) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 138551552344140) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 963870381587398710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 111059801817096) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 118758665027626) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 8117477227315245695044) (lf 1409392645)) (node (lf 129204361715851) (lf 13422362648) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133264076883) (lf 101161445556260) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 118756651761676) (lf 7718199347) (lf 7718199347))) (node (node (lf 5167521805) (lf 109964249595928) (lf 990907373722501202) (lf 5167521805)) (node (lf 33538661720085) (lf 1134992876326518812) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426767385) (lf 129749620613180) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905775325369) (lf 7969939277134040809492) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83418980840614172431630340) (lf 1080971124630487086) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107765) (lf 138552290541646) (lf 8389107765) (lf 8389107765)) (node (lf 778319) (lf 7969660047360073564168) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 15838576676) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 1117010368419266646) (lf 121506840682637) (lf 121506840682637)) (node (lf 119310502109321) (lf 119852807913548) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642341) (lf 7231790286609372577804) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506487) (lf 1098976173398392882) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 9002983993249698086980) (lf 4764852231)) (node (lf 1351139264657915916) (lf 1008908577555300376) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 51132995510293) (lf 1004400584578973734) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867061) (lf 81367887282196) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301723143) (lf 878301993364799516) (lf 5301723143) (lf 5301723143)) (node (lf 31339772796967) (lf 109963242962996) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 1004423676470984774) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 1062940778772611108) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 981891933365026870) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 136354475212896) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 7231889363602151653384) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 8707628905994274553894) (lf 3490065) (lf 3490065))) (node (node (lf 778255) (lf 6641530507245635469328) (lf 778255) (lf 778255)) (node (lf 99740291233317385788735498) (lf 1117015860944044116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 6272640659568023879692) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 8707746009480191049784) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 115462277578826) (lf 9740205138888510980100)) (node (lf 1974417) (lf 1117015860944044056) (lf 1974417) (lf 1974417)) (node (lf 135804250415303) (lf 1004413778987139114) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513076) (lf 7231925398996240449556) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784716) (lf 13087703092) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772813337) (lf 131953610063926) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 15838576703) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 882806686598234148) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269787) (lf 109964249628744) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1008905279020564532) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 990866690986704904) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 9002956955159259398182) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 131951059927056) (lf 6509830173) (lf 6509830173)) (node (lf 12249124496039062568972) (lf 9127583752) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 138554573168874) (lf 828739301277106188) (lf 138554573168874) (lf 138554573168874)) (node (lf 3457359) (lf 13153894460) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1098997064119550012) (lf 1597575)) (node (lf 10847144907794593103878) (lf 1134986279256752144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63227623530515) (lf 1099000914021089292) (lf 63227623530515) (lf 63227623530515)) (node (lf 62129856946281) (lf 882782499758440460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 107212048072720) (lf 14496366680) (lf 11476770955)) (node (lf 33538661834789) (lf 8264952078723155656732) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426882121) (lf 1004418177973239864) (lf 66526426882121) (lf 66526426882121)) (node (lf 9150697582724241866934) (lf 8707745989688981749780) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 16644333688) (lf 12013756563) (lf 12013756563)) (node (lf 102816283967642) (lf 13825065036) (lf 102816283967642) (lf 102816283967642)) (node (lf 139103322218715) (lf 7305541231908302716936) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 1098986069003108388) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 1008919579315667022) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259987013) (lf 109956800544840) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 9127657480) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 134151828045866) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 120959433146436) (lf 4630683653)) (node (lf 1053944578863022218) (lf 14362001432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995625029) (lf 108858027065380) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 134149814779916) (lf 16443662547) (lf 16443662547))) (node (node (lf 702640716170477700) (lf 13086916632) (lf 9003074072938827055186) (lf 702640716170477700)) (node (lf 93091568025198314593337364) (lf 9150593952646429409308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136904298930391) (lf 13154115652) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521802424) (lf 9002956945263654748180) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810733704834072708) (lf 963877534721294388) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 16107044948) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 765686706262540296) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 1062964968028782628) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084556) (lf 1135026965952036954) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 972888033719779464) (lf 138546787287116) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196222757368004680) (lf 9002677717688710758412) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359035) (lf 120958225186866) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 1062957271447568452) (lf 11208302727)) (node (lf 11745452199) (lf 1008916274136809496) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 1004411579695415334) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582258228) (lf 972858889278357524) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 11745239183) (lf 927848736091652124) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 117659824472116) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 14966931530) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 945849385739436068) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 1135014320695902262) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412128261) (lf 138555109113976) (lf 46734412128261) (lf 46734412128261)) (node (lf 843811) (lf 9002812823478508863496) (lf 843811) (lf 843811)) (node (lf 3277077) (lf 11140562982) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 8264843985735028801552) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 9298240000213807661152) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 8707610877302113878028) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 111063023042616) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110510650499207) (lf 3441021) (lf 129755928952906) (lf 110510650499207)) (node (lf 63225878437907) (lf 100066027552796) (lf 63225878437907) (lf 63225878437907)) (node (lf 118211661586583) (lf 1004410480989077554) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982748852) (lf 9002812830075578630164) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9731956873) (lf 13087752250) (lf 9731956873) (lf 9731956873)) (node (lf 11511308765289750364184) (lf 12482871354) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 51133398294557) (lf 16375513183) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105000128748) (lf 107756703416356) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6107127827) (lf 981894683016511560) (lf 6107127827) (lf 6107127827)) (node (lf 98531217821732469624815622) (lf 8043708256622689763380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 7305793433487435923464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 828755793951522858) (lf 3473695) (lf 3473695))) (node (node (lf 10805813393) (lf 6862999522521609830416) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339945998) (lf 74773770788872) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 828739304229896204) (lf 7584211051) (lf 7584211051)) (node (lf 3227987) (lf 107759119401020) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 990902974870536252) (lf 155655)) (node (lf 1843361) (lf 7600896307069098344464) (lf 1843361) (lf 1843361)) (node (lf 1071978770998051014) (lf 1004403881369075724) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194347) (lf 945832893065166860) (lf 16175194347) (lf 16175194347))) (node (node (lf 109960357789828) (lf 3408255) (lf 8117540281008563880010) (lf 109960357789828)) (node (lf 133603213615283) (lf 10469670940) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061571222) (lf 1004418177570586674) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 9002839851673342902292) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 13825761358) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 136351925076026) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 115455701016658) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 120952453562404) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 1135017070347386952) (lf 14698127515) (lf 14698127515)) (node (lf 127008023060679) (lf 1135006070466052148) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 8117450172732132589576) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 990885382684377130) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3277149) (lf 108864805060676) (lf 1597587)) (node (lf 1035923583015338118) (lf 981870486713761816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020455122562727954) (lf 1004410478975811604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200723048) (lf 111060070252556) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624369291) (lf 107212852920344) (lf 134155183489116) (lf 13624369291)) (node (lf 64324987412501) (lf 981870486714155036) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287332377) (lf 122609103093820) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528305946681) (lf 7969903248337021779988) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 46732801122323) (lf 878301994572759086) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094124085) (lf 16107044940) (lf 4094124085) (lf 4094124085)) (node (lf 123160135155868) (lf 8707493781512778776584) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067569) (lf 972888576092618788) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663780156267462668) (lf 123158389325908) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57730333745221) (lf 1117002666804412488) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 9002956938666584981512) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 1062942977796407338) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 8117513256112264724548) (lf 10000375941)) (node (lf 4093992973) (lf 16912449560) (lf 4093992973) (lf 4093992973)) (node (lf 64327135158293) (lf 115455096930340) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 9002983962463372509196) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771571798148) (lf 131954482479128) (lf 9003074076237361938520) (lf 85771571798148)) (node (lf 134702591025301) (lf 11677564974) (lf 134702591025301) (lf 134702591025301)) (node (lf 136354476007638) (lf 1062972120760156228) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615675) (lf 8707854076080038838292) (lf 8389615675) (lf 8389615675))) (node (node (lf 98966516703364) (lf 1135014320561684532) (lf 98966516703364) (lf 98966516703364)) (node (lf 565315) (lf 136353804124246) (lf 565315) (lf 565315)) (node (lf 12987084341976450695200) (lf 891787497707962376) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211529) (lf 1062970465587003428) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 1135039060579942512) (lf 270351) (lf 270351)) (node (lf 58829174317131) (lf 1135030259721961548) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742763) (lf 882782497342259212) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 882806686598266936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13288407110) (lf 13355901063)) (node (lf 16040452239) (lf 123151745450008) (lf 16040452239) (lf 16040452239)) (node (lf 103366625961301253300994070) (lf 1004421475300212774) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641320629) (lf 91269397528596) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892706439) (lf 1080971123422527516) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669463) (lf 138550545711156) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191345281055680184474) (lf 14966997074) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 97860561813540) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846101) (lf 981891933633462330) (lf 48932092846101) (lf 48932092846101)) (node (lf 97926681115943859833552900) (lf 8043618184630142189620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 828737105206640648) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 7748515307749944885286) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 109960827043856) (lf 1237135) (lf 1237135)) (node (lf 59929625469003) (lf 1004384089891045384) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194637) (lf 7453250294686092181516) (lf 7584194637) (lf 7584194637)) (node (lf 3342667) (lf 134152767569976) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 852028) (lf 1138821)) (node (lf 417827) (lf 79170474967056) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 9396019212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1098955282677465100) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 878287698908119056) (lf 1062960569982451786) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 131951865233436) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287348821) (lf 1099000916571226162) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 1062930883168141332) (lf 16712130775) (lf 16712130775))) (node (node (lf 82814444134824463330082835) (lf 14631067738) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33539064487963) (lf 13422461000) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057693) (lf 1099000919121363032) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 909834881834975268) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 119859854393420) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 9298167918430513791028) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 108860778528776) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 8707746001783609655338) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 111063828348996) (lf 1409359877)) (node (lf 3959808043) (lf 12080021528) (lf 3959808043) (lf 3959808043)) (node (lf 1089988771729391762) (lf 1099000914557960212) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1990771) (lf 8707773006888699510796) (lf 1990771) (lf 1990771))) (node (node (lf 42333143932939) (lf 107214463729688) (lf 8117540285406610391122) (lf 42333143932939)) (node (lf 31339638464533) (lf 981870486714220572) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 122610042732604) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445145505848) (lf 9932963860) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46732801187861) (lf 963877534318641198) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107771) (lf 123159127523406) (lf 8389107771) (lf 8389107771)) (node (lf 794719) (lf 7231790284410349322248) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 14496235556) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230797) (lf 981902379597906006) (lf 121506572230797) (lf 121506572230797)) (node (lf 119310502125765) (lf 8265123239698251857992) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720617126) (lf 1062924286098735112) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359031) (lf 11945869362) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3408241) (lf 8117540277710028996676) (lf 1543577607)) (node (lf 7315365925) (lf 1008905279020367896) (lf 7315365925) (lf 7315365925)) (node (lf 48933972254741) (lf 6980100132) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306159701) (lf 1098955282677825548) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3154255887) (lf 13087506460) (lf 3154255887) (lf 3154255887)) (node (lf 134152566751380) (lf 136351119769646) (lf 134152566751380) (lf 134152566751380)) (node (lf 1794139) (lf 14966898758) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 765703198936973348) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 927848737836482614) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 136354072559706) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764448) (lf 1098953083654012936) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408145) (lf 1099008059235991588) (lf 3408145) (lf 3408145))) (node (node (lf 188431) (lf 79169937670160) (lf 188431) (lf 188431)) (node (lf 50033081278475) (lf 1008923970718318676) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726091) (lf 990868890009763852) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 1098979471933276216) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852209159) (lf 3473785) (lf 8707836089169320017990) (lf 40133852209159)) (node (lf 1433745) (lf 1117010363385823256) (lf 1433745) (lf 1433745)) (node (lf 119311441748167) (lf 1099000915765919782) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641205941) (lf 8707628896098669903892) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9346855575561) (lf 12080021539) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986675685179542) (lf 12214501430) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 14967079004) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 97863514603556) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252196339615170568) (lf 1135009371618508858) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1026930679425286276) (lf 98961684267060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 9127297032) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 118758396592166) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 117657408552976) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 122604673794056) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399416036) (lf 9002776796880513089548) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539277) (lf 9003074058645175894072) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 1098993765584617532) (lf 1138823)) (node (lf 10773348927598900822020) (lf 1116971880478769168) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834460741651) (lf 1004423672578670604) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040714415) (lf 7748515293456293724172) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 837759150552727568) (lf 129756465823826) (lf 5033517067)) (node (lf 31339638579237) (lf 810733699934355484) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348809) (lf 1004413779926663224) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 7969876226739257507860) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 16107462768) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 131954818023496) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718491165) (lf 6789032397843495747592) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056439) (lf 990899676335603748) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 113262784577614) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 8265105217603160948794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 8707773004689676255240) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 120957688315946) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 8707773037675025088580) (lf 2483134469)) (node (lf 837765199679471754) (lf 622616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972369477) (lf 122607894986788) (lf 48933972369477) (lf 48933972369477)) (node (lf 111830139851395719213236274) (lf 120955675049996) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5167620109) (lf 10939367448) (lf 8707854110164899299410) (lf 5167620109)) (node (lf 64325524299813) (lf 8265105201110486532124) (lf 64325524299813) (lf 64325524299813)) (node (lf 103971162662587912732344344) (lf 134155384815676) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641107641) (lf 8117513229723985657876) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 83418980840616371454885892) (lf 1135014320159031342) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570810909) (lf 14362001492) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 8117233999950018412552) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 16375513124) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 1135024766928781398) (lf 121506572181645) (lf 121506572181645)) (node (lf 118760746303684) (lf 123151745450060) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642313) (lf 81373255860236) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 9002893911361545863218) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 990899677141106756) (lf 4765048839)) (node (lf 1433647) (lf 109956263641112) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 1004403883113906214) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305913909) (lf 882786895388770324) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301985295) (lf 878304192388087836) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 12080218164) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 1062972120894373958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 93462515236900) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 1008913531129298998) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 138553498501216) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 93467615510536) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 828753594928267302) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614215221262) (lf 6715317483540607893520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 1135030259721961556) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 747674507984289804) (lf 16846250187) (lf 16846250187)) (node (lf 3227975) (lf 9002893914660080746552) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 118760812511306) (lf 9740205143286557491204)) (node (lf 16107552912) (lf 1135030259721961496) (lf 16107552912) (lf 16107552912)) (node (lf 119311441649815) (lf 11409285162) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982863540) (lf 97866467393556) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971784712) (lf 12215148598) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136309) (lf 136351656640566) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 15838576735) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 12348489764) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 109956800512035) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768226848834) (lf 1080962874132234292) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925283) (lf 74773770502152) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 8707836071577133973542) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 136349106503696) (lf 2214797329) (lf 2214797329)) (node (lf 12249124504285601153036) (lf 14966390792) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 138554371817700) (lf 7231952416195958210572) (lf 138554371817700) (lf 138554371817700)) (node (lf 3490127) (lf 945863679390810172) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204363) (lf 3440987) (lf 1062970465587003452) (lf 1204363)) (node (lf 10847144912192639614982) (lf 9298239956233342550032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63228026183699) (lf 122605478903828) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926084186217) (lf 8707745985290935238668) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624254603) (lf 963877532305375248) (lf 129756868477016) (lf 13624254603)) (node (lf 33538661834773) (lf 8855247889082935050268) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106505241) (lf 1004421476508172344) (lf 48934106505241) (lf 48934106505241)) (node (lf 2039929) (lf 9002893894868871446548) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 16643981379) (lf 14161240211) (lf 14161240211)) (node (lf 137451504287914) (lf 688204) (lf 137451504287914) (lf 137451504287914)) (node (lf 123709890977949) (lf 7453115184498247565320) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 13288128548) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 1080977173353726030) (lf 51131384569869) (lf 51131384569869)) (node (lf 40136939708425) (lf 927851480038883400) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 129751499767816) (lf 7047274567) (lf 7047274567)) (node (lf 3506479) (lf 8707809052178392956970) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 13154189380) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 14630469656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 122608834625572) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 8117513225325939146764) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 117658683621400) (lf 990910672257384536) (lf 702640716170477700)) (node (lf 93091568025198314593222676) (lf 9298239962830412316700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 136903762043081) (lf 14966882372) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905708208312) (lf 8117540251321749930004) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85771907383428) (lf 981891933230809140) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 16643981396) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 801715503818375176) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1098993765584617508) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 1080987068958376032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118760746303624) (lf 1117010363385823308) (lf 118760746303624) (lf 118760746303624)) (node (lf 13282196226605860044872) (lf 747674506507878412) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391803) (lf 129754318340146) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 1098986069003403332) (lf 13355786375)) (node (lf 11745452175) (lf 1117002666804314136) (lf 11745452175) (lf 11745452175)) (node (lf 102762974726248130400518164) (lf 1004413778718703654) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434528969722038816768052) (lf 990873288056274964) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892722831) (lf 107212853379100) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 119858847760436) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 1004418179181199434) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 972870983906312228) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48929945346057) (lf 102265520750650) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681115943860034904130) (lf 95663149383726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 828737102253850632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 972868784883204134) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 9150287701274697891856) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 9298276037806919712880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 9002758782482003574796) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162443) (lf 118759604551736) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110510650499205) (lf 3506557) (lf 134153975529546) (lf 110510650499205)) (node (lf 92487031301390908245950482) (lf 102265050841116) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164759) (lf 1004411580500721714) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 828743699323617300) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 13423108168) (lf 9731940489) (lf 9731940489)) (node (lf 1405189058262892568) (lf 12482936890) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 68725718605901) (lf 16376389748) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105000128732) (lf 108856349261860) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6107389979) (lf 1008916280780783688) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 963869282075836468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 7453367386077380771848) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 7231952432688632627242) (lf 3490079) (lf 3490079))) (node (node (lf 1319069) (lf 810727102864588816) (lf 1319069) (lf 1319069)) (node (lf 12322920488879339913230) (lf 1004384090159480844) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 9002839847275296391180) (lf 7584211047) (lf 7584211047)) (node (lf 3277139) (lf 1062957271447273532) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 286739) (lf 3490133) (lf 14093533244) (lf 286739)) (node (lf 303139) (lf 837748701165731856) (lf 303139) (lf 303139)) (node (lf 999912930287337614) (lf 122604942229516) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 990868890009960460) (lf 16175194343) (lf 16175194343))) (node (node (lf 109960827576454) (lf 3473791) (lf 9002983996548232970314) (lf 109960827576454)) (node (lf 6863008549520194945170) (lf 117658213859356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 1004421476105519154) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 9932603412) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 136351858475188) (lf 138550948364346) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555767837) (lf 1099000918718709842) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 129749620326436) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 113262784528460) (lf 12550627475) (lf 12550627475)) (node (lf 118210990497927) (lf 8265105214304626065460) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 882780300735184904) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 1062942977796046890) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7748524331441874059332) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1008892084880637976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020456222074355730) (lf 1004411578487455764) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200706664) (lf 7748542315054057996300) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624500363) (lf 1335320) (lf 15838576744) (lf 13624500363)) (node (lf 33538930286629) (lf 1008892084881031196) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865737) (lf 778300) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926621024345) (lf 115458653700116) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 29139004497941) (lf 107214061273134) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 16643981388) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520860) (lf 666607514057605128) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 990902974870536228) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736230924) (lf 131954482479188) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933166948361) (lf 8043744296414825070664) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 8117540244724680163336) (lf 16577781959) (lf 16577781959)) (node (lf 3326259) (lf 828760191998033970) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 945863680867319876) (lf 13221601413)) (node (lf 7315365931) (lf 98961147199512) (lf 7315365931) (lf 7315365931)) (node (lf 51133264076869) (lf 122609640030244) (lf 51133264076869) (lf 51133264076869)) (node (lf 16309182643) (lf 8707854071681992327180) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 136352529055768) (lf 1098999263142936668) (lf 1171471)) (node (lf 101167217918100) (lf 113261375242286) (lf 101167217918100) (lf 101167217918100)) (node (lf 136354006221000) (lf 1099000917779185732) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255332411) (lf 9003001981259928535060) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 837769597188259894) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 138552827412566) (lf 581699) (lf 581699)) (node (lf 12987084341976450662432) (lf 9127100424) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293449) (lf 1098999263142838308) (lf 3293449) (lf 3293449))) (node (node (lf 778273) (lf 702640708586242064) (lf 778273) (lf 778273)) (node (lf 58829979623499) (lf 1135043453861691468) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181262891) (lf 909804095509135372) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 12348522552) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 129755660517446) (lf 13356032135)) (node (lf 131403384971407) (lf 136347495596056) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 1004423674323501094) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 7748380189865518874644) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892968591) (lf 1135014318951071772) (lf 13892968591) (lf 13892968591)) (node (lf 828762948696850582) (lf 102266795671606) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675162) (lf 14496292952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 882803388063301668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48932092846089) (lf 1008913531397734458) (lf 48932092846089) (lf 48932092846089)) (node (lf 125907571875973) (lf 900818886621462580) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 882780298319200264) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 9002893904764476096550) (lf 3473689) (lf 3473689))) (node (node (lf 1826967) (lf 9664299024) (lf 1826967) (lf 1826967)) (node (lf 51132458688525) (lf 122604673597448) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 93467883945996) (lf 8389501005) (lf 8389501005)) (node (lf 3391821) (lf 8707809059874974351416) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 15838576700) (lf 1204357)) (node (lf 1368227) (lf 963849490866470928) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 14966423564) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 7305793435686459179020) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 10939924496) (lf 9003074068540780544074) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 136349911810076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106603593) (lf 122607895019576) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 1098959680723976212) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 14631329882) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 117661166649416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556749) (lf 5460866824533992112136) (lf 68725718556749) (lf 68725718556749)) (node (lf 974959) (lf 13153894436) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 123158389325900) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 9298239976024551850036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564517) (lf 7969885227341442498568) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 108863060230186) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 7748542345840383574084) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 12214255640) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1089990970752647314) (lf 122606686879780) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7852679251) (lf 9002920912068589207564) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946296333) (lf 107214597963800) (lf 8707836095766389784658) (lf 1946296333)) (node (lf 64325255864357) (lf 1008892084881096732) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287234073) (lf 120952655151164) (lf 53332287234073) (lf 53332287234073)) (node (lf 136905775554777) (lf 129752305074196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 83417800140907063963435012) (lf 981891932828155950) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860061) (lf 131955220676686) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 81372987424776) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 14764703780) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 1008923977362178134) (lf 88521223348365) (lf 88521223348365)) (node (lf 110514274869385) (lf 9150593976835685220424) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642343) (lf 9003074032256896827400) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408183) (lf 972875381952970802) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 3441009) (lf 972885278631592004) (lf 2617319431)) (node (lf 7315169293) (lf 1080962874132037656) (lf 7315169293) (lf 7315169293)) (node (lf 64327403610133) (lf 129757338239012) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415253) (lf 9003074034455920082956) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5301739535) (lf 878297595318222876) (lf 5301739535) (lf 5301739535)) (node (lf 134152768102548) (lf 100067638165556) (lf 134152768102548) (lf 134152768102548)) (node (lf 51133398278219) (lf 1004418178912763974) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 91263491948580) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 107214598209590) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 138553095848026) (lf 1630403) (lf 1630403)) (node (lf 123709958095008) (lf 747672308961034248) (lf 123709958095008) (lf 123709958095008)) (node (lf 3440913) (lf 765703200144965670) (lf 3440913) (lf 3440913))) (node (node (lf 516119) (lf 79170474541072) (lf 516119) (lf 516119)) (node (lf 58829174300683) (lf 1117010363385823316) (lf 58829174300683) (lf 58829174300683)) (node (lf 15906726059) (lf 1062926485121433612) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 107764488110136) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 9003002008747719229510) (lf 13745036271621)) (node (lf 1974447) (lf 1008926169741606936) (lf 1974447) (lf 1974447)) (node (lf 135804250415315) (lf 1004410480452206634) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461493) (lf 6789203541226405904404) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10035172900632860393480) (lf 12080930868) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986125593821334) (lf 117659958689846) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817045) (lf 852063) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852565098911132447113276) (lf 1098976173398310948) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 84628054252200188107210760) (lf 1135014320964337722) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1026930679425286276) (lf 963869282075770932) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 945830694041911304) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 129753513033766) (lf 3473693) (lf 3473693))) (node (node (lf 2214830105) (lf 119856431841296) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 1004410478170505224) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 6789203536828359393292) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359055) (lf 891820483057057852) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 990910671452045372) (lf 1204359)) (node (lf 1368103) (lf 8265069165716397735952) (lf 1368103) (lf 1368103)) (node (lf 63228026200147) (lf 122604942589964) (lf 63228026200147) (lf 63228026200147)) (node (lf 8855513644349823500462) (lf 7969876222341210996748) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722763) (lf 89619861962768) (lf 134154512400466) (lf 9597722763)) (node (lf 31339638579221) (lf 810733700471226396) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 12348809272) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 8117450179329202356244) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109979) (lf 136352864600136) (lf 138001260109979) (lf 138001260109979)) (node (lf 105180088500219139439820828) (lf 630578718649188360) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2056431) (lf 107759119400996) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 963883583041880142) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 8855446063959214129210) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 118756383326216) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 11409358890) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 9002920942854914785348) (lf 4630618117)) (node (lf 1053944579064422562) (lf 13825064984) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327403610195) (lf 14965768228) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 9396092940) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720907) (lf 13086851096) (lf 9003002015344788996178) (lf 86321394720907)) (node (lf 64325524299797) (lf 8265123215508996046876) (lf 64325524299797) (lf 64325524299797)) (node (lf 103972048106303450790821912) (lf 1004411581708681284) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905708437720) (lf 945837292588253204) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 99516339626131) (lf 878301994975412276) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 14630469716) (lf 8389107741) (lf 8389107741)) (node (lf 1827035) (lf 8707529810309797806088) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 972892974139195428) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 1008926176385433690) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 972888033719779464) (lf 131948912214092) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 108807751488355205487820872) (lf 7748299120674179547148) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211577) (lf 115460666966066) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 8707854102468317904964) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 109956800512024) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 122606687060006) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 9932406804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956875) (lf 900827138327379996) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 113261777895476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 1099000917913403462) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 882798990016725028) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 1080971125167358006) (lf 14429905047) (lf 14429905047)) (node (lf 46734412161093) (lf 136355548954736) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 8707628889501600137224) (lf 942183) (lf 942183)) (node (lf 3522835) (lf 101166210285606) (lf 3522835) (lf 3522835))) (node (node (lf 1319067) (lf 702640711807500304) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 1135039055815114836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 91268860657676) (lf 16846250155) (lf 16846250155)) (node (lf 3260743) (lf 108863999754296) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205143287027277830) (lf 3391869) (lf 120959835799626) (lf 9740205143287027277830)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1004403883919212594) (lf 135804250415255) (lf 135804250415255)) (node (lf 1117027414004498612) (lf 7748434233061047418900) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224996691971768328) (lf 13087719478) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279136281) (lf 138550679928886) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294605) (lf 15839518828) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067180253) (lf 990893079265738788) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107144219) (lf 109964249694280) (lf 6107144219) (lf 6107144219)) (node (lf 98530627489893313900199942) (lf 1135006070465986612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 1062924286098374664) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 9003001991155533185062) (lf 3408159) (lf 3408159))) (node (node (lf 6509830169) (lf 138548129792016) (lf 6509830169) (lf 6509830169)) (node (lf 12249124504285601103884) (lf 945830694914506760) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 138554573168868) (lf 101164465455116) (lf 138554573168868) (lf 138554573168868)) (node (lf 3162451) (lf 972885277557686332) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335435) (lf 3473755) (lf 134148204068924) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 10469212184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 102158438020456222141603906) (lf 1004393986301149204) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 9002893890470824935436) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476787339) (lf 981891930814890000) (lf 134154915053656) (lf 11476787339)) (node (lf 64325524299827) (lf 7600896313666168111132) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426882073) (lf 1004423675531460664) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528440393833) (lf 108861583835156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161436819) (lf 16644595832) (lf 14161436819) (lf 14161436819)) (node (lf 137451504287898) (lf 14362001484) (lf 137451504287898) (lf 137451504287898)) (node (lf 139103053766813) (lf 76974940848136) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 972886377069330468) (lf 1958111) (lf 1958111))) (node (node (lf 85837127537679366701088780) (lf 1135020368882270286) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333745223) (lf 963880277192114248) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 134149546344456) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 8707836073776157229098) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 129755526299716) (lf 9463472261)) (node (lf 4093992997) (lf 15033171992) (lf 4093992997) (lf 4093992997)) (node (lf 51132995624981) (lf 122609103093796) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 9002956940865608237068) (lf 16577880275) (lf 16577880275))) (node (node (lf 79174300680324) (lf 117660831105048) (lf 8707854113463434182744) (lf 79174300680324)) (node (lf 101716973740181) (lf 9298275991627431346204) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930377) (lf 1004418178778546244) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905573990584) (lf 8707836061681529323540) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 98966516703378) (lf 1008913530995081268) (lf 98966516703378) (lf 98966516703378)) (node (lf 1515681) (lf 16912449620) (lf 1515681) (lf 1515681)) (node (lf 12987084341976450695256) (lf 828737101985251336) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3482023) (lf 118754235842596) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489035404) (lf 1117015865977405536) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118760746287240) (lf 1008926169741606988) (lf 118760746287240) (lf 118760746287240)) (node (lf 13282196226605860028488) (lf 801717702841630732) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473723) (lf 134152364916786) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 9003074065242245660740) (lf 11208351879)) (node (lf 16040452267) (lf 113255335444504) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 11140849702) (lf 1761367) (lf 1761367)) (node (lf 112434676543674628493180980) (lf 1062930883167944724) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11745222795) (lf 963877533110681628) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 123157382692916) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 1004421477716131914) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 990885382684229668) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 107214866579514) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926090784102505085681668) (lf 819754093328646196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 7231952413996934955016) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 1062940778772791334) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 98965710602256) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 122606687084582) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722712141) (lf 6789167508031340363788) (lf 62129722712141) (lf 62129722712141)) (node (lf 3244363) (lf 120958627840056) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 7969939306820854759498) (lf 79174032212100)) (node (lf 92487031319405306755432466) (lf 109961632350236) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116066455) (lf 1004413779524010034) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147507) (lf 7231952420594004721684) (lf 8121147507) (lf 8121147507))) (node (node (lf 10805715085) (lf 13423370312) (lf 10805715085) (lf 10805715085)) (node (lf 12416639157) (lf 119859250413626) (lf 12416639157) (lf 12416639157)) (node (lf 51133398229021) (lf 972892974609006674) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105000063196) (lf 491556) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10537361555) (lf 1080973872671359048) (lf 10537361555) (lf 10537361555)) (node (lf 118211393167559) (lf 981883680853753908) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 101166478721066) (lf 3522847) (lf 3522847))) (node (node (lf 15100813469) (lf 7600869285471334072336) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 122604942032908) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 882782497342455820) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 1098986069003108412) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p30112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204641988108f6321ac3d851d7830606da8eac65d23a70d8c734c7cd10bd398e7318e68a3a3097404f8238a39f1d7442f43718b2a0dc28e6c5e90bd615ea0a2c18d028909a6390826903d5472e03385ab0729472610986d10d960a3a071c0e301be009a1b1c34506c5471e2b6801b229d47168d9862a9ecb3d9421b844f08963a4a7b2cf65088a110474a4f659d66115c8214e678d9e147c37e442d86a610b2731ce631cce115c7b24e63888a110473151c3888a41128e0c457088a411a8dfc72b0a6246ec20888191036220c43c8829101645e40e18466a37b20d40d087738f8a1dca8ddc17d0d92104426951b98da20c728dbc2310639464e8c98f111caa10fc78a45478a5a151a1b7c04306dd130629c8535098146d625584a3092229aa8d9c6070c0a15ea6b9c82d10d321ac4344d2b8a5a07cc28385429a1f34ac6b9819b033a343a6b9cd35032e3482695cd2b1a2e06646b951b1808201fa717c3e107de38ba8d7ce9d20a610e482551ad9d8e416422190b69ecf0d1401d813322f60d8a216c647085939a67348f7308863d9a80acc2d1a0e110c6634fff9d1e40542218ffe885b047c21651ab808a02223cac7c30f2946a608a842ea34f004c00d807ea34b46648ce51a3808204f48d0c01700fd467e29c85350989467602d8226a33714dc29c8428a33316a42d2872084fb083413e519786a6045421651958da20c7a6d0cda11b4610e46d34da1889210fc6d05193a326396421d8e5ca327114c2218f38a3230d4c216518f8b3a01442dd8075231b21143a3c8270e8d462e020808484b3033412c51898da20c828c3c183037546162ec80a70475460e39186530dd541ae104804f043d413e2c185baa053184c307857a896f118425b435f868a0d7a723ce47209e0e8c8144e4787520e748354e2d89662ea2715c49f093212745d74e1d9c56387470c83e11c8d38767158e2d07be38728c0c3a90b060d8a716c3e51c5738b471583eb1c2145fe38a86bca2fb0f9c1f190568f9b209c3e6475d904e1d728bdc7cf0ebf1f0c3af4dab9b4636ac2208d848e8316ac3a051798946150a8bbc205068145d6300833d019a095a8b9c6010bc6188a8b8c52d0e5a15128b7d1510e4145b61a7853b0a720e528b5c163089e04ca3cfc8710f3d154629a82050aa145a606e8102a2cf161c2c49040a2cb15ec33185eca2c7047c21842d786760b5a8b0c7450f91457e0188360a2bb0d3c03080e707290896107806704c608928adc09d07ad45660c2818107ad455e29c85f3004e05fc0f5479991061e628aac52d0a8a067c8a9c82b0ed721e43b551518d9a1b2c2bd40c58ba2185a060c0c1001a03128a7c20f0449453604e83d88e83083c3a0514ba29240fc8a0902ca29345241f183e11c71452683d83ef1c49364e6bf8d9d07c2364a8a3c1cb01e54516367851f0dfd450e0bb84d4a2830fa41f08e12881314ec0738408a27f02741ed513da27a40fc1f68e38a27b0fac1f88e12a27738d485183ef207520c64198830a27301148748026a26f1b6489ac6050e4144ce29b86db0e4144c6323811f051506fe31b857b0d1619da0dec1bd03ae06fa897c2a508ae041c09a512d8b0a0852895c5a100aa0dea894c073224f1e0c3a2c8730e89449607e807ea2471b44390512182d6447e40488830ec1447639887c6a23700fc07e80bea23302ec0d481af03d5445e12a80eb0c3209d288ac6e30cbd1cd639a885d0cbd444e34c815705d51f763ee88710f8d444600a800d0105443e2bb856306e1443622281090269442e34c8157090944260f981d50a861dd44418828a20f1e143adc8490eb50db6023836ca20b1da4419886e828b1b3c273413f828a003c09f4089813602ea043c0890016021a881c5350aa143fe1a890fea20343a409d50ff8bb2029c1ec50fd8db20c7287dc09b04b608e287cc13b003a43a407f80baa1d3044408781ea8fc71f8c874834d00520dc401785951e6543c623f869a8f1743c43c547e381d61f8c01790f88813185420450f9805202fc04d90eda1da3b6287bc53b0c2a103276fc2471dbd0dae1a6836aa1b3084c16190d88f2714ec204473d8e7a1e4a87ac7910fb3209c3ec50f390e21f723e8c34d06e11cc639887d0a1e321c442050ef8ede1fa642987e8a1db091c77f50e7869a439a421c01d02851ff639a87fc8e671ccc42147a38e6a1e8a3e9c7330fa543ae1a6836e8f1b1e3443987a0a1d300c40178f0ea1cf165c1b847e3805e00ac6e447398e721f8a872c7290d55438e438878aa1c303dc3a8c82f0bef214c3a845f382a2055401341538bee15842f9414f82a6053c01350df8d9e0614273474180ce089a0e8c1d103961b1418886ed0f76220c43a473f8c021cb429780cd03f21514414882f0e821cfc40c875110a2135407983e90c45437604f825d047919ee15f8113051519d633d85630ce9436e25284a3091a29b286cc1130c7a0a2a77cc1d903be06ea777c181030a0f6a772c1db03c206ea6c7c39b07520e946c74ee39dc63be47728f09052a3eca771cee305560a4c1538eeea1af2634208898aa1ab060c18f4ee585320abc7724ef9a1aa3b8e77c829f056a3b8a77ccef905363eaa86acef11f4e0a8c7e650d3808e0dc2868c0450285433e21a84471d69433686690cf005600bc6d850cfa19a349c01a8d0ea19b00b401980391a21) (ReplayFast.packedGroup 6 0x19da941c80d10594a06366823aa4ff0934797527d9db209347cc527b84963cba93cc129033d49de3a89240a4eb206c4155273819e03ca938d22b06c549be2ff80cf10ad49b61e08408a4d7202441485468c83190434d526990621512933c0b922ad49960bf8181004d498e2f28622a4c305240b7525f830a06ea92ec7550fd9496e73381b924b318ec8cb47798bee1de292bc81b0fe149260c19188a3bb47740b851758c020334414882f0f3217dc4289175249203ca39fc17d0d921cfa92ac7150dfd1a463488720a4a70f0c928c60307f5493e3208720a49b180c12b524b83fa461a924c2490c45491e2dd92458e661e0a921c8310a8d490606680f2a47f1c6c135523d8a1a1c9c2a2523b82ea1b1418852398b9e08da91bc357205948d62cb90eaa46708b4188523180e203d28f9d1f30c4548be2a391dd02dd48b6023836aa4571e243e752298d920f0c26a522781aa0ff2912c50d23f5488e36d84eaa44304a40b551fb83e602bc8f191fb105e072c90fc5f701e54876343814d08d1486e02280bca4331db43b2816aa42f1dcc43f5215849e379a909c17d09a948463b887b2a34b46942a25147a28e068a907c59506d148360c284e8a41717fc1fd52098b560e4a903c1e10205481636184d4a3f707cc8fd52018e4a48048f141d18d8a1bb40e888750f32095a901c18f0db613a2313c37f08161c6c24346218c4e1c1c3105201905620bc424885123ff1bb43868622a3fb14848f851fba3c647e68a981a2a3ef027406151f58406153a8f9d1e90a8d47c60ff854ea3df45ac04151ed82ee1b0c20884d2a3d715148f4c83110a9479e3fe87caa37f1b0c26951bb87c63c3a8d7c543234b1bb48c7c849105546060ff9102a2fb052c0b551798e7620a28b9c09f014e1e4a870c1f9016643842a2516b80ae01640f551658e6e1dea8afd0e123c5215e07986230eaa215a8aac6090815450e01f80bb227b005403f513b8b1a475289ac6090c5544be06780f4a25b047c323828c8287002c00b8142a1f3011487c5119808a4462884c59322c943ee29691088e7f13c439f48898d0646fa443c3a3231d221610791a4910707cc8aa48819eca46ba43cc02d22d521de395917890e71c948b94871a27a44ea435c52f2375218e1f4917c90bb00c48c048598d9a44d212cc33d04b1214e1a2915e906714bc8a14827840e44b2410c03b225d1f1610890fa84af0cf412b422f841608ba1e9c34907a51516296854486eb0d1c1ba437b868e0dea16cc33b05b10876104821c8433082410c421b8412086a10fc209043d0856103821484ff083413f4361868a0d821aec34506b90d961a2836488470d2c2114377868e0dda1bcc34706f10df61a3837c883f0d2c20f44278696109a210c34b0841135629784d487f714cc1fd47758f8a1dd2086c7c502191ed63e287b48f571f143d547558f8a1d520eac83303a9201e41988068ee320cc3b847eb90661faa3fac8330fe91f0e41988208ea720cc3a9476990661da2004c7c300111e263e187888e931f0c3a447a78f861e9a39bc8270e6d1ffe41387fe90a3214c42847f390a61fca3cdc8530f3518d64358634900b21ac40247a990d61ea2406c86b1019212643c8876903721e440d480390f2200a3f3c8790fcd1ef643c87bc8f2f21e43cb4839910620e239dc8830e75206644188189013220c40447ef91061fba3ddc8830f751eb644187ac907f212442e48259092209240bc849102d1ee642487b89047218c41147df90c61f7a40ac87310291ede43987b68eff21c43bf472f90e21cba3fbc8710fed1c4e4438712907b2214389483b91121c4a41cc8810e2518d642c86348abb20ec2ae4837907215723bfc8370ab91df641f855c8ef720f42ae41d58efa07523bcc77b03a91dd63bf81d48eaf1de40ea473b8eea0752086c7570219002639d80088e6f1cdc004472f8e5e00228f2c0490fa10c3e19c830e86230ce418844d38a5e134a233c53108cd11ae298846a88cb14c423244698a6211a21fec53307f90f461a483d0884b0d2c21245438a5a150a29fc52d0a7d15062968540a19f113486751d1842247421b8c34d06e1051629b814486df0d341b7519d841e4672869c34d21a546a61a991a8a3c707e48b8515986a245628adc35122b5458e3239162a27f0d4489f514d86a24532895c3472255443e023910e86db0d341b650df8a3e437a206c53b081908d610882348473084411c4237842208da271c53709c50da61a6836887bb0d441ee43d786a20f5a1eac35107a919ee109867a880f14ec20344058a761012205c53b081510a61a98428844f083c1134223841e088a114c20f045108ee108823aa1bb084486e428784260a1a145c213051510c61a9843088570d4c2154221841e08821c9c34f0725122629c8488890f14e424344858a721212147c213051d0a261098288851b084c146423d842208f21cac34f07290e461a78390871b0d3c1c6438f869e0e3a1ecc35107b10f6e1a883da885f0d4c21744818a721202241c539090513ae29b84ea89cf14dc27344e58a6e1392274c53709d13bbe1a88eee8a9b14d42a6454b8a6a152a2a7c5350a9d472e1a791caa3370d4c8cd518584224612885c539221544c61099130a3c3012487351df82d64776416876590d61d92112c5ab04491dde3bb81d4a3b700ec1b151d98f66)) (q (ReplayFast.packedGroup 6 0x1fdc21284cd0a523bb636886fa9c9b0b4416d8dbd1c97167c95e4e4385720adc6e14dbf9c860a9415c8dbe9c8718bc0848b0d0746390c211845f07263882721c8010f12209c6e44daf9c7604242be80290696390c7a68daf056640826d7cf4d040e36bc036c06d0429390e1278f3480db1e1c3ae81331c8601b45864e43a6ca2c72207c5630abe00a4007800b1d5a103c72190cb1e96093c7264e439c96430c79f824f1c85392e2b0857d0abe00a49e58f491b5a392c15c8eed10021e2410a4eed8c5e0424014800d0016108c212845f099a0e4c1ed9071211a01440478eeca7974f2c71b4eed8572081c317810906961cbc004885b10023bb29e5c24f1e613bb6211865d08be1a74263440f8916103c9e5839308be442c9e793cd1b5a3bb486553cf9c9a348c776c1631dd94f369e68163049e35229e6ceed049e3d2a776c1090c5e108c400875f02660a4415282b905163bb29e5d3cb1c463c841279070a7974f341d093caa79b295c0b193cb9b5a35241278d22a79319bc37d53c7814a029c19052f58d324bd29e2c38d072a01741df53c3806a00bc68c52cd85864b329e0c01d01854efe41f827f10420cbc32f53bd821618cc21253bba6ce20ea9dcc6f9276f164c33c53b582c601d29d9c5cd0be94ec635a86748f4f09fc3d3877ca75f045409e53ad8ac215c433853ab82c20ea47b353a9801e007405f53a7802a02fa9afc03f26bd4e96007801d01794e8e1b193a1a3ce108a88ac4450c5e44529cfc5630ae217d29cec5e110ad4e6e039918d0b714e661de90eaa72f16742dc53958c7646429c9c21524560d829c8c57104794e3e1578214a71b00c41b1916100e54e2e01887cf0f921d24399807505ee413a9c4c5690be94e1e3a39374a70b1fcc40753838b2619c42b885eca703157c2b485f0a6ff044c147537d82964bac882d10502d54dee2e6914ca6f3164c37c8670a6ef135c214536f807a4dbc10a537580a201d29b9c03902c24c5a339c5710ce54dc6005801702814dbe3c18733267549c69388214a6db0c3c2dd5245a48a16e29b5c00f0fa1490e92187b2a6d3002c3e852478b0a491c41353678a6603540ea53658f021e1c397875d015a04d29b1c7ff0f0d4d0e01c82ad02c24d0a9b0c5cd227d4d7e040935d802a02f29adc59d06e94d6626b913ea6af11b49aac05d07254d4e350844f0cb94d462cb90d2a69f1ecc3b4816aa69b18ec338534b823e191c14753498c7a0a22996d32d04294d1e0da90d0a68b026c11a53438266441c413534187461674028837aa67f00e499ec133220e085299dc39b0b3a413a99cc46d232d4cde319810b08454cd60209333822a0502998c59706df0ecc1b7532f8082165c1d990eaa65b1974995c83f0f0947668ec8468a65318ec8d453278ea24c0a992c05b04414c8e3008622a5ff127c97f532186721b1441c524f8c8a493a98fc6c50dd94c767408fe505723bd298dc59706d9494606a9250a31f13cc361872703e648f419a918ea56307e406792b10a8d4c66017858f055e4c5e03a912704290d7e027803100ea45841af531586e60ee2989c18f0db6139a988c0d701b2009a987c2050a9d4c36278930b878641da984c1ff0a994c1e1019102a60b07e4939530383f2151a980c687029a0b6291dc337045a48ea97fc14b0d06119a97ec7890ef94bee13b864b05994be62c88362a5df17fc31151398136084489c52df891612b42588497090229628fcd1f90a853fb617b92de9fd70bdc0a4868505b138b67168feb0d4a432a716c6a10d523fb25e6c49f09562f32535ce2b14e6296c24d8a6a9c5738ac7168bd8a5cb4b9453384a114b94bb697692eea5ef461410884eb0146062411d8573004d4bb625792eca5eb055c244522f83ee48ba514c4f314514bce36191a4a5e307dc0b752efa5de2eac2588a58a5df125c24c8a5ca5db12b424a8a6ca5d71a0c35552df82924b7a974c17f036d40ce70e886320660fbc8444119823a04640f54ab98a12142c2788ab8a5cf12bc2528ba4a5cb12b42518a56a5c71424285850315652e4e0a4814b17254b8605a8a1ea5bf1cac0fb84b1245d4b760c181eaa5b7060c190526180e24982947c2390c1a4a3a96cc61501ce102a96bce690cb14aa60a692a8a5ab01240a052d381364b462e78238a59f060c8ca52cd8c7a19da965c1e123a20c828a3c1f10ea61dc48a352c9819e07c4963d23d258b1d44079526f8e5a07e493752c3829a1a1c0ea87b305ad1de63bc80f2a58300fc05d51798a5a12640a591790a8d4afe2c98672a57b013c10e521980e205ba5e1c6c30dd92aee90c81a695532aa455d851517852aa6286850915514aee38a86930d32465c27352b980820202958c3fb0fe620ba43fc50503ee4ac23d5c7ab10fd4ade0898286a56b055c24352b38a0a4802958c4a50a86463e8c786eaa55f07d493741d1845a07428d2c72723494ab61a9835109c94aae0c181b8a5531a1c16b52a78cae04b476352a5a42e068a951c7650ead48062f19200861f1ccc41b417982f20c3a950c7330f914a7e0de8ee50376040c020807b24c94a760238370a53743a40a05299808245ac0135297a2d601fa94ad18f0a854a4e06a822b24994a46021836aa51f17643c9528d8706101a8eec1f3094a04a48ee8d2aa51701040a05289830a14740dd5287831e0c7a942c5610ae2) (ReplayFast.packedGroup 6 0x33429f2c04127c7016c0424cd78a7214ec63691cb19ad4f86089828c99a714e429d859f0b3a319c8e58cd2a7bf47a431153dd9886092c65453bd899e4ef29edc63d02260b0c1464c8ba1b2322a64acca50536317464a8c7f05b643629ead3db0a6a14e49ea8bcea7b714d429c8bcc86f301542d08378a7af18cc211510d8c5e29c48865207808e0dc490353d589322f4a9e6c71d05e24f525e6c4b11799014e029872ea713052c0fb84990e4e4abe8ef8542a49b01748b652078e3214d429b86fb0a453cfe29c853b1e7d1cd639a87caa3cb157c9c451cf8a6a14dc9ed4f3f80ba0ebc1c74f1f8b2a4792069c5370a760f5c1ea800d0ac21f42068c0d101a61cba715c5390a6e4aba60bc113028129c68e7865e944b289460b8a6f0a1a29c260bc4f50a0229d260ac0d52499302e1d88f24980b45ec0984815896a20543e44c0182ee220a312d1e90c492ff634e85350a7212c471546a786aa14e429d85db182e160c79f93cd18262ff460a93d31e3e1a7435486a7180a0b149eb83630f8e438c9ee8be3240e302c8e58c011c960b4418352078f9e1d2490353dd858a079c29c871d0a76010418393dd05de016c8e591d4a7bb164c9665207a40e4dd278fd3cd18262ff49e98c171e7e160c78f88450f9a4f5c1b153d3886a4f6460851d5876a021260acbfd279a304c60b8f3f0b061c7460d86b708961a8460a829127a64f5c8ea53d38a7214dc316862f182204542184c1595c6301c15a8bfe97fb4f346098c171e7e160c38e8bfd007611341b187cf0f961d7c41f8c1518361adc35093d315c60adc60353d38d424f7c1488661026a0cdc6034c1597fa305c9e68c13089a305434e803b1e7e160c1b187c90e663c7a60acbfd00763cfc2c18c13089a0d8c3e487331e3e2ff401d8f3f0b06304c22683630f9e1d7c9ef87190a6a14e40f186a9180a305414882c1026604d4603831f0962127c1958b94982b301c60a8bfca79f127c5c353cd982e3cfc2c18c07279e4f345fe803b27a60d8c3e487331e3e1a749ee53df8a7214dc0828109020e3044601864708614f7601d93d306c61f3c3af8c1518360adc56c4c158b2619d433b86f90c7618f460a8c111806066c084829d02694f369e793cd0a6a07740f18537027e06ec9edc6f90a454f369ec8c11182e3cfc2c185350a72306c9eb844106c64f343e453d98a7214dc9e553cfa79e4f5e01e8bfea7ab1ae48cf53cfa79e305a9e9c4570886306c60893d18c76466a9e7c2910b0614d429c8bff042a1e0c9e6c733277e3c7a9e5c11508554efe34e84c4a6cb1ad426253538c62041c1b187c70f9e1f2c3cf875f277d4abe1a99162a4130ae410a52078f921ccc3e787490f8e1cc42ce82d900a216e49578072a22b302c8e58c00a19714dc29d908d8b9a0f5279fc5390a760e5c1d4839b17c6302c792c05d071d3c7e2c185390a764cec60591cb1802167c2dd839707520e3c02e8be29e3b1c9c3784efd8a424c22726c6db031e0c82721c0672411373e29685050ca221dc514cd730d5528965128a29144d36fe95085b89b5f1aa42dd4d3d82324642694c1d7240d34862c093529737015410d497592ea0a8c1528d2692eb34a415c8d3c90f315c411d485f8d6e1c6c31548018d9e138a3ffc4cf17651ebe2e785f08efb096c968475b8b9a0f6239ec6590bc216da1b3c569229d08362ec83da80db011c02180490b2e16541b3806d041a1cf42228e3a8eb30934706473d841a111479a820d088a093c855469f8a46061429545df8a4614ac207c18509d501b6207806d041b36d4757824f1cad06561518e7480db15842be855f0052003c006800b1b5e01b40ca8d4b1a22177c6a041958c5e04241a58207057202b469281950846109422f84cd07260f6c68d8d1d0b3a170c267855d1a4220fc3ad865f221a1b7c0c98528832b0ae44008789104d02b61278d9c80db18bc08485630afa157c6df806d015a0ae410a87810f0e1e143fb875d107e108c2128879221a197c32e845f099a064c0cc86df0d3a131c294824f217d02b631781090ac215f42af834b1dd2083415281950eba1ffc8868f1d074601445cd80ad0e6d0b662ce83a300a20de20cac85f0c5e4d4c32e869d032a1d643fb8e42832b217c317865d0d3e1a8c34e8f330cbe1b849a985df02120d2c8868133032a056c6e787fd1dd21e94106827d04fe0c243c882d90b3e013c10d855d04aa171411e8ed885b30b643d787bd04920c422efc2b7222a065c42f875d221901b62af857d00da18bc08485630ac20d2c7268291056e0ac4145873d0fb620044238423084a117c266839307b63bf42ce83a300a20de42dc897517360f0c3be85df1e511cf6168873d1c963b3c16d8ef09e3b108c22f83931e3939362af857d00da18bc0848e4d10b6217c3fb875d0846443422f8197161a0e4c1d18efc9c9b157c2be806d0c5e15849a9865d0d3a390c400875f221a065c77f4e438c5e04246e7c423084a117c266839307b6131c7a08f251e3e0fa41d18b9a80db04241a58207057201b26dfc62f021236fc7218dcf042a1e043c387850fee1d7441f8423084a21e4886865f0cba117c26681930dbe140434e8529098e39026e7ce431b9e393479f507185b6089a79fc861222a370a726cdcf0c5e390c084875f0e7a4434099819302c23704726828f1b8644540cd885b1b9a))) (q (q (ReplayFast.packedGroup 6 0xd8c5328a5f14c61f1c3e787c901a21d7c3a48733026201d42df817709ea013439690fa898316742cf859b0b62130462ecc4b17c304cc2ce821f054e328a5bec133055e087a260c1330b3a167c10f8ba719ae0ad465441338b3a167c2cd813318ca130465b85b118b62df45f893dd187e087c94e802f199231746354b7d8766010c9f145b18a7214ec1d6838c898316742cf8c7d0982115c2218b7d19ad1306260859d0b3e04cc63285b119ae1ad48cf8c648b6331f401d85b1043d2f7e29c853b17c2472c5ef45b18aa616c263ec59d0b3e04cc63284c10aa630ac10f93d9174e00f46318cd7088216c693885530aae16c49964c73a6560852099cc730b3a167c0998cd70d42122c38e86b70d4e299a639c71d091604cc35b86a727a9307e62d805b20e104ce2ce859f02662df69e88c6282671a9c29a8539183e04cc5c0849916f904ce64d86a718fa087c2cf859d17e20eac2cb86a70916154c2cd802f042a1e1c3ae874700ea31cc0028133185601249cc4c7d898216742cf85570b363cfc62d919d00b641c41688c7d043e042c13e87a50eba500c099c0390265307e64d86a7098216742cf8553058a087c60f803902124cf40b18bf11e7e010c62d8ca300b6092c03f80fd187d326e65b86a70aa6322410f4c95858a31fe0da813e8d4f16742cf8c7f19ae4f443538c63086a32da63fc59d0b3e10dc2278c7f18c51a9e2ce859f27ba4d4461f44c18b3a167c2608c6527ba30fc3538c63192a10d421b8cb726a2335a64ac59f0b3a312c2608c650d521c7435e8b3c992706d42924c89807a0e9493846a78d4e31fe9ec8c2a97d331f48e58c528d4f13042ce859f18ca312c0b2871d0d7a1aa429a8a730a7229b42468a668983167c2ce8c4b0aa614d429c8be91c5613045f886a718c6130c63f810908864eaa631c5390a76318c8e58cce8d4f1a9c61544c197d238ac2ce8c0b199e1a9c60f8c931912154c29a8539098232dc64a87870f9a4f9c1b14c959912154c10a821e89830ecc38e93310d721302649c59d0b3e110c2228cb72662335a644c039043d2fa62cf859d18961a9c60f8be90b3a33325f4c59f0aa6166c29c85370a76472c1c6916d1816314c5f48397075a005c0838161196e3d9c221842b18c531ce29c853b071a45b41cb804b00e92fc629c853b17e2472c5f446a78b3e1674090821f27ba30fc29a853918e6130c1cb86a718d6317401e802f196e0eb49978bf098bb0e5c2ce8553042a1e1c3e68c5d18ff32dc1d68ccc98bb154c29b853b06c20f848ad8c5c98e714d429c871d0d721312633cca318af14e429d8c55a396315a625c5390a76324c8e58c54987f14e429d9114982f0afc60b4c3da1c61d0a617c2bf02260d7e022814086bb00f4938421f8a7214ec61e421998564f74678853727b208646238bff26c247848e78c3f1872312c2c183df08760d743e390e30fee4ef461893db21b20d7c16d8c2f0b3e087c38c81e325a60c825d6c09b0471087e86c82db185e0b44109825520d6087c5f3804b01fa469ca04435f985643649ed93dd17fe1c640f381e30e3a0bb419085cf0f8908666158cf10d4e0d7c5d691cf0432327c1538cb0843347848e78cc3007a4f646818585174e342421a83630f8e438c8e78cd30e32078c658829b19124f6c86c832105a20b6c2e7809b047208646334bad98564f749fb435f8d4e33c42c28c2b27ba14dca0193ff26c22eb41af8c5d197200f421d83630f8e438c64d8c95194a0a6c63f823f21b231cc16885cf0136086411c4c9b854e32925d6c53726c213b4678858527b232fc66e803d06c21f1c8718bad19e24f6438c81e319560a6c64293db21b20c8416882db0b9e026c63182390b3e086612a8218975b326c1538caa974f1ad48cf435f899e4f74a0193ff185614d429c85370a76501ca009125175a2e9ca0591cb1e4a33a424c8cbd18c22fd41ef835ea81733a42308ccc9e4b14e429d8f24a24b01141da83bf00ba4492a04c0450e32078c08993db004e026c190540188765002a03d4030d4e30ac9ee93ff008a0a448cf86b50282044ca02d405052a0a9c63c5405991e0a6c63b5403a3c230aa353cc2b0d4e500aa00c43319811a9ea00869d27ba33c429b86a726c250123ffc43b07be1ffaa02c03d0b0a08543c387830f9a1ccc1b085bb18ba473c1ef8cd2a62f013c98b53cfa80a4f3c5265405892e12c45255401a80230aca01d1e119795006678858518564f649ee8537007a1a9c10a93610f0e1f341b08363239e337421d8435233e342266ecd0307be33729ffc6a718114ff602d8b7b807e44921e3c59506d90f1629b853b078e0f145bd4c018a6e14ec04e83dc95434f7429a85390a6e2eac5508ba717521cac60053fb873e0e6c66053f9a7ba303a8afc1f922bd4fde3538f1f18111e9e08586330f4d4fd600e800d027916de2ee85b6a7e718bc32e4c6b8a7214ec2cf859d18d54fc61488140a7df01048d08140a7db0ea44294cd58b3e013c10d4c6b99aa472c635538b87524e2a9f5c68510714fa62e7823aa7cf0e5c2614c3d8b3e167461791cb1879309e31e82c327711076397841d0efd307e29c853b0b3e167460f91cb184d332629a85390985317629c853b0b3e167462e91cb1991302e29c853b181532de29c853b0b3e167462c91cb196d33469ec8cbe98cb14e429d8c652396) (ReplayFast.packedGroup 6 0x61427346498e361c5c32491b297fb168c1c84bf98e3614e40aa848717e301840f54bef97de39e414d8e5a97df0acc14e8eea97d307ec06c81ea97c32fbc5f08be9074640f25f0cbe11afd2fbe5f78be11af52fbe5f49024832b065415082b91f7d06560ca8eb097d30ea41ce906497c3366c1cd8d8c97bf2b7c56984a115b122fe927828c917b14ec06e81ea9047083c1a785ab22a11fee45e88bf0af514661ef84cf277a146441187fa97b32f641f583e120092f667fc83e51fe12ea625285071d792df686d8a7321b6124c5ec42bb84f20aea550c60d0af5298e06692c523c5297e2f187250c450ff606785ff07f9137e05284df07b5211e04d823a8c5b07f41a0444f8872113c226862d198d1e96246886b24ea15023afc1f303411d160f981a28d4f10ac2b1936a8cbb18c413e45c18e5607dc93592fe8ab30e6c8ed408f811e4fe210fd3d119c9023e9a8821f09820d1c02685370a764fec2ac8583011e4f74615821927b219743538c131892342c6808c87040e00f431985c10efe1f1c1b083e122b6337a2e0c5c10b86300466f46a78cba023c61593d927ba15642c1821f09824fec3538c0318222ffc9e986330216118401e93a28d4f19740478c2b27b2087c260855906e60ed4615874509824fec630834727ca1a9c6188c470ebe1184319810b086a4e82353cc2b0b0600f43d287c70f9e1f243fb87490e664cec353937517f22fac23093368d4f1a7461584470d4e12440da8aa08f4b14d429b836319261a9a3a2c58309824fec63083470a6a14e43a28bfd27ca4cec42287cd0ebe00f41b184a509262ea23afcbe7188e10d442e4745898231841b993fd07751a9e21a84471a0519762608373043e023c6158c6121b20b6c9ec83b50e3a1af49fd8ce90a7232643548bab08c23392047c559043e13049fd83730d4e19741da808f0e8912de160828a811f38ac047858300760d8c3e5881709820dcc3af84b719c91d7e71585350e3a211a3a2c4c1043e1a9c2ac808f27f6160c3a28f670f4a0a846414745820a1d143af47a58982087c32e8559011e4fec2c1803b06c61f1c3fb8c31020e4f443d24847a5be296a3d2c2a1188e11849eb475f8212041c64247458a7214dc31d84308d4f1a9c32ec65d18c2087c9fe8c131892092c65646a7811e087c26093fb06e60ed429a85390e891976047821f09824fec1b985350a720eec32e86a70e8b2e7c24c8ba28d4f087c674465d843e13041b983bb011e4fec52b45598ab218b69e88cbe8ab31564260821f1982118404793fb0a722e7c26083730769156610f8cc109824f746158c0918724f6465f84610b0a330426093fb18c20dcc29a853927fa2fbc1dd802f17522e7c25284a3110d087e2ac8cbd098218b41d1865d011e310c10f8ba719311976260862d0746086467b8c43049a32a2316d33117e915662ac93f88b634bac40488648abb0ab410a455989820d54630837319924ff41dc4413882630c41598c7888270a8414e8c3687bb026c12d8234879f00041b143c5a6a2481a047c08f08260f149e883cf05660ab41ee8cbf192210e45d38cc087bb4f442218caa879f0f149e884130b0a130429a8539079e11342218d01277e4dba1e7c08f19790f1620980390b0a081c04784c1068e013429c85370a760f1462c8cc70572111465f835322c610ac8cd8c7b020a007400b856b0c5a15c41ee8cb9079e2fbc8ce82d1229e09f43d1855d04b6171c63743c5882600e42c28207011e04842608347009a14e429b853b08ae0e6c80a8c6d06a6458c215919b191a041400e80170ad618b42b882a107ba33841e2827d05a2089a1e7c585040e0d1c02882150f021cc4397877f079e0b621e2c7a50f461f342ae8361059a0f12209c08f082630e422b8c508827104c9e88c468827023c2218c38824b0ee4261408f811e158c8cd859719ca111467e408f811e0dbc674844f087233949e88cfc811f13042ac90d317ea048486680d306aa310c02883a309da0d1c02682070b0a023c9ba88870e861d243a28731108e1e0c16c837b0b72085424886830e520ae415982ad024a1aac397886f100e1164209877f079e3292047c585040e01340b1812b024608543c087830e5e1ccc2dd869d233e337c0478c128ab316c42ac8cec8b634f44676845519f9156e37d85268ab310fc67244c18a7614e463091cb1999087e2c282ad268600149b94133947e28ec2468a388263491410a40d1888a1972041c03f01fa020a026c59b0b3e1674099804d17e2493410f84c102620342260c59b0b3e16740268bf1249a31749268c1e809b167c2ce84c118b601340688133043e0a6c62b44c18b3e167402680d1026614e429d91cb043e04c614d8ca2809b0134353848b0b3a167c38e813118961af40b386a914cd04c6026848b0b3a167c38e813102c6130466b86b70d42290a260c131026618f426082b3043d13062cf859d02660a442cd85390a76315462d82db0516005c83841318b3a167c9ee8c2b187e044c02293f102650136099859d0b3e013466b821f056a319a068c5390a762fa2026c59d0b3e31945d3859d0b3e04cc0f385390e3a14ec6258b7d19ae0134615821f052a2f848e582ed21b2314a026c59d0b3e312c0b0859d0b3e2df466b8c65098232dc1d4803117be154c2ac855b0a6a14dc29d93d1233e318c34e84430212)) (q (ReplayFast.packedGroup 6 0x30c00e813ca8870bdca2151cb8252144c39384a5239521fe362832d10fd50dea1b8760a89b030471c48038256104440151838ca61cac8c150fb89ea05dc87d5431895650c2a25c5d3046d50c60949430a89304a42888abaa81b052c34184ab05f25032a18c1ef0e2e0bdca185447878641eaa21c72328852a562f28b6d02522a52a22c5e30bca2ddaa21c1ef095604a43289104a88329e4a1fc12915b11ece60f87b30f5a20c43b4886510ee05ac22a86aaa87b084c17753c5a78a0ed2957c727255d50ee0899346a8733934292543782ee1ceaa1ac5210dfd50ce2b585710c2d506e2998c910d92506aa18d1050c961bea929c14924a544160a4868522094a1e142928699bf0c7466f831ea85f062c11c53bb82921a149dd542d8e5650ae0a491dea85304a41ab8e90a84f15cc30b5425897e4c1a957c1f7094a04ac28292ae89030dfc2404c3983ee30e2a11c5c90bdd50860c18281063d507e2e98baca39707bc2a1882d10561d943b591cb02d5460e8c18542a83b1c5c37d480389564bfc22d88031015506e40d883ca8331c7c0d58139262207aaa0bc5c90be12a863088aa0a82b0a1418f54138e4619443554e9b9d7210d474d541180260084061540f8e3e43a409e540d82561954882540b808a04f23c6c78d04fd5026242848102aa0e42a03c353069e12022d7c5af0efd500e0058015280306b406151df894a07dc09491df1a553c86790839d1e2d4ffe0c2842ea7ef1c9c9fb53fb81d207aa514c72b0caa140c51453f78a1214fa9f8c6550ca62cfa8c1c82d105621a442486ab0e16460a3a2c7450a814bce24392f309014fb604f8238a7cf46442754bc7978e19545bb537383ee140c22b9372a7c7426c81c839b20c14f5e648925719354f560958a84a7a707dc0a493728ebf05d43b5875e8343485c0d053c98cae2b8a765c6571d954f0e329865115b11ef63de8776a52b4a5498f53ab8a1e0d5c0958657275605aa7ebcfe11fae0e6c7e74a29945214fa935c7230ca249aa9dfc50f277b0d5c1fb53ab88ba200c3b153a3825206929d0c51f2419441688286aaa733179c28a81a5242e1bc29bec72b0a8d4dd625c9102a6e7477c2a0536f9f2e0ea47c54f1d82ae0bba5c1d2951e392ac60a68466953b2e0c5588a9c9707049c0948b82956304ac558536b8e360c1435c4aef8292052c577536786061ae29aec1f703ea27c26a6c72b16ad06560ca8f351cae0a947744745a2a61d120d3c1a71a994cf671b86a31c75187e2da861ea66f347c71b83a91c251f663ec8b9aa65f1c9c2828542a65b05cc13b9194a6570f0c83952f382a210ba973c3570a223862972c149245d4b7e1409194a587077c17752b58292307a953c4e909c606248c84e478e5607dc72352a58e5a151a951c14902d5490e396853e9c8f3fac25892429b1f391c6c74f0b87520e8c785529f9a8e3c3c1d48f30a51316749234365807a0d92938d0e902b11ab634282f70d5949ae28786f0a4c30dfc30b525382ea4936951816aa47b046c0f5522981ba026404e88bd2242101a370c6e110710df62d0837ca44b063c0c3842ea40f055c17651f7802e02028f6cd9d214e0e8c83351cf895e4c0a5cdc5a117353e3e0ec84869ab7076488149759f163e3c1ce8d548387046421741c182ee4a945e141a792ea34e41508d5a834b06940e081a682e31c5c9e4416d82e2070c0b651cb839206828dbcf491a960ea478c449b8936129c530519b9466049c53f517994822d5c24f8b42a2db290459d84a516a12ede5db85e31775170620885c09e53063c1914dcf9b9e3ca478c83df1e89458e033914ea0d7018c83551618bc61794594512b8f1616e26a6c9751a9944963428c389b1f36a46c78d82a243019423a8392a22b327c972510d83ee12c434281490e56151c41687650f6221a460f816b054a1aaa15ec12b0caa0af286fc23921b7003400a8084a11f1cac0fb84b10a8d41c6005935c90a70f8442947d98f221f64895506b85c2089a30fc7290c3d417e0168d42a02b477c2a34f69825605aa7b3c6871e4b44842344eeb82260a2a73cc6a321892aee0f78aba9c571ad42654dcf9b9e3c541f28f0c9b9f0f841f58f269b7f0afc0db484f806201cc8b088528c3f1a1430f86ad10d2213a6c6c7cd18c534f604d80be9a17417c84783e31c9d30f601883a9009e335461e80729a1307ec0db4d03964a179c5ac4d0180ba0e421b0cdbf06c1338600a823899bf028c11c4cdd8ac6157c16d9071002e0a3a3d3c34b0f4d335e222910c99a74f4469e4ccf893e4df2661c531258533060fb91788a3310ec28c47a589de1e92644c583191130e63918c38997f13cc9794cb98b064dba65bc2ad26e521fe393887e996307d49304cab8a264a9a444c49711112df68da8b7c94c707e45314ca581fa4b022e0c4970b81157601c855c8ab3160c2ac4ca3867a4d9a64fc4b125cd326e06a9252992305f49144c85866e4892641c4fb23d921de296887698cf16446334c7d807a4f0a63dc1ff251131be0f9923c90bb1b648db4345868a2172636c0dd22a931ae29b90de98cf00f41b04c658b3a167c7b44c638b064fb2630c04723ed31761d3844d06c5316e26b83da98b307ec94f4c5780ba0ec48c54c558b06314e01e821498971a6495a4c3f8c7a0b0433b4c398946373a60fc68505ad304628e91f09803) (ReplayFast.packedGroup 6 0xe5c14880eb0e2e0ee42d190611ade03142368525289e13ac04c80c3005239946a98d411a96091c69d4d539aa616446c993929aa7359c11f8d529ccb39947878ed11e9316242c18f489da33b447998f23009e5182732ce650b1716142c5859120b53996a4a82150f0e1f347b183631cca110c7b54fd18b4a3f440fd936a9fa3083ca088bd314ae3d627adceb528693d662d2914e9ea33ccc1f08f229df7507475ac971282d394e2cf924692e325c40b84d519aa2115c2218fe89aa33f542228fd0812b0154104809522c934e66a88d2d1a62110469c4d519aa2115c2218da49aa3362c2228d809a9f110c79e497f801e4f0208fc11f27ce14924b8c55f01fe4dac07c828501d6354412f861512e216541df83b9072e2f4c830847508da517406180290b2a513c2b0914d0cde15f4148897f1a9d35be8fe84b917a641826a8c2850abe03fc9b580f9072e03ac96989711aa135ae317865e9aa319bc96985950afa0a44a278f509a9f394c6bc8d751a8235bc6b58d4f1aa2209c2cf8207069618bc2e392fc9ca73d647298ecf1e123ad477d4f59842a44a43c3804f0f9a398c1b18f589ea325fc6b68eff292a3d6a4bfc97f1a8e08fc6aa497f92fe3c3c7688f351cae3ad6027948a92ff44a411f804f1ea125c638b866f0dfa159c2b285630e3e492405c80b7036a06b416681eb022e053c14748fd827a0b3208fc6f90a4a13ac08a811f059922f633584ca89b71cb48ef4285850a22f426d88fd11fe1c5c37d81710cce46ca26dc28512e218243038717117a03fc37d86ff0cce4c6c75a84db17c125c6304860701fe03e498391f526de48b45f0428584da500c14288bd01fe1c5c536941f02e20d0437d836d060a0bfc3338a5b12e225fc8a2948d1b1e523ca04cb090bca2c524bfca5b17a62ff46c78d6292e30d041828a5b02e20db4a0f940928be25c44bf85e5291d500e1428eb5917a132c335941c850b0a1407f9307117a445475a51b58c1a44fc5334eb58e2e0d0437d86b505fe358e58b8b15161a29fc519943115d10a1607f854f260e48b407c82850c2618549b78be0850b29b407f854f0a3622f49169307222a03e45f085a302e20a149b74bf99f9e358c1d48fe0917b18a42e485f10cde1c5c37e80ff117a4c1c07c826d2369136e1c68bfd1d6a523426d8bf8a36b18a42e485f10cde158ca0f834105fe46d4a41536b84c6088c17f8340917b18a42e485f10cde4dac07f88bd0a9e132a9b7c71f22422ff4a0181ea917b09b4a0f88bc95d72bac593861f164922f613686290b9217c433784cb23fa513c1668277059e0bc4276929d01561c5c7d588bd05fe0c840b99211253f4a7c9b78d54a42329fc5198ae9162e4844586529fa92e08fc94f54979ada40341d48ff29a27344c127824984923b62689cdc90486344ca4982431ba552560279128a927013c2c59129805e44a410a549187fe0312a47cf411f3f3e7c11f9018a8db084ca36548d97fa3ad400b842ea27700ec22b913aa8d70b0437d46478c8e51aa930c0391a59295e38b86fb02e2498224dc49b14ad50c63949430a8131c5c37d8171281150d638b86fea813199c550474583e61d12914c4f5176522f606e82030a3622f40814a59826e50623dfc72d14b11e6e3df879b182947ce7058f8704823c1a5d5ce39201e09147cc4ba58022007c0614a598bca47ca52bca5714b22e942498baaa22b1c5ca1a4eb58e36168ca0492ec850b183414288bc94e71c7c0e148bd8c1a184489f9229080e030c890800f1179299675a84411d2d296e88a8baf14b629942538a72890f121c535548b88ae4e32426c7e7109947a68f48620a913044c09e4e23873a388a142d42f050a084c5504285850a50ba8ded1bd0a85521e39691f2975304a45d4548183de49e2908d2b503de484493c51b5836a4924a4050358cd61ae25e6c3b9077e40d42624a61979a46d45308a64a85f46e4a179194a90b07640f281029913112c64454838a4a513c72694818c2e0b328ecc68523b2307aa3fc71f0c2e43a416646ed869e0d341db41a18d8a05d40d086ec8c2f185c147547d87ea1f9c41552618cce40a27edc3e31fb540d62d19260a06714242a24e1d881e148a431ce1d2066218c1f883ed206944b689692f4a8f7044409e520d8a3a4832a3cc4f7283551de1598eb0a8eb3f843508fe4a8e73f74a38d09f0d46426aa37c8490dcd51b630b8026a8d7047c2174f8f9f1e440a1bec05506f90e2e1c58068975f44545d784b309562e8aa34d039213a0f8483a529587364e5a3a2c1750e8948f628692949b7f060c6df831e8c2f1c7c08b923c8adf15bc2ba861694db0d3c53654679f7e0a6c79a54659dfe3eb41519010a8c716541dc50618b460e525e7c37f09892e7e31e828a94db0d44a138a6781ba101a52ecd9720c20e8c84d4a598956127c5cf4a5794ae29642488a5c8937126c24e84b309522f3a24dc49b14ce123c536545f9b2e40e41d4909aa5db168c1c64fab8abe517a7d3c29d1f5539f67e68e7d054a3e9a45ec191117929ae9768a6aa8c30f8442747ffa0ea40e484887ff2131517e2b08616a84f15b4a13545d8e3e516e04c809703d5516602380baa8af002c00680e8a8ab01841c854538ba608e2a28c50b1639327e05181ea9453128c5144a61892e29825e9c00b002a030a5d7cc9f17a612a45d7544f808a)))) (q (q (q (ReplayFast.packedGroup 6 0x18a4390535787624d5aa55c68d0d6d522e02e948aa953005c09e54a78766021aa52c00d00fd528e04e8045017d528604e80bea93f0ae477d549d808a4e9409e549b81fa4d7aa4cc05d0105523e04e8026a91b025c04e8792963f14cc2988b0916360dfc58f43d18a6614bc2e183d0a9170ebc042535b8a6614c49ad5489902e12d28f3d1e7290714bc298810908414e2e028837684fb18cc13e52bd8b3e013c3e3938b21c64af2941d2a5250611a28b9c60922e64b42a3fc51b261d51b63318669154151ae3478720841b029c10645ab80ce16aa790c68d0d713c2e008801f017d3b9e77382b9054639ca6a2cd451e163c826a4c9df00e228b22d5c5ab072135166a48d4307363512773ce55054a3b9aa30d24f05114f2632893c8a8bb190c31f8720a86310f47884f3988823ce25dccbbb16da194c5dc542983de07c44e654278c7218dc390541983e20cdc05781a28db344fc36c85d90641503e36184f90dcd500e09b813901c5327664e81eaa23f04a4249816b223e119a9f3c68b0d1215ea9efc3050c594f1e8e686890cc61ae29e0c0e70c2a48fc204521983ea48629d0c6cf0d961c5425e86b70cd24bcc1c29150a6071cb4981539386fe4b6203cc2f122ed01de33186b6800301e40008076a4234844586536f8b4e1c8298dd3f126354dae2ca90eaa17310ec22890b8a6372b8c59e865716b54bf62da8ae0a5c3083c135523fa30a09aa883d23f05dd04be01c8215220e04ba95ad055087e411a90ad21508094a1e31d84289d933b2482e52278abe15a42f75215872601843c95211967a16d459d41c183e20cdc05781c0a40f01241b551f38baa0f528b1c5cb0bdd421638b862a811f023c67850658b22110c084933ea0b7072c1fd502596922d542808a8a9da3141c7684fd59f9e0e947f04c5d805a3172444c4ef11113d262c88f489f570bdc95a4f938db64a1a7adc603244d3bee01788269c831b3c9d04dcb8d32481a6dfc5ab22c510761a5841c9adf413472083e3210903160628eb49a270fb46fb411f801e005c04240c59ade047c3058d1314e6031206cc0d923e535be314811e975726c44dc8411134d047e062811f04da344c539c0fd14db03645d548fd91fa40941cf903c91fb0e941cc90648c3f028c189811b0321185e81c83ed1c650a1600880190109047e08f861f0b92031438b871b282e158c2b285670cde09b410082ff1f56436c07e80fb25a20a147338dbf07b629cc30b92fd090a0b3409c85f2850b4c1c062905b0509047e062861f260e01ec03e826d04020bfc53680fd01f63d2c6b78e7f076a0ffc1bf86f90e2e505c2b18567023e36fc30b947f059a0564a0c411fa82e158c37c85c90e2e23f4a17946d0316047a47ec61728fe23f26b7c5c90e2e3bec37e4aeb9e5a38cc1208f928e3f22047b2844d086a3aea30fcdcb0c3e1be48fa88bc8c3f17240628dcb21b6485438b86fd0a360f6c290820323a609b42768d6f0916176c178871f0bf20c1417f85f101f6157c2b18fab20b629cc53382cd224209dc0f5817324223d6c5758fd516762bb430f8b3c9fab50a41ab92e11fa9484653f8b09016a484297ec61126aa299a90acdcb23d70c1426551d380860dc2894cf810482380a82dc041281d3b6e2d183ff1a0137b602d8f589bd30f7c7124dcb9b9619bca0b4dcb818a03ec13682ff04020ecc6b7848b0b921c5c2fc86fd20b614846df851f289617c42b18a731b962ce458e8a39167607dc3df4dcba2523b5c6f48edb048a372c2208dd09bd3092c11f8de9088237b2894cff3222a44a478084411e1144a61208f80a22b38142208e0ca0b7031403e8a6d076201ec2e48f4b080e17c42b1905b281e0b3282dc71728da4f1c30b4fe98b2200f49c94fd59c3e36cc70ac4451c2936f66de82451d993b5e7ea8ed69d9342e42218ec89bcf08fc1258de69fab08fc1258de29a9f3f546a78e609fab110422b8e589fa3163401d845723a619826b7c0fd018b09cc0624d63840645a257fc17702ea2bfa5bec72d27be490a2d2c5a50445296639691eb0c4515be2498b4084932df451c8b3d09622ce20b8d2f5098903160628eb481b30364121921481b309246e440c5860a0bfc6b7817114b20804062810322d215bc06c8bfd1ac60da45f04d3b8b0a0e8c028912894b3296475a4d138e2e174ca25946b285d29660628d3b1a5235bc07587170df60b048ca826d28960e5c1488d13175515be0fd94851a52040c8b48d090376036ca13856f14b13dae1258e329eb729ec547861f15193d2e7d594169dc307cc0fb8a1e9a37346c1cd8d229daf3b5c1228dc49ba7092c11f8dd29db73b8476b84411db505160a2875a850b1c5c37e82cd050a14926d2c4510876369277dc66f0be13b462778a889d6b08041a04e838e2e1bf273fc595282d015602a91649ccb3ce472e84451e8d35be06285c904da08048b48fab0be1354e1a7834d077134ee2d2820126d52f362c68f4a818b09cc0624a579cfe3a142208e8292e30b3ca4482c8850b393430b40c58e2e3ad406293510df5031606283bf050903164b890d31df63d6c06281ad1d6a44540fd89710cd6199c14283b914ae34ec2ba8bcc9a7713141a780b7017207ec1c380f922ad295e1a7871f0c2a036c81481eb003211d483040c592e23ad47ad8efb174a504452b941f0cce2a845e98fd1050a) (ReplayFast.packedGroup 6 0xd3c1a88a66a9870d441a994c28e3f122c38f556d83f203ca3f8cc9b07861fc43f383f4a58b07e49628544a4eb17d48a541d1865a0742641c50d03e61c9c2468c8324ea150aab5d411229554fe1a783512a7d55561369554aad3146c4005567804202faab2c2e3044d558e0fc8a58aac317c48a548c19182488c458555f92aa4bd44d7555d93165444aadd2f5129553de1a6835122954c7e1a894f6913b178c98f489391264bd444e555983ae0d02aabd1a70dd9270eaab89bf0e5a270aaabc7290e5626f2aaac34d069e469c5f083b911fd554e1f09076aaa3234c97a88dea59302bc9645257860a45da400c35106a62002905c5ff290d235e46b85130a1a269246bc8dd0a0a238a452c8dd114a235a419d20b24ae20caaa7d1f10179553625e94078d1a501aaa5c5650ae617d43155549905e17dc982554784a24c12aa2c51d2a8542b634684bb280d4136197931ea03b18541a7835101ce10327d0c1df03b206e27a2d0b308863b0a76fc34f06a218242064da39a6240747c282431e0934c66988edf1e8936161a68353215a41342218ebc9a6308fc1268fa0914b22941cb801b069a004c446808100e234c46968d85088634d2696c43f087634b2698c34d06a634c46d184531b01550e0c292acaa83143c27b89baaa7f1824202553b89621264a9d89a90d1a2682a9ec34f06a605240a59538aa77122c24c9407134143de07390f6aa73253c97a89a0aa6f1b4437e55358c8610a2882c65109564412a99c4bd295554c62f08a58a04b3f9479a82a720213c1e2c985f09d1b3a3478382b920413b467689024aa5f1bdc390418d82ea142c19580b5031954b6820952b9d62110c84b552989e22b7226ac3e309a92ab6278850b0a062ab28d2c50d03e64692a93c4c30d794d562d3868d26a932ae58e8b2915aa32ac5404ee78a12140c59f47379dce1cdaa92c5c90b961c82a91c4b102920bdc97855218a0a2ca29fdd45b27f52e0e32b84a51705128e56f84a315b12e0e2828b82a613128c51c84b116793cde33685989e2706d498446738ac219ca72dcf131e6e110c72d448582a21212a8fc63b085d3c6638d86bc8b17162c7a48f190afe3c5a861c6630cd215ea73cce79218554765458a8f0962287aa8dc68d0d320c1aa8cc239046a52262eb831e9bbb377471b44858d1a12129bec63104fd463601b83618b06167c1b0435d8b220d727dac60920c101b61b5806d06d13c76651879c9b5f17942858a58906f07e49be47d78d323c7239bcfb51e3517161bf94bc882b167c6d7408d80a216741a5802b0afe082c04685c5106e1dec3e98737082a4d0239ed18d0b7517662ea84dd07b516de05385d90471161ea2e842e884752243eb437b89ba47ca003c4610b3a0d1c35084370c5e108c003800506f61f5c39887d3107e210441b85b70cb1108e317859d0b0e118435084230ff21fdc399885b0e7910963fb8424aa2f165c33c5387a70e1e1aa86c63b2637135c217512d85224c6a889d12d22254e762b085710cf11a4629c8690903f493c14747f38e4a4e721fdc3c30d9205f4648950d103e07143f983faaa2b09848a75513a59e0c7c36a867886cf07ec0dc40f784b60d9c3e240f181e2071407b5511867605243ba550f83be0c7aa86c54524ea1352a85c4bf0aa154263f3926d07e9505636a9414aa0f13b498755058da21bfaa81c55f0ad619e2670c223044215a4670550186664802a7fd1e923c549a63969268a9fb0614720851f0372528c0dd41c381ce51740e14c9f846a027c64f54fb85fe372aa7cc3050cd61afaa7ac3030d1e1af2312c6010e5a189498154f18e5a45d49814d5189b210a252bcd5114ad22de13688b723fa09cc07e8d090302060c11a815314d94a469e18ae4978f53d471d4bb997724f245e34ebf87664a4245bc1ff0a6a53c48bb80fb05fe3afa45ac8b7116a009a5eccbd9201d53de1a694eb229509f6085827ca37746ec79154f5a0820fbc8554ddda07a0fbc8534dd99bb211046ee54f38b9a0f6aa78c55129e201ec25c81ff0a9e06ac29a80fb24e153c629a81ff0082153c0d5916b010949c693881eaa9df15d42b385f49fb737dc7ed8fce8af315e41644fb59dce3ed41508e9c979b160c5e654ed964e16d45924bd78bca179c5eb54eb8ae615942f652e184224b82857c68f05d5414693281b69d7f43a49454e9b9d363afc8288443215d3a6e74d844d08724122a74caa3177614345da54e784160234397405584120152a52c015294931ce2c78c731ad53f0637c8e0697071c9c5c14e779f8239ec2208e769f83115c2218fc0a9cb06140ff851d0371538e27c886aa9c3206c4055437a86e05aa8fcc6130e4106360f991f8831306340c4548f807e523aa6fc6cf0dfd53762c985eca9b70c0c31654d990f621a4a0954d785fe45daa68c18f244610b4a6854d58fa2452aa69c18f29a31b6c18f54b3a9660ed2a67c5930c5553361dc84caa99707640db45798ace15e433854c98b2e0da2a63c1ab027952be1a88593295d52cea5987d08313062401354c5880a101c38d81e50911530e36784eaa447063c91146d7860a0d02369c6d30dae15eaa60c6090f2552fe36786fca97b037420550eb809243aaa5dc397099552e60088023027952de23684d718b615c421454b584b636faa59c043077952c62e585cd09c552be2e6857aa95b)) (q (ReplayFast.packedGroup 6 0xd441a9840f0e2e0d3c202489b90ee07dc46446c986a20d4c36086c9081e26ea39fc08d0e7e248a3e0c6030c02267ca9f89c48ee3555449a473f83261cfc27688d70a02144c4d192ad03ae153a39fc73f11761cfcaa4953d03de05d491d87c10ee2328ca0c879b932a55bc44d473f865e247c0c985770aca02343388025069a004c1a98651027a3ffa312c6250a2a14444d546259326144c4c4418d9bfe0f7c700408d8c4a0234ab4891f091e240c489872b03191896046835318d62332188c52d069e0d4c660955c811b0234987808d23fa1cfc0be86c90c4a22844c888d92a7e261caaa8927065608b43cd8310914355540108309004a02348fe819123fa15942b9834d06a21544a08914b0be245dc10285350aee006c010856d2a7e09cc31480e92a5e07ac17284770d351896276808d23fa1cfc48f834f06a21ca44508625126217e42ff84051329189648f834f06a61892498c9890d9214bc19c8021069a004c1a78351107620e4a0d87c310962654909901d14ce24ac05e91412645228648f872909da02348fe873f0d9214bc19c834f06a20d4c45088d91d2a24bc41d941b0f86236c43594c511bd24be1a783510bf217fc20288da9143186404691fd0e7e247c2b28573069a0d44aaa94112ac22282494ce132a7638c2450c72909da05f4364852f0672009400d802100260d3c1a883532afa249c45087c310d6262c97a94c5116a252c4c381ef27752286394834f06a655f441d889f8d061a14aad898a912715942b985f08e7f268c046834d06a247f4470832b131a504428880b522963f0471d834d06a637fc2208e04811b247c046873f136e2634444c48f04e6227c40d883daaaa24ba39fc08d04e61cfc48f9555120623ac247881b112120de6e98dbc903707e441b80b324ed1cfe046898f134a13dcaaa89312a7e4f5c4cd469f88222ac2312c6830d0a54e21fdc5ff0c02253480e8ea4811b270c19c891f069e0d4c921808d1312263c4c8957d131a2264444852d09de1b248f189291315023648f834f06a20d4c1fd869f011a269c4de89b9111253144d8408d87f61a7c80e89c30672247c046852f0d92189482d89a5126212b44508713107a13dc06685f710a2206c311921307d203cc0fa88c28c4b1b24297901d13860ce448f848f069e0d44278853f106218944d0883a8c4b1a0c3428ea50e7e224a046c339123e123c1a6834f06a20d4c4d189b7125e38a444f85030a5a14fc06686250c0207e45318829105e29643cc88390bee0fa41f782570d8e03d4811808d205d0fee4e1848f069a555493185ff07f6268c4db892f113e140c0fc92b114c629640559140a4c726f44dc95711265490eab7869f27d6555492185ff0c0624ca921c9c3091e0fec4d189b71372140c921882f10a2498a714c34f06a61a0c3428e28a7d714cc4e18339123e123c1a783531312263c4c8957d131a222427786c91316490c494d2f510524fac4a543fb925213c41fd49298672247c82d947913491a7e4e18339123e123c4ca899b133a2664296888909de1b244a6853f0d0a20c441d86012aaa24a2271c35106a613ac34f84e2aad73a442208eb0aabf0d4c7535557827a3ac2aa8d3792a77110471d54f1a16a415c22090c8a02b07dc80a440d869e0d44206546f83de07d44464eb3869e0d4c3418eb2a64307e4a78497d86a20d4c41c93210d8625f2902c08517c11fee2bb85650ae615b41a783530d061a143fd92f5115d416e1a783530d061a14aaf47f58fea1f0c1e1905b24094df6298852f135923061a88353118149a62b28573069a0d442fa956a929b0d3c1a9894d25ea265a449c34f06a6224a821c6851f564df43554eb38d0a55d2752c34f06a6249497a892c9d2b0d3c1a986830d0a5542714c9ad25ea254a4dfd46f105522aeaaa88aa936710e4822443388663a4a4d4d26910a926862fc8404881b03742064983867a5554498497d936e488c4b344ad8bfe18044cd901d1261123e2568eb3091e12b2463c0cf019a55ea247c8c712fa22cc24788ba92fb124c24e8976918f410c4d4848b2a7512b64d0848b280e3a5425688c71c5225f42588982918f0d341a783b5116512b62459407095a12bc25989be895b122ca0388c3095a231a4d0cea5135e268424585770aca15cc2b687fb095612a44d989792a775094aab4ea5934215dc2b285730ada3a92821c49f092222ea4d4c9a90926231a759ceb3134a54ec45d4eb3891a124c4614ea5894a1fea74ac48b069e0d4c6adcd5b090536160f18720899f0d341a984cf1b0a10fc22990428a9b0b140a044cf869a0d441a98e951d4a3acc75e84cf087615328eac2e900360d34009834f23a9314e2c88c52aacf178c84e5549aaaa24aa829c18306350246aa4930280a7024402944278a6214bc2135031aa7e17b2722c0090fca0f4a2a6c9a310024ab4aa189ab03ae153446b4e178026559a6b7c34d06a2391482946ed9ade1bb481883e71c2d55fe39390faaa1f05048584e29869a0d3c1da46ed87be0fb471442e9869a0d3c6c786ec85cf0a0417482e70e2a543a376c6ed11fd214e2c488529c8b39141f19086aafb18042ff957b924e40744c3507f869a0d441a99031088241faabcd11d06c542c61a683531eca414c760cec1088642c2abbc7150df555d64ad92f5136955ce19d833d124955c627893d6aadf) (ReplayFast.packedGroup 6 0xd3400992f7282202d46f183f7048e068a04ac91f011a0d4c1a881232446259c395848f121215dc2b2834d0ce2138c4b786c10ca202548204123817a0234a9f812311720f0c4604123923e02f4a9f835b1212048c37683c30b822532376c91f111202f21adc9b70786266a091c91f05ee1a1405e861912120234247834d069e0d4c395853f1fda44349e9882d00d6048c3d8886905d2410c35686ab09961e842c0844508ae0e5c3999397204d02f6484808d123e0d441a9835b12d6488c4dc86ed138626f405e8bab09ee123c1a6834f06a20d4ca62899d078640b429f8d730ff502f61ad835306a202344b5922313720d3c05e89b1298a4cac4ce47fb869e0d4c97a89570d0a123c462814905ee4dcc35540bd923e24241ad808d12d60d4c1a89223137213dc05e86ed137a201c0c185770aca1fec3389195103b30fc31648078d060d4c1a892231372123c3288655138a250436892cf284209dc4ab814d0d3e204c40487b510520b5c43b82f103da0d023fdc353212d1bb605e835306a202341ad896b2446242448f85770aca1bb45d591fd0ce2271432890968ddb0d6c37687fb13391bb605e835b06a60d44046896b244626e4484848f0aee15941e186ed1756201c77e907f0ce2421a403c3c3069a0d4425c923713011bb61a9835120e502f6010801301860d6c47280b506b60d4c1a8808d12d6488c4dc80bd133a0f0c40389bd11ca24242bb834d0dda389c7089551229502f61ad835306a202344b592232ade2394010801306a602f445180b10ff62eac71847fb869e0d441a994c48ddb26e427b848f069a0d4437687fb25ce2eac25c8980900f0d6c1a98351011a25ac91189b911ca05dc48484f7123e123c010834d002614f43958d2b0a4a20a43f788071266326c4ce956f017a228c3fd80b11c32110c441480786a60d4491189b9203a4c344ce435b86b615942b9834d06a255823e0c3e320811cfe1a6835312510d6e01080130186123c1ad873f1c2e03f4174834f069a1484a66473f9212247c2bb85650ce253ac39f86510bc242aa39fc5770aca19c41ad8909011a0084009834f06a20d4c4b792230a5226ec98f81b50e7e267c53380be8e7f0d441a983c320fa3a8c222907286b724242bb85650e7e19c4a7586250bca0d6a312c6250a1e1f04473473f8aca15cc2f8950510022424046896509ee224c39f834d06a20d4c840904507c242d239fc909011a20044b284f70822258c2f283510e7e42223fdc34d06a20d4c840904507c638f239fc34f06a20d4c1e194c512c11b2638a86fc8b8f140c27b89b686b70d341a994f086b35364935408d811a242204ac50907c226fc9fb408d92061b242bb8565011a19c4184891f004a006c010857306860d342b6834f06a20d4c328850f0e7e0a3caaa823d0452025448f86c912061cfc1ac8309004a15dc14786510aca0234338852b0ff60d341a8835b0b8e06d416647fb92060234364891f0ca215dc2b286711039171e6858e2f206e0fa470f435b8aca15cc2fa4359923e023436489030e7e49a4aa28309004a15dc147850f0ca21594338801b004215cc1a1834d0ada0d3c1a88353100e1fecaaa823d0452207404ad08b216e41648378fc31f463ddc319810b06b20d6c2d085c7012920762b28573069a0d4493a8025069a0d4c9a38fff065223ca403c651069a1a0c342883c8ff70c240128577051e143c32887230d8a123c1a683510c5a0bc4a09886f10ce201c42486e70bb6452c1668121036a11741f0908a8e7f240c364850f123e19442bb8565011a19c4012834d00260d4c40e873f2a8604f48d6473f8ff620741a7835325ea1b2448f87230d8a1cfc04683391136551446f8531114220e42fc892f2a96239244dc34f06a64bd448186c9123e19442bb8565011a19c429584c5091e35bc0da90b08ff72074364891f0ca21cfc74a95450ff6416a40ec2d112061b2448f86510aee15940468671069a2074341883d9c5241041a8907d0aca15cc1e183e1129a40c4855481d92061b24287891f0ca215dc2b2808d0ce215cc1a68351103a422c82c83e10bea432240ec34f06a64bd4364891f0ca2240c39185770aca0234338834d0a52148c41e931f036a3ffc194862d05fe24ec40e893c907b4df439186c5067254fc44d8999135a228441c8603107922863288723091e219403c92ea9137143c3288723067220744cb941b0c065554496481d8a1e1b141a6835106a61044a71904b210620641f088750dcd204617b8c388ff721fc3fd477185e218b2364c08d132602341a783530ee24bd44da873f11ce247c4d587c10d9226ec4358411103a203497f88c88d9302344d5873f11ce1f041a783530ee24bd44da85310d92247c7598339091e551445089c1133e1cac45d47c189da550caa047718e7e023447389ab0ee22704aa289932a82023439f88e70ee22704aa289bb123e0ce44d586c912b61f044cf8993078607fc759848f069a0d44648881d101a1a7c4da9375246e26123e0c52f1d66123c1a7835106a64074a9f8935138a1f04394883b10221a7ca6289b48ee3023439f88e70d92247c75989ab06720d3c1a8852d0e56235c4dd84ef113620a441c85f90ee210144cf48d7923e1cac296808d0e7e239c3648eb30672123caa188a109da267c45dc53f105220e43b8c6030ee12286046873f11ce))) (q (q (ReplayFast.packedGroup 6 0xbc475a402185e23ad4010423d869a0d3c5f04021a34e0082114d54d00a9008624782e905e2008404ac0552aaa0252046c1d90681008617895550c5a02340108055097e12f4a37848f11f622444858909122623dc47588cd0a6203340ba85072a2220d42a04021804202342b99555047a006c0098081069a0d3c47d88ff11d608b44ba42098f6e1e0a0b8c5e116f902361789555068208040b8808d11220334475417180aa02561a081d9238e048a046c2f12aaa0234316809522ee2374ab9894f0292244c1a983512446248c247957f121d048e34782ec817b1c9c2a1409585e2023402a835306a2488c34e8025069a004c1a7813d012a0a448bb81230a4e02f40948e971d423d1465c8e5c817b123c0128013027a02341a98351244645dc29384cf00aa0d0410081ed2aaa239c46788e111c60824446932f097a20b441488df101a1e64208814b08ce1c3c343825911a6085c173409585e202341a9835124460d3c04a92f5017a04ac0128013027a15dc2b2867912460d341a986572ad63aea05ec94511a224f449d8c8322ee24fa04ac57705e202342b28679004a004c09e955500360d342b68353051608a4731809505e60b4c4688e77025239ca04ac577004a0a2c178808d0aca19e4009813d12b6234c49b8657025239ec14a8e60811b555401085730da20d040eb8239064101561a183cb119a24240468055259e09dc454835b123e123c1e68095017a123c2bb80250aca004c1a783530cee050414581712161025604680550da20254a10894a879b07dc395868502921eca046c095011a257a1e5c095011a257c1a983512446247c1ad872b1152123caaa83430796138c4d1953d125643ec06680d50f350f2e48f835b0e5622a405e848f069a0d3c8ee806b299a0ba21a1d5551152023448f82f105ee0be41a188f686b702f404a898e82f714bc1ad4123824613bc28388e08247238c27d89b6817b0254012801b0042004c45a834f06a602f40bd81230972356a0bdc34f06a602f497a8055012a023448f848f0aca257c4c487a112961b440bd852f06761a140a482f711b207bc094817702d649343b087ad05ae09dc18f81df09121c6c206898701aa55544934123869e0d4c05e92f500aa025448f848f024614844c487a112962264a3788d90a5e0cec0a482f7118e0d6e0949436824702544b9801b002602040918055012a02340128565069a257c4c4889902f601c409e82091a5a04a469a4209804a004c09e88a482f71b4429092cf03fe060c37e92cd0371048e02a91fd024502f602a91fd017a048e04a88d91312009400d8021002622d409e81292abd02f604a835b131101563e087a100aa170448f86510e46189429985770aca19c404a834f06a61b0ca0780bd024633e443a83f9113e20e2091c34f20d101562e0891f0ca21c8c02a86250a6615dc2b28671091e0d3c1a8812302f6260c82d895511860bdca09886520fa41a41fc897c82f7170448f86510246006c2b69555045245dc2bb85650ce202f42e185c1011a00941a68013069e0d4c8209069212e459c7b88443041216847588141057e0a443d38fbe82470d3c1a992f50b8d0156aaa8055091e247c2e089230a0a048c4158849105a21a43fd872b0a7a15dc2b28671079605eca0943cb80aa200404682f10687471c47d82e711e505ee1a7835325ea1c2c37586e7098a1cfa02ac08d11f6123c48f85c11246141409188310e561894299835106a6488c02a833b0d0a55540bd883b0d86243a0bdc60311d501561a983512446254caaa85770aca19c43fd891f0e56248c2e0848f0a0a048c4158849281e1b0c41487ef105a201441888350c4a14cc00d83430ada0d3c1a995730452249430180d524a23d6c41d83cd079619f4341867f0d02254424488af028e07dc3ba84d102f6116422d8f730b1200ec02a4801891e247c2e089230a0a048c4148799105a21a43fd8625011a15dc012835106a60a44aaa88010516201c49289492446254c8c788d32526414a403c68505ea504a400c2910a7a0d3c1a992f50b8215dc2b28671091e009400984c52a1d1fee48f85c10ca21f0604a89928f430254046835106a6257c911898c8e7f123c1268f428ddb104423381c9237d189604a834f06a20d4c2e394c5130d171e2e08095123e171c32889928b8f17042bb85650ce202541a9909706b70d6c86b45c1812a2622271c33d2a910d6e04a808d06a20d4c911895e83471a1440841238e5614fa04ac095121215dc2b2834d06a20d4c8169073024610ec83e90770ce21be47919003049a41ea091c34d06a20d4c816844120e502f61a8907c812b2424046891f0aee00942b2834d00260d441a98095017a488cab495450ce225bc3289041212e110caab40bd812a02f4a9f8909123e15dc2b281230ce2068c328835b0042004c27191f52a9d138e1a683530a5206d4a96435b869a1f0439f41a393760f0c4cf4123812a24242bb930f0a420d6ca7b81a326f20f0c09188e086b71484a0841a3817a54fc29088db121215dca7b9379024702d439f40959212025427685c71002189204ac909011a247c247835106a6048c91189670e5614fc415876b012a31aca6188d502e607cc0d183e324f222c20d1c35306a2488c0468c6b11aa07cca6181730d9e247c395848f0a7e20ac3f3876b06a60d4491188d50036) (ReplayFast.packedGroup 6 0x499a3e0c01324c91ede00993a08f67004c9e347a780264f9a3d0c01328051e6e009946c8eeb004c5504649802619223abc01318b11cfe00993108e3f004c89c46f1802640a2377c01325311bae00991cc8d3f004c8d94681802645ba33fc013221118960099156837f004c0df45f3802645420a7c013029d171e00985f2804f004c013457b802615ea2e0c4fd0bfe178439286c30fea21f437345a1894a3da2011d3cf15c500460118011028113460f984d0899f0cdc2674463865a118a2a6c0410a9915e62c2938e8aeb190c6a8456d8b222f322b2c5850ab901de344807681c7004c12a827101c5150e25493aa83430cbc0d044d18e4e48f2267c0b527310af68da94bc84270be415e42118c76334a012c33b1985007e13884cf045a08447c0801f0c3209c42b385750422134400f86190426084401291b90ace15d42f8895d0bca0844799823f1f31007e00f8213042200948dc827304e2159c2ba821112d213462f8822d24f9075606e8792803f223c012801f0c5a0bc40fe94fd099e09c419e80cd121a08b4192852f02fa23bc1fd84d1114e23d448d81f5029207543ab879d04ae1c1c1e584b123fa244216ac0b30bca215a05dc4b1211e0bdc1e5882c803f232c1098211004a46e42b38575003e09cc2f88ba511f20cac06c401f8a86084c1088025237209c400f8011112a02ec16a4543803e004407584cf017609c416ac22d05a9138e0f99170899f084c1088025237223e216ac2110656378405780b5112d00962e085670aea150c13985ef004a24842f184e30ac9009626785c10ace15d42a182730bde24841098211063a1b04829802504e2180439285e309c609c419e8213041e32cc7af8fb105aa243446588390a0221d45e144cf899e168447a44cf8b82159c2ba854304e617bc26789590ada178c2b244cf9242159c2ba854304e617bc2e082130bc6159426784d105fe15e22b2c271042215947c345c18a8609cc48a45a18426083c108831d06361c5496145899e9e3b3c1218f5e8aef0cb41168f868ae707f492f456d92b20cb44a34565845a23e22a1c92109c6084478594ef01b1138e1098211066e0cb447c9053119513469ef8213060a52e416344cf899e24e41968942899f0ccc192896c84e323a4138826d111d09c613888e909c6133c482826f09a22452271c27111d2133c108890504de24547c08eff0482090c93744d1842213449378247049a3b62268c211048a092c76c427184e22442174cee91dea0a5c72b427191d224041378271099e15d42b385f11e16007c1ec801129a909c62ba84cf003e0f642b3827101b64b842f8871709a22e9490691fd0aea007c1ec8905121a0ba4a2344d18aea159c2f88203260e040c75f914a899f039c30a92e0895b5384435448f878620ca233c7250bc61ba2231c725113900960c7802488b7183c13544598de21c0c377440d8962460a1fdc2ff0c590fe638a9559063d0f360098d29017249921e5c68502921d943d8886902d63eac355812125f50d6e2368e4286a70c7c18d83518bae2eb21a7c01323890d363578720868706d404e921a8647167c2c285ba812b00ec04a42e9920224542f0892084531c6c35b41998d1616b207ac03b02120256602836281033d94440871f1d810156701900b03323a1a012c21304221b6c19140218042359c1d18ffa80430e741cd8d74803734a40db4013881a0fe4040802100aa1a7400d834d00260d3c04a8025010a357c6b08d3f19723592012d555238e0ba4012822901e902561748025012a1cb4040802100aa123c182830325ca24da012c3510102015420684bf127e0c141e6835100aa103425f8229135e14c44d28095095a020449f898305d21864010848f0aca15cc1a6834f06a6009433585ef13821c942f18fe71fb23f4c231844312fa1d840b6402586a2015420684bf134a020449f8021004a0d34009835314ae4f7c09e42e986a2015400d834d00260d3c17488c3097e02141ad42e9810222b402a82e911160c461828eb485d3025424793211155073e2c68362810322a404a848f010207dc95288350e5a0ba40e681c9039e05240a583fb0f7e0c42174c48f00420f34917408181020ba414880250026050422c42e99152123c174806b00aa501c0409555238e244c07ac09500420154247872d25ca48bc0a3814b12a20c0c091408180aa123c04084bf284a469c17440818026020400d80f506850206247801b00260ba4983808086870a4402a8025002642b425f8979116625dc0a0834302560f2c4bd4459934a04ac0108055069a0d4c7538e810d6a55aa1a1c4c30522025430c8577004a15940099569028222cc4bb89850cf253ac4b9812b0bc23b2a11ec72d202903d6042823c812b0f3404a891711ee1164448834311fe22a4010848f029248640fa87670bee03d489780c71dbe241a1a1c095079a245c47b834308b30cec0108055091e0d3c6368271120e23ac29980d5081a08a4a12890b1152244c0a5868725e207dc48487610eca202439d882d0d3e05cc997890f2986248a206c34f00360d34009920511fd0f360358d5307990fe60358d52879b23fc035823c87971044aaf409580aa0c0c04a435b97c222ca1a8c48f23a90966343869e804300841cb801b069a004c1a792048043096401088b306870d341a791a707710b9e37c85f484b3)) (q (ReplayFast.packedGroup 6 0x237605181e691b71a3c9b3463983fa475a273c3d907ae175427345018b264edc9ce86370c72235c2f74007800e140246cc007252d19b6003866c9067001c41948d7800e52b21a6c00706992356003946091a7001c9fd48d1800e54922c3c0070b0d233e003952e919b001c93848c9800e4a6a462c007193d207e003881e917f001c8fc48ad800e22fa442c00728b52166003945c8e7b001ca134721800e47ba38fc00728d51c760038be88e33001c89146ef800e493a35dc00725b91a06003871e8233001c08c456f800e1bba2adc00722d509a600382688a73001c88c4537800e216229ac00723311306003888488c3001c340444f800e44da21bc00722010f1600390e8843f001c87c41eb800e1c820f3c00703d504ce09981e71672126459a41e7894a15ba0eec00703524402069c409251d013655c88ac800f034c674919f0d3a01346788c0b199a001c0f38cb91885034e6788007074a034c621800703ce0d72069c00706aa10dc21a821e811f12945c34007809a32f40218371197a013479f808f0a721c74678844f0d6e130467e8ccd19ee034c672839f0d42160423080071779034e65e808f01a633b49ec83c503b9130665e8ce9089f3afc026444b807e03f4209d13d017d023e65e935127f101365fa844b011e01349e6408f8e3a112c178804d0d7614d429c88c4809b013422793f8809b023c2098ce91886079c8cf8cf118561a7402688ba882714d429c8397098633a2047c4131886112c0b3808e8897310c5fa802f0896079c678804d233e33241cb869d248d113e0698ced0a6a14dc649444b99d22fd464c88cd0896130438e844f18560b1435b444f889e058c51c444f8982113c62893d1058a311c21c8c2a889f130422782c519f9113e209871d1856058c04786b688971c7432586b6886f113c21b8cc7185a10d49ec8d06886f113c225843719a23092260c69d0826079c38e8cf10d6e01349e8854d188e23440b184390981153601792468983079c5244413875633c210bc02f262d023e0f38cf1011e085c77d4293949a123452541e3832e29e20eec1dd03c606dc0698ced0e3214d429b855a843315ac33b4217a24e0bb20f3c1e708260a440698ced042e08646218ca9056630ac9ee854d022604fc0da8c028433104c14880d319da08645f68be717d60acc5f28113268e4f745f142198432085c0f384130522034c676829309824f746158ba7190e50ec60944c1842e079c29a853905664d946564293842e079c29a853926ca312210cccf1042e104c14880d319da086461888d10c7a04849dc82930afe313a10cccf10756085c047804d08260a442c282930242233c10c84c10b7621048718e4b05a2093464544c18a6a14e4530429399e20eac260804d0a6a14e4615883914c21cf210bc21718a232d41598413191a30b4089829101a633b49a393dd1835085e10b829285db00bc02780748527104c63c8c370572308c089829101a633b49ee9347180d085e209829101a633b415a82b71862307408993dd268e2ffa0f4c01d0475079e10b871d0d720a4c29c81e903ce14d40ee81e30492131464e42178526104c63b81e70e3a023c10b82ed21b22322209c29108260a7414d88d181a633b461593dd18fe2ffa209c27708260a44467cc2301a633b49ee8c7f180d232e95e834485270a4c4658c51055630da465c293055e0a9c65a4293811e0a4c17888c885270bc438e81e7042e0bb414986b9233e0bc438e81e7042e0bb414988cb0d76233629a853904910a4e17890d9280a30c41498c36919734341578c48919323244658c21054e308a465c2ad0566323a464cc35183a0aa461b43658b220ab41b2413b808204ea1b2c3652456314a463cc530b2248ac1b248c5849233a2461ca85167213d459b48c1819e17fc2f18856917700e492348b9801a00740a048b5905e17dcab640d38a6a034c45a8b228f7b1ef491948b58a6e034c58e84ef164122ce4578bbf178a13e45da48af915e14142778bc09163052c80a48ad915a2aac2798aa4915f2eec2798bb2915b13d42868bc090f721ec283922890f72a942778aa287e315c42b185f081a7034c66d83df197a0fc40698cdb07ce4a7460740d3a196034a260c04f00a2130229dc00b274d0fc60698cf707ca336a069c5370a76456c069887b198a0fc4604487b87d60fb460c478d8d0e4aa41fc84690c661e345cd41c38c2a14ec0e148378a3647d23e1c8371e9e37541208ece8ddb21f43e1887b101a1bb21fcc68715610bae17f83f9011a0baa455c08d215d19b601f92968ccb19b4332857a915322a49848b3d094a290a454ca3f16a612ac59c48a79b7e312a452c11305860502451ce4d051d22860c786db1c9a0c7c2db889fa262488a44ec0af258d226e75e90cf1d2d22663b594188a0301945f841c18a02070244bc0b1228d22569b083db0baa1bfa449d1fd098922460fe818518d6147c92d488f81ca009a446c0b91a11222e36786fa9113453491147f589fa17fc3fa48818e4a17845e14875a22616ac6e5486b83e636ba426c71b0d7120f62f293bd109a188a41dc5092a6116fe018934100a21f6c3988749108201d4255933a8b7b16fc2a985bc907300b49da48338b464dba408d0f5173512b625682588027004c86148078026523a369c0130da5062600981889003004c82847fb8026) (q (ReplayFast.packedGroup 6 0x17c2636c00f234122c64588c6d1e2a0f9c6e24c6d87be0f8c6e648b19b8e3c341f68f26812b0e9c04a46ed893222c22d0c4f90dd903d622180f4868f07dc2d04053868e014a624c7231891200600f8800984b07bc6124c5d8b4e43c2410c03b1041220627e8880933b1ca44ce44b78c7a12da455c3031155316601e92f897e319145f84c5189ae15841ed801d0ac610ba627c5eb0bd2007c2bd4c4b869239120bdc1ef02f5312617b9104986b060ca894c258296447a3abc01f0ead22ee2cf88ba955f309461a8aae988f01345e04c4381d2079a483c907263930e64639038978341dc71a83e3207525b621f896d2095121e2458486809b01345e04c37803e1cfa61ac5110a2a2f525f7cbef1d163c0c1508fae8c2f185c84c4c318e02222c2924c2d862a0b32615cc2b1a3a0f846924c2b87de0f8c6ca496ba35a25ac8e188e0984b14f4555d2e329d214142838aaa937f1c9c4df854492d3366481d83a921411bae34686bc8d2317ac37585f30d2113464b481ea865f0cbc26844c1841e1c5434984c0932f1e9c4cb8c238de607aa610c0b70172009a4c8c18513211fee0aa87fa983b1b3c0f547b38f6624ca46fc1ef11bd306e09b8139004d26466c2818313211c160a581f723be04a43828f249833115c2228ff49827011c4964c0f91ae23442c986f30be919c69cf86708f671ecc34590349817181430386651099302629a8222980f1f5c6df92f4889f15a42b8869b089d26064198980914f229c3eb4c058406040a601c01f037606f402087c097ff06242724bf5849608fc6f543cd803e0f340dc4bf1862e046c1474bed9be63bc41208f7a97d717ac2f487a7123e1bcc46b41878642061c47f831c97d33e1470382411e0919c62c9867097cf053c01381e702360bba5f2c94d03cd2f8e1d88198979b164c5dd4bc5803a1d6a5dfc2cd23ae0a3a5daca3316322ba45698b13161a05249574aad8e4e46ba27dc87b177e2ed427d8aa690f72ab443d4bc397862a042818a849787141ca284bc1969213fc5454bbda2e64b4400a839497771cf43384bab8ca22c325d4c03b1b612e9e021948a92cb1a544b24b87a37637225c1cd131fbd2ae67be8df504823bca538c01f14e12546229895095633ed4a4649c393863b4a526ca4d1a952a962cf912b1c9527164e28243049a3d3a525ca4b1e652a868768243049a3e02538c0130df529365268d5694cf3e5c1218f3094cb0f14a054a639c723ccc125900e94c3298452b8dc894c3093c1288efe94af09347014a4d847e35da525cf99047e403a524c4770989273e1629346938b3b341238ece93873d4c11f8f5e93833e2c7878243207d26f66aa82431a8d26ee2eb82369373175c0f549b79e5a42741278e32936b3bd46fb824f1fc526561898994936308d44a688c4935f2c4c5198499161d2456003891503cd26b60ab86991357079c18c8d8492431cf437782cc920f248448382af1d61269e0fa89da934b05249a78fea834f069c69c8ad8892b28fc24a8a3a934727d40388b169343028c11d499f96021b145aa499d8e561c8c5ed499b82c241924ccca33162629fc5d48b0c932f1e9c35b47fb816e1fea4cac1e7022e23fa4c9c6db1e51264646886dc931f5294968498d88ee0ed24c5c5930ce617ba4c4c8850185261e39e92be930b0b74145494d802a25324c1c859232110360fb840c9303001c1c9497d80c608824bdc69303d525ce4b98d1b0752388a4bcc3b9077e12f483049779b920d7470942278a6a089a4bac1f303e227c24b9ce0f1c360e8c68c496f85c607aa4a8c951219125b622988e092d7238422b91ac92d31a4434a857a92cf132c79084c292cb0e142d6496383ee2e0a4b0c0131099257e7168e7892bb110c22b8e3e92b721644acc1192321255e6d98dbb088236da34bc83307211a4e34b86930af51b4e36984e9831213a24aac5d503d5254e35881ea92a3115c22a9056929f1a6c0f5494d803a0562151c2a31be1252e98784c4804b05dc01249498dde19ea4a3c47702b1251635981ea9287113c11c4941a19e405c2298e8a927f29c409a493d8bea1b2c2bd491f8f4e1ae2010c021123e3fba49dd33d1bed24e637e87150b5a17ca49bc8d1119e17d249ac3b908ea0efa499c9270e2a40d2498c09b06a608d22d4c5a92ac924be468857a925b0264a00492b82c22892493c66b0df524960f0892383b606e241cc7150d711f3e0d981ad03cd0256226816318ba02543e780050e9220e2490c9071cad0b9e2c982e6923f40041d48d68920324048084917808e02fa48ac475071d244e027859f2735244644280be921f1af435f85930f4d243607f80f903cd242e485890d139604b44e3490d825204ac4e9490b939e280409389d89213045c0ac4907855a0ac479a49058b1e00e490444838b8e120a481cf2d213e0a8c7dc4495892a1264519490185723a1a47fc6ef051523f636984e891f723ec15682951ce923ee74082a11f51062e0c58187004d23e605283da91ef23f49f148f58e7e040a175ce4d0c8d0a0614082ea91e70eb41ad44598ca2144c22c40e381c609aa031c06300be079a306c1e122b23bbc306840a91d70ea41ae48e980ae14e2473c31303cd23962c691da9043115c410917b039d238e21b81a903cd238647088e31d76114474948e3887610f474e48e194ca3b1a46fc4ab2441) (ReplayFast.packedGroup 6 0x237604f88dc9817090c7354be9910a486a58dc113115925e600789828f6711cc6f14691a6263392026d1770099181684a84431d5d0d3e71884431b690cbe2618697091102365788adf05e628fa026c04d011a1ecc0268e09003e09bc6de83410c5a075c1a785db0c522fac6ad8c0b10721814190832f11aa3b8c2958adf1d162b942848be88c0b09cc91c91730b6e311c58d434f8f660d3c137804d0c0a29b464f862a8c0b18b413990710c5644d44bc869110890d863028718869f013400f836117d601341a7836186c218b46ad852b1135181600f86050c0e25821b0c7b3009a007c1b08beb069f0d3c678c8390df50d3e00f86630cd20d3a1b0c62d0c320d8474583331651327ea0f8a608f671ecc026808d811a048a607c3810712130a224c793089203941c94a4da9a6148a1b0cfcb1f8a35741d483608f67013400f87b304de4f7c1a081d7149a303c79086b910721a243458d5b19e20c845de85b707722f846238b08981f29340268dbd18171abc6074bf59b1a2a0405789e6949b013400f8c0b0c5526f64de8a4c871705541c548119fe6400c1f0900e871703941c5437990220de24dcc9b9108d2bee28489be919702841ed4691a10a2f8489a8696809b013424ec4cb1b79013624e83bf1d7e0efc7528ea107720efc3148ec70d2209cc750862d093a3634060826f07720efc314939f15f617d464f94cf17820b3c67885b726723934465804d1b1a2fd46e64afb8b9a14ac5e0432f96462ca4540832f15f5232e46591151bfd1a4675083bf0c5213141dc827306fe1a443168b1a979f2f3c3ad4ec7898a1a4600f83850d213aee05081e6893b12747508ebb1fb6226c2e68c9e9bbf08fc6ef4c9f877e18a400f8ec70bd61bdc64f4ec78c5a14aa75dc49d072e186475d4ec186622a02745ce8b15c9313e39e86f31066313a75fcea505e93aee7f08fcf1eae46346fb4b1b9636279c5918a8125922ca2759d2db1c9a47ca70ec46f1c393a966e584c49d4724244734ea1893a2982737c29f056e39ba1b0cfcb1aba3f147aa803106c13a76a0f862a9d2f07e40f989c69d2b0cdc1968a7c9d273cec2218e5e9d170cdc53c4e0989163862465cdff1c1237544658d169cf715043a8956d260a03345634e79966a28e424f8b3c9ce721642144cf185924dfc16742f585ea33c217ec00b0725082617e82090429391672280b501662762722caa3015e2832717c9e5015e29fa70dc4a71c3538a658a85e31631386e5868a3309562c5a253ce1b0952129c5214e1b9c3628e2713d443162d388e0da80c09c3712cc59e428b99a60a2a70cd1771b7935ee1d58d7a846708cc1354e178c2a43dc073923e9c23365c796909d29263db26decdbd1ab626ca707d2d115d538163d7941704d5363605a80b313a130f666a8c3d0f2202cc6c64e019d6a03026f5c0650b8e24226abc6151aad37a613792d096832d045194d739ae63e7c12682431f0535ce6b98f409aaf039c1354b4195d20bdc58b449d84e6355a24ac9af092a12bc24e8b4099c3096c6704de383d620cc34d4661801652a2044c0450cc202226f0c1fb0205374e75a82749b8f334c147466181fe03e4532465b8cc2155432d4dbd9b7a22a20e0c5e30e4a07026dec6eb026536ee1378dbe998f0ad47e3421f81f2087a517c59307e219da17accc714860bd45174cc785f2331a251c4a315c536ce04d8daf84be514a4d4c9a90c4136567bf8fe304863bd26bad1e9260535ce76e82471e0535863ba81d4908b3584569421b805e0c8c027859f10822114871874704364c8403944678666297c38684669adf1804a434d6994662c4c2528b0c9acf28fc2508a389acb12a42578b389ac328cc1798ae89abf334c1464d5b9d6a355e31680c09a070a2c89884849707458468149b39e5a38cc125900891372e0c7e744498eea1012219d0cf11361124219489ba19e26cc44d494192823fda645c5711915354e8e486fc9aa33eb41508e869a9f3cac2218e569a7f0cb45564cfd856a51da480c9011dfd33062cf813097832f0467e8cc09a5b49ec71a48d9808206c40d588d89a533cc471b824f214d2ad62558a3a944f2ad42498a2694c703f4530ca6114c534766a78f0e9a373ed43154d13932206da686c6f312f5342e30a90609a1308342044d0784b629b267ec3ed1bd133e671a8f2f04823e5267bc1df299506260c484ea882700fc2094cf195c62b3c17b8a2c99db14a4987496d99a6009a4b5c273193a054a4b2c9650be523864b588e108aa25b233fc6f30a6a19fa674c68f0d6d17be2c988d10de617ba672c95507a9336e62d857126352e7e5cf8cd38236045c0f34cd195c64bf45694ccda9da2c22664c95507b5331e1798af4998b50cc39e49558ba225522eac5d10baa2512661c4d70855330670983e7205932f614f82b51dd1328e81e8ca320f109a645f906b04d1089e38f8226996b007c230408f8926023a659c5d70ba6254a656c68f11a1324664885b6991f00f46474ca9a01638d40cb8eaa99470f8c71b4c478a56480c6234821a01638d481d8eab214a20847dd4c9f89a2131264ec0c5119d32662ec81ea99270c4c9c8828e99234b6487f4c2d8bae30b411d4ba9806e2ea2647c035007236ca646c7150d6d20860cb88209917158c2f74c878eea102a641c717081531e60f781290a26068263bc59311a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e0e9f48244979f4fd45e74f7d96a63dce57882f7147d37961258ed7047e0f7c6f249a594722bb44f58b3d03ea2692616c5cf285e48e2473c8e71ee6078c1f882cd1efa1ebc2ca83bf076a0bfca52898f067e097c12e8c2d27d23dec6f1831308ff11fc0f348e783c60b347b9938107e23df417f8275067e097c12e8f7b12821a6c23b88e69efb054c1f881e3059a3dcc17f8f7d04893dfe9748bbe9efb4ea40609249051d3dee0f481ea9a1334246ab4f778dee1ecc4674f73859e078a7b8c473077109a647c894d29e5078e0f18269027d128e53c832b15a1078e1f8815303c63b7413489010182128c2ca8f578f5e0912251c4a30aa13ce63238429085e1f5c13081188947030425c842915b20cd65fa895683c709a40608335060e0bd40f1433584ea0fc448084a304d2030479c833f066a3d5c2628aeb0f5e09742ca89591ed3020456c4f579dbe1f5a79cc27504d2030470c84c51b963b7e12d8244866b0b7416f824504be097419a4e978b9e48e49f6828b285d379e0fb8e96848b09146f391289dbb146ca5f4ebb8166274a133c26727d923e647c8ebb29e53b267648edf17012d769d4862d12223ce413a426996ba09a4763c04527520502134cb5d27520fc40a982750c5a4a741838e67085e3b1c0ca82690a423b72134c2691dbb238456c42698c5a0c1c0fe81ad0dee2b6404084c50fae1a641344ec78c5a0a3416e8f570da254dc96587ce9ad7140ca3e854696bb054c8fe815303fa53f46b583f116ba1b2476381bb11a223e42f8859523522e445e08edd16d92d760a9862d060e09d41f88f1f0dee2d747b487d7098a39f27b4d3e11eae0b749658aa29ad735ac183862c9db3111480342459b923b641228efe9ad733dc6bf81bd07e2054c31681fd0c7206dc6af827503024fa488382e304c6233a663c4411ad50aae663902505560abc77f4ef59e3e39f61da83bf00ba46c2194c329160e0c9c5484daba8e61a94a3a4cc7a04a331c77a46a58d4a1aa48544d819b0236aa14bc2971cf9078e7408fc7120e078c6fb49ef99a60a1a4f6c9d113de27844fa89c913da10443428c24956b2ad45a2849314852ad62488ab49ecb07c405888569eb70e0430884049eb3060405441878b9643f40c38f5785be23427aad2db28713c6e78d8455087a3a9a6cdd0a50d4242822d8c4091b7e366a24fc49f0d06052c2d88468924700cc01c8dc880ab248c02a4f539cae3cac2228f349d573c6c84984451d553c6e7589097087e429247ed3cb030a23f278bd099213e10f48484ebf801e47da2b6cebf0ada3c6c2c08f16980707f46014f4f81c2102a61ccc391e5919062d386408333066465a480781c2201c2034ed183b6440a73aced1155d227e7488ead075234ba144c89f0511354603080e89247066c0ce8db48c1b102c306892285373544159829b1ce906865728a7915b2144c516943f15c6277c53c8ae515a21c8c0f881a09e8f1c3452c4aa983fa200245acaa916b502ee0fb80ba87c73fe41f190048a7f22d429f496592ca13427a1c72b0d553d0615f94d29a4f00c401d8d26918710b478582cc90f72a8c33044f790f613dc4614d9b880e10140728f5891fb465c9e5856b11f9310e236842c853f018c1708c42853b0a7414f8eb09aff07840ed81b697bb517c5ee83a5075635fa5eed03d074e366a544c2dd05be0cd618b8d8503cd0ca619a832894ef2a2453b93d71505267614e8e5686530ca453e46e58dca31ca447c99d0e4e1cb45ee40e181c2223a79fd0a920820ea46cf4cbd92024f845c8494199a6207a219c43312812f162a784c4828b05148464bb3885246445e292a6958f18042ff8ac69763073c2c692d6972332f4a324b5d84c20b84551c1b10356079a506c303099500965518b5d141a2ecc5c88bb1285203340124f39a0d6038a794c0a90b8d08963a0822512f53c9e84c909f08a240e276ecec91db93c9695b867b1e47191496d431783ce0c5c6af4f15829e0bba739c46d1ce53c3654b8b6d09fe2dfa779c6cf2a693afe2b6858f0b0a41724b2c71712c917065718ae515c22b5c56a8add278617026d2cda51d7e3bca785c859232d3bc685c8ef09dfb3bf4289851116513bf6548850f1501389e5748b1914fe389c5194ef3a8623c6a778d047087a41726d2cf471e723c526c5d0c720aa11048594d819b4a360421e8d8a9ddf2e142798b7e9dbf2dfc2788b6c87cf0f9c1f68ff0971713bc2828b8a9d933b245b884ef16e52ade885824889f73934323831d0636190c91244f789f613dc2888ab69dbb424c852844120753b360fb920a9d9706142724aaf955e53a246ac6d111a90bae15f82eb11c13b2628184f717113b1e0de918727c12fc6111897d17e214d275fc45108763cf2752ca8514f62a1c54484ad14f93a8605880f08fe717fc3f94e8f806e372265eccbd28cd39c638a871b09a123e62e688f89c3f4b643a08d569c2b355c3a090f685d70bac9a54dff906615ea480cdff1201382611488ff032937fe67e8f35056e395a6e6c741076936f60d78910862b3b248e08eb708823a620f4c5d7062a07a440f4d8da25a4a44571495d9646548458e495792ae257470a8e1e9abb144c5454aa78b42503a44eca11015e2a9a275c1f911390ac69ca84ea852f0a5c15882991ce10a5e74782971f65327e2f986fa988f001c0f3809f004d) (ReplayFast.packedGroup 6 0xf140a0835f001606ec685899081d322e409f869d0c3209bc31492d11e160a1c5c880e915b1089609f81fd0242234427681ab000e23348e88287172206865728a2d15be4e2456d402580460c0c1df86b3097e12f424583b902620e5c112833f0342322c913827522ba2564145802483430e5c46b86290d8206844708859085a239c8c893a50d2106862ed8ad90342065455786ef16b9089618187410d3a054c27685db11ae1b042ba81a11a3a0c547318d390b3e00bc923939f0a46065426e828883432b6451c8b3f16724d741998aac82630c1401140e98ada36946c0802f1b160852012c8e1032a2b62011c0250b26008c07494a50f5e0c5a074c02501d21bcc37c8023077e164c00f83b904ea4c3c0988307187e19dc2628571044a1f5a098c6f31066164c33382ff0af61bc472440e980464e0c012c1e3004718a40118593003e00942f486f90de6313c268894b296500965e680238c5204c401280e90bd617a400f81a104d20ec473e85eb0bd2007ca528c6d060e09bc2a8911b25a21a4c01188cf115909a618389390dee25ea0d0c131004a03a42f5805b0b52235c38c88cf0d9e208c9fe94a518da0c1c601833f04de53cc0c88405053d04c6074801f026218a42f485eb1ce2235c1dc882312c904c6314801f01d200941df85eb0bd20c1c19f8693119e2f12012c02505fe373407485eb0bd2007c098862912c904c60128e7d077e0b3417f83b500ba03a47da86410e3231b440f4025852203a42f585e90c320bc41cb801f0c520bac17f94a518da0cfc137911b264a25942628edd23fa09a42c391a3059a068413b859b02620cd401241318ada2e1c6518c8f02610bae1dc862901d217ac2f4801f04de36fc4b282eb11260302175c01f01d218a42f485eb077209bc6df896505fe0cfc24582910c320bc41cb82eb02420afca1784c51e163b748fe930f04d2198427686f710660e54a6080c711a63a9457f81f110062c7c5628a35067a2e4a401c56d170e328c0588c7d104e1e0c39985b90b3e3d8c6ec89a485d7007c1dc8dbf12ca0bfc1b9848b05e224840d082cd1eee169c13b8f7b05d63b32348c19516ee2082011c195114e008c57540e981d2529413792d1062f446c1224283a28609120d0c9210d3624ba074c283034207f418383b90c5209bc6df88c30d221a641bf8935070e1f5c45c81eb01d21bbc18b469184de0efc24583b90bb647945de84c5261e30442768c7f0d2244b440183330481230e1dc8283034209bc6df862903fa0c1c461869906fe24d41c387d703d61bbc18b8d13012e03a2461c28303420efc24585db098a30444808690900744b45228b5b167e2d1c4018b4e8d232b8c5728adb15ba2b6439193c90d062a9a0d0c283027e0a0c18383bf09160ee42ed81a1261e131434c837f08da238498780c1155e32ac461869117810ca619883331521068614183bf077214ac25c826f0a52479418385db0c522ef44c981a1225a0ca4808497788222d32469c9ed13d5230e51c8afd16722cfc9ae86c58d8a34fa141c3bf07724e7c19f862904de0a0c98788c3098a0dfc49a838708e6264446981ba91874c3c1dc8291077e0e5c06084c508da2fd4494897685070ee41df82ff273e18a472485f50afa09bc19f91e50e820a4424583730c320bc41cb8eb3188e12e460888c30d36378c5de89910dba001c829828304ee0afc4848bbf122200a47668cc19a3a0c546608e629d9b28e459e8aed166a2bbc8ec4c47a73e0bfc62393a9036a2eb416688a30a45311e9cf83b905fe0efc00f8f7f026e04e40d584c5126a311c1224eb387720efc13791e50a5612e45de8e7981820912724c5cb0f662342706c331064a29f26aecae115ae2b7c7668a2c9327264c16f913297272e4c9264ab5956a39e2555caab1aba2d5245fc0130f4e22fa5cac3ad080d2e3621a8e5897031c8c3734a53972a124c52947a182824ccc3d04b7796ee2e045c6850f16e52dde7068b6d0a0a2dda706c5030a122e126c5c7830e6616f47788d8a957f1ca43928abe992739243778ee287030e046434bd18142321a3dcc8270b0a491203ac747000a01d217dc7b905f52e2e9c194dd0d5e23425c4ceef17162e3427c8b8892e301244b84bb589e214245e848c18e4a2302206c2f908191a96352947091c743fc759488f8222531a431c0a319250396072928c846714f444740df81be08ca133c5d304cd1e362768862829b05343c64845908a2ed21e5c2f707950f360fd83cc912b011447141dd83ae0772382c09d112916fe1cf85be89331264382495f85e2257a120c2411c193bbe7778b809deb18b48d14eeb9b5e3dea61ccf27187123f647e8563232d09067c482411e1139264838eeb1dc50e0e1c18f4e9c7b077c0f28f289b7336e472484451c7932a64808ad8915b3a0ca9b88ac979f2a5c19b8b84908700344214b5d83fa06e40f081831abe065202ac0551951239e0dc817f030a10c23d0c10f09110a1e0898eeb1e460a1a0f1c8e71dea239c0f183f102a63c7c3d091fd09724c3ca6b866123461bdc13a83b91a16378a3d0c8e71e3e078c0a984c50f4203049fa91a307722f3c122953727d11e860a983f1003e07f409c8e6704ea46a43d08f851d061b245ae8ef9037612241c387c096bb07f49c08d3d16b93e1646c893515452f3e1f89339018214949fa8bcf2446)) (q (ReplayFast.packedGroup 6 0x19849fa8a6d0aa212e413682731e3e0ee46158394844308843968d4c84432d443948b52843f087c0bd82bf060a0bfc276802102420bc4139813d022208841208a4116ae2d445468b3b285a2bca120c8a904821ca4470424184824654244852109864f4c59c4521943e0cac51844c38292130c9e98a8a8987477c1958b00891329ec1958ae684832d545228b3f152250ac57b422182f6087c36f85271e823a5210fc021002205ec14882ff060a0b14136821f003e0afc10080eb111e4ebc4be93f5027a171c08283c501f203ec110892f1a823c046e18ecf1daa0d2c015804f0e85088610080f901f624bc6b682210b1e0902110c0eb292a1f0a10fc249098a0804075901b1e06163c09e8661078a08847ae949501f635c20bdc17b09121544136821f117204cc5eb421f836a087a244c021050b4ccc8858307090a05020bdc021040209cc999813f182e05041e2826d01ba05ec1838c07098a147429085c10cea2e420bdc021027e06d413688b9111e0c0c3598acf048900460088021182e223c0bd8285065f06d4a27428584da0e5c1008103290a24bc94f936b14d90046987801084b3008409cc2011191004609c8397099604e4359830502f609b41cb802104024dc40a084c31172004409f93330c4a043c3d080dd065e5154556855f21d64a7a0bdc139072e0084100918b050a047c86d856f111e4c3c8f5937082730e5c010813902f60e5c09c8bdc82f7021402e88f682730dac010c139001a0114136802117ae2f346b4800d008a09b40108bd71ace00340228d6517ad04e62a88021979a04e4020804504da0124007800d0016048410082f1027e05ec181825922d209b42458273047a00846158390847b09cc5198b1515d22c4c0a4823c84b3122c6b184bb0d2e31ec0108b0916222b0c5878ae9161a2c2c64d938504b105ee09f8273060e131c265869902ae358c34b8c7b0b0e122209ccbcd008201141368049001a002c17882ff060a0b1409c8e1b17ae132c6b18697004228cc5618ae9161a29fc585833d0292389c06a8edd02f62c4234bcd6313261a5c2af8569155a2f9c5364bcd979a0104022826d001a002c1008273180645a4615839508e60914a298c37955a07aa615c56904724e045364c03809201041df4be784e617c25ebce0f136d2f36020804907712ea66478ba8955f29e456c8a2d15b62b7409484111d110f9681f902d07ca40ea555c3eb2aa523e65558aae8f7b0ce406687bc880b101420581e511f12f1601192b8977f0a4434e8653130e35e25dec47500c92ede17f8bb39aa60b325c9c3a7073236425aec2e304452cd65898a33162e2c7e57480bb8e5602ea57fc661132502c60f880b1033d2bbe7af8c3d1ff912b62568c5d1ef52b3e7759518958b08e411a85d721a92ab62eb8238918b3be48c388c491ab507446a86fa93df17c42e68d608e8701cca738742915b27bc14581830daa22b41904aa783064d12526c09b251d27b66cd9098934b3db479694951b2d267672b8e9f1d5a34ec697401b83f6006a4c9c39109720e522d1c5a32921264678d8eaa80cb01940ac498397ae2eda4b9ccf7118a33dc35d431385ba0c4c0f3463f88e2256210ec59f043911e623c85a70c7e1a6a2c3d1a92866161a4b7d2cf149924e661b8aa2926b2684135492fa7da522446246e18dc22b4a47dc01f0b32327a473cf511e1d23863968b52851330ac14448d3a7e2194457244e1814a13846c248c3a14236648318d3b1e5d22b65d689310ae20a2a453c6f31bc522462f28b7c8947383425148799c9a3bb4293486ba0ce36747998d3b214d090e7cd82431e69208e6308b9490432a8480748138b2e43aa401c2511a81138627083da8433157c10c47b584c625ba189c0a3062621e46af469399a61a4a39ad43d17cd1b8e11f824d1f191b861988a7e8d270a2ca1988fe85d323ec174469196122b0c53f8b1509ba2c4a194c3291d151a1e721826b1aae4bb2320c58d0e6917be38a85ee804335144b9824b004115fe2c285810afe3d3230dd0bf21821b8c80b45018b523812273c5950f5d1376300886a895b079c669886285370a6c774899d1dfd126630d86e087d30c941998b06862f44cc16f94d285d7169c1ca40ef839a03ba14fc1f91cf50a266c48d7d07d23462134c0c1036624420a2cbb3028908969c0869b18ed066668e8d39005e06620d0cdc91c760ae46da41998ada3302098c0c1008a36f2012c4e709c9008e011801f004a164c35a86b102621bcc03b83b511a237fa098c023004a03a61828500804b008ca99802301d20c0c09893ef18da00941148e0913063da2012c02301d2542c181813127de00942ed848b07621acc0cc827525b224046ae41998bd609bc3149325033103a6011802502620efc35983b906e612fc25e848b05e20c0c0d08121027e22e411280e917223bac792422594722bb459a8aef26ba3d9a0d0c02306060ee41b983bf097e12f4245802502620bc4654890101d328b456f8adb159e03a45778687243a22444098add0f6a13bc25682d715a209dc96740e9945a2b7c56d849914f10096011953300460094a85830302624fbc636869d05e20e5c654815304de18a4992898311fe238418a8d1d1cc6065427688bb0341009601183bf02621acc25f84bd07720bc41cb8303004a04fc0fe822501d2322c913827522ba) (ReplayFast.packedGroup 6 0x1ee45ac479d84e62cbc1158acb182a1e744188b51148202f459d47f1866e472a3dcc26d04061fc437f95050f711fc63f8820304da0c3453086f5283e2eb49a289530ac230fc96794d30a491fc613682030df63bb43dcc9bb061b080c112caa11495088e7578c0b1cad00b65328e57005a351a101c993048a09cc9c0826d061a0bfc11183051e96054c1f880fd01f202ac4c985db0402004411282cd19a6371c5d988a32392462496d8c130f723d542a8820316222c2453f8ac30fe22c2a112c29104e6054c1f8899301d61be463b822523ea22a494e8a63253e26947b888bc861b004407e80f9132609b4100827302a63d2c1db829b23722b5c5168ac115a208b46aa8f81182a3de4735815f02b60c3478e4bb5958e521a457cbb5115d200e68888031a9521ce4398ac298bb18b4008863898a309245f74c47816e06a461ec14f121930b62bd85f311a21bfa615cc510fa200340078cda81c3028407083d880eb00e4482933f00ea1e1a17dc2d105f518fe0d9863f0f9d263e4c9898e980f160c94a466181ce19821c1c01907052ed62818bb4817b141405e405f80be54525d4c3551751218e08d886281bf183c06f4c03852238220a6c14d2601172638a8e1c88931dd422441878b92061a403c03f100d2f9e1488cbc8c0b0fbc302434f87de0d3a1c1c00b070507a638b81e897c7164c68640bd83ee129405e471386761c8c342871297a3237411c4bcd87b62f441ea42419a3a09046d24b8d9b722e34758843f1c7d2e3621e84551b6d2d767328b5d1cc210fc79e4b5d887a115472c49939326173c009826d21bd264e2e791d113260804081499384da4b4a101c2030772040c5e9899281b7036c6f04aeba88228b24a7c4b9129d22fe37988be959f16542ad8d60955f0a9c7f4493d8e4a24f2544c5952765028e8e8877d19c2028c170848894e7090c8554a65805e00e469747a19d521e84796471d888a1c72531ca631e62160c7874a638b0a164481e46118c2207547ad808694634c9cab649ef919e153a4d0c03f01fa52824c6c6a902ce221a4c5c0fd010d236601f94a08f732f747bb8be08ddf167c3dc46d3858a38ac09f91fd27611b1e8bb84c48d2f06d4380468f948a2bdc17b8b5a895b4a74011447f803e06ac0d888d90026047c86d856e82f31b1c13d81788873211c4d081b68223044472d4287850e2d5427e8b22850f13c4457418b83060a1c18d410188fe07aa03ec27313dd004e53182730026054a03dce8b155d004e009897914c603f408080fb05fe09b421c8244802703f403e807b01f6040413686ef14c6262c4bc801f04e6062c183951b097a23441da86b7070a004c347418b92f20c1407e807d01f60404008869714c6262c00f826d00f609cc9c083f102a603140c582cd185a164c9bc80a7261e33e436984f68317007c669828f2392062c8c481eb03ce12b44c6499b818a24824c5c07d06e229cc13984e714c51bbe4c58244876f1bbc1db49819302093c1268dd49317007c4d8892f03163a8ca8c49819ebe092c6ed455b8b9a156a4bcc101068125ae4b593d514f125ae093943e927f30543cc884b14bd24f630085e303a124e607e82448cff1c5c5f1917e8bdb19fc2f6493584e602cc4ef492f929a237247bc7150a6a2d72472c6b3098d034631780d085cf1be4173939f23ca17249bc88e18b261f0c1a647f189fe1fc211ec23d11ed1fee4bc87d08f87172c49e47a1856640223abc45711c91d0e156899a800315940b080008b1f163c017938e8003449c000471d805a0ae4639468f8b26458ca1189531315156e2ca85f086df16541b741dd8d1e1ae20a1c14300ae002c0ee81af0ab506fe0f5834d250a06fa14bc2971cde3e9c742467f8cfe247a371c01b0d2f07ec03e807b10011a1e55187008c1b18348a6466d80e2279a17ec36906d6157c17e46618d0e43da312c473130117066e786e31a6208fc12683df1f21161e31f81e68a43007c3fd8ef889871c6c7418c772869122619f81e688730c4c6164437804210da0f0c1e1030624d21dbca8905150446088844d1719044678884391ca902a6054811086f703f433642598c16508a120c1b514c908f66808bdc843f18c4083893e82f705241798346822312e41bf8ed1081502a61bf871b09723e3a053c5cd1e0d018e8fa84ca80230044053806301f23b9409f406384b2004600880a7261e513c0318011003e09b416282bf060a029c010820112964fd409e85c7078a04444978cf911f21c04616824480c7029c2a58305115208040108011027a0f149fa826d01f22f5a008c01f060a0bfc14880a700220084090820105e203ac09b80a9184202dc0d4855b000e1c7403185c7156a252c2a58e11253a0edc11e40a9860a02a49878757099502a610081bb030209b42a588a917ad029e010817b060a0afc136801f043e04dc0da873f048222a405389b715d625bc91c40a7843e00840bd813712720c140da801f0e7e0904262847708e2171c26581ab04da0b1415f80a7018a4b3c64e86fb0b8a26ec1bd8e3c814f09b44b5896f014e02a44dd85de814f029c5364241840222dc081421f804251ec0bd821f04da0afc17f80110042048410082f127ea04f4a8c83c50636031c06e8551091609045198ac3161629fc5748af903de0cf429992528483087c1008021027a0f1407d80dd289e))) (q (q (ReplayFast.packedGroup 6 0x30a42238c97022a273c675437d80e60ddc22683a108462fea039ccef06ee0df41cc807306ea1d642c189a10e6221046718c290736325c20a883118bd0e6e162933486fb00fc6734073807e339c1bb844d084631341bb844d08460e645568c590f8e1cc41be93fd18d100fe1e78375155a1d6465d8ce3007e15842c98cf519de31041cd89a10faa1cc43ef87c707a2319c66c83eb26b233aa01fc3cf19762b1c0398bf30aaa1cc442087c70faa1f7c556803f08de1d641ba8ce3079e32ec1b985330a5e14b42ac8cef0b3a413c34e934d07be2e8c5ce8ba1106e47f440343df8eb218ec55683e119ea4de4675801f07be114c66c8c29013a1d6c08a87751e9d0f863ac863b155a0f442a9407399de0f3c65d83e10e6221043e387db0e9201441ce80310e22071c0e9870918c601cc16a8c068aab0f3c5888cba88df0dd467183cf1976155467789a10faa1cc43ef87c7072e1d642ac87d319d61fe467a83d108de33623fcc01f05cd1f4e0098aad07be236466c455998ce3102237c7590c762ab49bb935908de25522aac3cf2629154e66c83eb013a33ac26b855926ed0f3e3ac935115590dd61ba8377955a1d649a88cba86eb14cc29785310aaa10d41cc83750842107c0018ac886eb14cc29887f90ffa1f4c3e5837506ee154c1e745558aaa10ec2218b2f165a109a597cc290da72ab43ac8c8119d60b0ca1d45558aaa1f1c3988b108aab14bc2988b2d2906108420f8003020a15541b1839707360e746738bfb18522ab401f87590da618b409e4b2d8ff21f4c588c9a119dd2b2600285552af20dda2f7c5ef28460d349c148598df2054a319d35b10b22fea213c6330216109a50bc3a50b060d8a2acc46f1991108e1cd8a170ab10e86298852d02c60e8421188598a6614c49c547598eb233d4620824d194d0df6299853106f9136642c8f0b235211bc26c81ea958f0e6c67747598eb22ab66068c410496329a50bd11d26b526861cd935a8eb331043ac8c75047e329a3acd2d304de33ec2ed80ab13261d6450b809b122e173c65d91d101a62684a518bf31852115c6208cef057223aa50bc7110a66071c0e987090a5a285c42b8bca8eb31d6413792d28eb31d648fe815287c314cc2988051073a0dda1e8c3e107a12aaea228b750bce2e3a553cf8314c11a9e35384288f271c5c2ec87928e4300fc0d68720873f363c1cf83a517250e7e55383a1073e361a553cd7b20552a868fe867482df01c40fa882d105e1d942fb816f039a22ba2a3c547077525b62eb834c911b07ec60d888d12da0b32532c1eb0d9e3392531c3311d0d297e2f18a5894ab12e49834a2ba4aa16b46164a219df600bc9c349d793ae004c07e807b21b609b406e928f0489275e20980870766008c530426384c637b2403d3a520e2007c9af83b1100d21ce0d48c1b035e001a2a3c3bd06d908ce5898b19162a2c5c11989e503f2275c8b8882f10a238a452f870d175626fa119cb13146607dc52d8b15163208cc2a3882f10a209b443949d78a0a2c321d7c453075d26ee32a8eb0864f0c9c74349a586821ad438048af83ea48c2143c8af050e2d224bec1ef254525ce0fb81f503de28448fe89d6929f04fc49fc331024e3a1a496c13f1d0d15ee333866f0af522c6483934905d11dbe3258eec842311b41084759932603021f1caab20f60f7c85143af88a23ac20f8c013075e008a0d2ca21016a29520b4c169034a3c241279020834b092c1288f4c82d337443ac8e4e81df07c40d2876d0ede1d942fb80ef02d106364588cf91bca0f8c0c64913815e2a32247c4ff091d231651c88bd943e04b451648a38df22e2a068c785107e0342431c63b2671213e2c9890f0d3e0d32425c46d272920c602d93e5002646c2123c247049a08fc73642479cbe091c72846d58daa1b44a8b47b988ae16349a9469384e62902134c1e504d114fe236853e839f00ec22b81ce8c835074315456984e6030229fccc3003a52da23bcc191ffd06de0fe81b687cf1cb429f407f802601fa1f1c3e707c50a7e14f8b12839f19040e74269925a24341344351867e45a4101430d867e45a403d42df841a534c8c242678cbe39a41a241c5809e00c41d489130bca213a06bc2e112f901ee008820304da080418685b7038a1544987826701ae0b7ca8584b914c203e45d68351268a15a42b88959244601eca0f81ea80f71a6ca6b82e50f9e01ea16fc30d0402007c16f8daf04da2ab40f581c50aa2251411c85610022099c1018bbb098e546c34c8477059a218c4868a6084cf07142a8830d0022080c00f826d0402099c16f8239155a158437d836914c236bc65981eb187e03f42638473053609cc0758be1281221aa16fc00d003a436c34942678406007c13682010026542c13394d705be003400e8693813623d216fc239155a4a1437d4267aa16154425c826d040209cc4d8892f1dda1b4411c85691b5e33144a740d78522035c9d8819481af09cc34980d704ce2ab44a281eb05be0c1a349c3130d251e766bf8972838b1ee4136879d158e0c341158011040609cc5c1900f1d5e3ccc15981c5165a2b2449f8b54838b00441018eaf201e09b4563822b04021cb43118855109620c43cc88a3038a45c427688c5154e06e20e2c1c503ee095c51548a3958e1cb4311885510623a2c770830522e22ed40cd951c8f3b0c3413682730f3a) (ReplayFast.packedGroup 6 0x180427681d115a231740c180b9016e03e44868353029e22b21cfc3a104da0e7c56043a1906e0e842459306874329e405a827315c217945168add09fe05dc1368ac107421ca4571942515a62b64a4090ef27790e8653c817709fe02d451681ef04e62b843008eb505e22b644b5883d29022b4c3b68a550eca45f456d439f84e62b843008a7915ca14541398ae10e4a28b405a8ad912d620f42678ad32a164f220b8cadf073e2b741d083a715ca14240b843a7847a399a1d0cadf15c22b0426e8a78873f2b7c57084f115821804448417195c22b04300817082871dac0a1439b89161b0c36f84b915b62b6446986830b422e021ccc2c106262e7a1c4c0eb13824a7c4de81c507124e3402789c287130e2474941c5938a0714533438986fa3a1c221901286fb091c11f84431f390dd629a914e868b42547998fe31d5e40fc3a18d9c846b097411a428d868a19bc1ba828c86ef122c55b428d8c7a0a340bf93db275206da1bac62d06ea436492483450ac20cfc16e91d10d750dd63689249068a19bc2b0823d0c5a0c1c37f863905ba47443e743618ea24c0a1a2c23d10390b56379814503d6235c2c99416828b164c0a287af048a051431b801f0df208f41b081af0352011416a80f9121a311c29093810d350b561b091e1068a4ca49b082d5028a164c37c823d23fa1b7c0c987af026249249ed8a492122426483a90390a323ee21b0c34526c21c6c1b081fb03aa080c1a04361828a164c37c89250a7607f41a0850104e90d1631b871b003e1be47208c6b295e17342d3869524b218340de42d5828a18dc00f85930df21ebc92482d50b4e52bc1a28ee51eb22a9a1a2c48b0df208f48fe834514b6112c1df42d58df20d14245823d23fa0ed452d41458c6e1c6c00f85930bd2313c738801f0bd209cc2c986f30df208f41a288932966051424d82d4828b007c72094fd028a076c64342d5979a4a1c3ff423d8cd208f4379801f05aa17a43d388d685ab08f437982d512a618b21a2d29d1e3e06f216ac23d0cd2505a149c01f0d3d023e04782928563095413886f08543097ca25423d8cc619a4335801f047a1b4492482a10d6a1abc0df83610de236bca0f8275117207ec3ce42a1847a492436882a1013636bc4a98e18854308f4967866b24921b4415090d9117236bc38f42a18c7208f611e862c852b35cc4de89c1012a088a11ec6b50d62007c3318669047a0a5415086f1137235ca150c295047a1ad49a28d72852b08f435a89b6847b08f48fe8132847b007c3318669047a1e6c378869f00f609d211ec6b50cc6451435892f30cd2007c8fe81eb08c21edc1c4807b010e29846b4836d17b9089ea8289b88003000438941d380021ef20e3c0010931058e000951082ab00043bc414380021dda097c0010e75041602c92b881d3078c265403f803e00fc07481050cc617a4379884e820b03a401f859304e6007c08286bd22fe243c78c86890d161a342e680c1275204bc2188143253a0554a46844922360efa0aad181278a08f44d787fe828703a408286bd0d1a1a24139801f121e4ea401f917f0b9a030409784312302177a097c1850561041601f86af11a2164c2fa40e9807e03a435888d10d6a164c00f86630d3e265a074c0e9007d01ce6c18da708a634ca01fd29d00e60c14039844b04e6008c01f826f1d8e4b4c0ca929f15a501ce139853b0c5201ca01fc62904e614ec01f80739072089c225804c807f09cc9d48629060a0c0c47f4027876e0652000c03f199601cc013814319ce31046778c9703a632ec1d48001020a338c0aa843b038e30a2082c02719ce074c65d875910c6212c614810508a64d0a000ccef00e6009c67381d319760ea462085850286325c556875902c6338c2368863109610b4614810505d20584000812f01d6064c9d2416382aa30a4369829518a64d8c213414382c6050c65d81d3955a1d6402383ad2469058e03980270eb2339c6208cef0d6a0ea40b18c2902aa338c31d846d085a3204150835d08a633ac29f937919b2074c67a416380e633bc1d48c41004e339c556875910c6071c64a8ce3087633aa039c07317e5055622191e70689050e6738027804e0554626402780e62fcc0138377089a0e9c0b1814282ab01cc013815502c62fca0aac02706ee113401d85310a5a0e9440a8a1680e701cc02e8b7b1559009e013837680e700fc665402780e630a45568045004e05540d793ae804f2ab400f8115008a00fc04b802700c2332a0aacaad0eb218ec8cb82d502aa077c04c853882ab2ab43ac863b232e00fc0f3815508f61a0461d8c71047e328216ac115008a4ebc00f81a9035e308439f815503cd074e42987dd07a101ce0398c28828714c4296881518b101ce6778073155a1d640a182c501fa18b48a1414380e62ab40a180fd236101ce5f983a50b0614c4296803100e60d8c3e387cb0fee205c25a8167038e2ab43ac852f0a6231146198421058a04141af41c78b0600c41b187c90e661f2c41287c70fee2ab405587110a5e071c0e987090a6214b4475829119c6108420f8005020a155c9c690d1268e16e40c982d510ae145c1268cae80e710d4671403f8a620dcc1ba83cf007e0ddc039839f0c661cc43e3837d19fe2fdc68285bf06890df6039803f079e0dcc1cf86330e621f1c1bb8aad0eb2339c6778bf306fa160c0188345131a)) (q (ReplayFast.packedGroup 6 0x2c2c12280b324de03048fe8b1283bb080c75a41cf83c6021a0cbc3a5082a4a8450b414391a2474446e93e904be26aa074c9450989036e1398152807705dc0a194808007386431680db1c0237cc1e680030b2a1ebc6ef8dc080071be406d8e011bfa37ec2c084e9079a0e4c36f8df5007637e4074862f08823a040cb81e30d3a12fc32c8bb10a4a216c00184cd0849065e2c08013027e345414882668077380406d8df509d20f341c986f900763ad40f1403b9be637f44268f2109b210b47408def052e00ec3dc40e99bfa37cc6fa8df9056e18bc0e740db879a0e4c37c81971e42036c1f2407d802601f41bf946281b71be40cb8f2101560f348fe80e903f6259c00980db0dc63c7c8b483b91e9611cc46740db92ce004c06d40e9a3fa0f3437c80e8832f18b437c83eb03ba21341e683930dbe136c649813f1d021a74055840f032e3ad41ec440f881e139c5f644e98df210fa26dc6f907d613a409081dd09160f341c984ed1d6a38bc72284bf09b62a0405989db13aa4f4c4e344db815e02d45078a13139a28440a584da89d31be4167440f9f9a3f447e243eb879a0e4c37c889307cb3ad40f18e2e87b33aec54043cd8dee0f342f485eb003e235c7388beb0d8d0f362a88fdd0bd217ac00f86f711ae39c45f58248872745dc1cb8393241e3f547ee4393872652ea1e1cd09074f096c70f4393872e1be435c920f1fae4d545fc413b9d7e04ea134c03d1a4d00e601d803920bd087e584866d146904f654e892c823b334484d410f96ce2dac5b48a93078613fc83b40ff823a4ffa012c04721ce043c01294a700d204f47d08f1f0d2e03fa09ec047004a043c0fe891081ff4c3c061813c804b03f402390e7004a0bf4034929d0e0203ac98782910186230a012c069004a011c869929d0ac203fc10f81af04d20e4c5c88c1705550e4e6d191f11d9109a68e888c8843f03fc01290d30ac601a4023821f085e007400b83cd017d087e01290d30ac244fc916806901fe24945ca890113222db45bf8b79043e4c2a121c3a72176115475c421f96fe2db476484fd23fa2e1207fc13f00d24a7401280ff12022644786813d8a62428a07fd0d30ac61a9c2178471274a04744864069804a011c17e90e721a64a74887813d0a4a03fc29485490182011c075827300d226244bf8393133a21ac1f28a95153901a607c8047018a55dc37d82cf059a1b44207894119ba22140348734804f0a440138906827b011c134804705fa48b401290e7253a443c869855f0ac2159c09e8d3d036a240401681ad0366064c2be87cf0c7e090c29186df2312103c6af8a4b044629cc1f5821e848718fc69e81b5120212e425f91fd07b2292c111824317720fac2f38b8487d73d4c1268ed887b31f3c0da82cf059a0b7429d8908827b06d448081ad01d609cc07c80b7121a21ac2e3813d23fa2e0a09ec273036a24040d98523098a29c4368840f07d5009602382fd0916009487390d3253a443c2b08567021e06d40d9851d035a147c09e80eb04e603e405b844d121a18fc2e384c507b2488c2078be7155621aa1ecc0b704e606cc0da85d919220f6496d92d91b8e103c0b8c19502e104f6012804704d204f2207c2cf059a334c16e828e827b145c012910f021e18fc0238d3d1c9a147c0d981b5253a439c207908517ce04f416683fb1b8d04f669e8aab1495043e06080f9245a208c28040ff827a223ca4e810f1219030e4ae80979dce2d542878b38804b030c0c2804705fa434c2b18567004a145c05f853b17fe025c0fe8586804b061407c80ff016e161c6008c830049030e0238ba50182030c5e98c6101f203fc04c84e917fe190c2c34531a4fe402a10fccd7043e3eda1c9c195130a241a17ec3ad241e0bf41c99095075a01b217ec3ad08da0bf21c9c3ad00da0da42af836b00160e4c2369007075a01b41b4855f06d6002c1c9846d049a3caa297caeb1d0d14b642c81e28a33004c1a84517808e5282280c07b1d690fbe6da8e9107de3aba26ec1fd255512d6148813f032900de01b8031007a3442152c631054a44ea24dc551040a1acc4f741d3848a264c530417d82fa074a24cc01f0d722facabb446f803e247a0a2d255028a1b22226c1ad017202dc61e44478dea07aa138c7a7119d0966307861304aa09c442689610b26096221fd17712cd0f9e21f83f5164a2c8c4f3872d07ce072c441443f8fda1fa43b98755105e067c2a081cb01e627c2218ca81150a2a2c5468bf50e5a35aa213c6a100720ae448292470f0a155c41f8d20884714d4835442186e643da20fc05700b221ea0b8c17115a90fae56a85e515c10f9652385e5149d0f8e4b588c487770eec2cb854687c306bc44a43df8e5628c214ac58b05290f466928d11049a345a082d111020a23a495c43cf805e49821d3c43d087e3ac21cfc3e307c90e6e04d92c0863b1b4418e825f03d507468fe8ae5073e2b842f381d113be09bc56080cd126a28b410291f1220613b428e8ad915ba0e84569950b07362b8a1d0c8af24ba4efa1cfd1fd15ca07444ef87250bc20e84311870d01660e7c3a687e710920e9c56993bf15b10e9e8fe8ae52a162b6457193c90a1e2e021d0c8550ea60e7e8fe8ae50bc207444ef8619145a02cc0a980f100e22b4ca858ae30cea2b6446990aa83a30814477827315c20e7c8fe8ae517061c941368ac1261e) (q (ReplayFast.packedGroup 6 0x2d34361841102d62c14196817c82d702cc24580eb0c5a0bc40b58121025618e4571853b275212b401282ff02b210ac79d9049089e2f441be901282d707d40b5921f0ecd08b65ad80b314862cf40238b53066e01e4a24403b808e2d4c98784ed23fa51fc547803b169907ce4fa89a31d41040e2088b44808f011c29e8103116a2d6c54781f316ae09cc4fa822b89d631bc0e58899105507ce0818b5b008e0e445474103808e2a3c1e8810316ae011c54781f3045627d405791e3105620bc3b585f701e6290c0e5822c845708ac0818b57008e2a3c12b883509c5095e521877304023ad4010807b04da004c06e9169149a02ac8c48173045b520459e422b8a7a040c1108047151e07cc5828175167a141c1958a43115204a48de410384e627d40238a8f03e614f40578b270a1622a42a0882f0bee09bc9208acc808f14f448d81fd164e08ac5ab85e50c5a011c136807b004203745218acd002607dc6b781030916092405c80b70b8e189a023c04716b62c9c1158b570bca07f448c89f529fa07e4059822d169a29648b8915f29fe1c342fe85fb105220ac41788190fce17dc1fb83f52ada0ea4827858300620f240e580cb108210742694047964e08ac5ab891d12321b7c39385e702a6095c199832d15c62c141408af50c5a0bc452181f7029220ec1f2870f0e1a17f42fd8601105a20bc57d8acd0f622144325826d05ae18842bf89f50c62011c9b64257964e14241158b5704ae48044fa4257964e179c36f827302a6403a116c503167908ae13989f5164e07e40fe826f159a02cc06692410e9617dc3cc882f07ca2d6ca7e8b4d09e215143838257045608b49248b0487cb1c9c819419f905a20ac3b2876b02d607240cf43d18a0e2cf20b6c16d0b6a08845a983cd008e0bc424e416d879a01c42da917707a21d3c3b282f1079a01c490884a7196205b457a812b05fe33421e8c0f1016633321e6ca41148616d451943b5948227cc0388b1487273524569414f816e02e406e82011c9a1aec82982bd029e37aa1c8c33703e614342f18a5f0e1a46921c5ceed25021bea1c4c0df00450dc6028931886cf38c4795824f21290cbe31488d70b5a1f0a186c9e716462ca41438b2103f21b0c4df40df81be16543e890d3001a37a4122416f837a05ba06fc0df003e0fc456781dc81bf16542ad85f102a6139c13a8409039e037c171c91704890a5604d9458815b0f44056880282870a5416a86c91d063e84492814304d50a5692a9435037a2494113826a84530ab41538e86832f160c0cb4035845200f401a8e1284533a3c78740378806007c39e84610cf100ae01b8c7d1a8600ac6e24211803e321a019cba9006643341088029052a439c114429584e6529a108c62b175200cc01483708067323c6e280331ca907160068015117220020cec4df1992232c5f2416f80aa2a0208cc391097a0e52025c19d1501011e257816f239d0086010826d00f616dc06e8a4d01a6436c186402192720a54186826d00f60374010804700220cbca46840b03aa0b8c123804b18c20712025c201245a064c00f858b0712084408c804b18410cbe0088295061a09cc2fc871706ce26f4123832f03264b6c91689c10b164a7c04a8a33162a2c2457c815f0f7e0cb458991fd16310cbe14a8011061a0d9c123826d00f603740108047245a07164de80eb1382162c94f832f038a28cc53f919b009e04a41ae8ed286cf0f1c94f836714fe046c19b80c516310d9e38b827325b6054c57c80c5064a2b4a14ac30d00f60374010820104e6004474382950e361c5c41083c7253e0d9c96d815307e231dc6e380c5032a2b4a1b3ca3314fe04a4586432f937a03ac197429584da01ec06e8021008e0044743830d0402523420581d505c626f42c4804f06ce064c9168211937a03ac4e0858b253e0e2414a81c5271a52dc108895086cf26f40758c61065f27042c5929f271a28cc0948a7e85c70c341368273078e4d8494f8153014e20dc7338690808f36fc2d2840a804301ec06e82ff1272011c18683c7253e008408d82d3803e09cc05b844d06ce06140a994f309860752010c2ff003e08040108c47086d011e00f82ff14da011c987832f245a113494f811b95a61b848cd8e86808f01ec1368a6d01f2007c181827304020bfc1698a5b1ae613240ab951b0fae0e2c442890d0236308439a8047253e1a42169c30305c20b8c6df8487141a35ca0f8c1f107690ade69e8d728557016c03f40d181a2241210ec41f00fd00163cf90e305a61974002821c809301244524267855e1a8c944407f80fe02120f6c34103b6007c10182750c2a07b40f185930de61cf41338be309a2229c96c42678b9e17342d8845a83db09d410181ed0b9e17346568e1483db09d400f81ed04b3164c45f41ed868245dc101869d03da18b400f86df123e20e435f85950dfa13b4060848b04ea0e5c2ed840907822fd4155843107ce38ec7e88e12840718b40ee81cf0406157c2c9859501820aac5fa893b1c6e37247098dd7197200f47298e21072e340499b4203839e0d040ee81db1c0a09d200cc2590995002e0058019002e2f4c47a41cf83ba080c13a825b270246740e7862d1cf1073e3da83030de6073a101c2b70ac2234413385a926d2080a15bc5f10b2a080c133c2750c5a030476f420384ea096c2ed80230b562f8458489e5162a) (ReplayFast.packedGroup 6 0x45c78981a9035e011460b800727be22ac99988c902824dc41bd8485005e08f4a8186b1006e0efc5ee8844806f204c2cb83bb006e0e52017c1af008a001c9ef81172666050424281a906f6305c78981b50266240c0174007808a045c789801f036a06a40d7800726660b14061809d110a23f423d837b077a296c1b58a5d1e4e2c32061c045000e4ccc08a81171e26007c0d481af10e615bc1de8a5b14ba0bfc59a405796262c7c519402f9e5a40246cb9099213e3c5c848802f0dc9001e0da81a900ae030c00394a309c9001e02b81af03520dec00381171e26007c0da804502420bc40708a5b023a21cc2418a5d161e2c4c51982210dd9047604e836b0ffd038602b80c3035e06a41bd8117003e12b41de887301360892061c1af03520dec08b801f016e008443983bc80af06bc02288c9018603e408b8f13060e0ddc0d78045119222e40038c17003e06d402b814502da3c52061c1171e260c1c1bb81af03520dec02288c91172001c60b801f036a31ac95d86751e2a240c1308dbf077a047202bc67512062e2484c4007822e01140038285058a015c34b8045182e045c78981b5035209bc49880c280af09cc08b8f13253a00fc256805717ba296c137803b13ca2c4c561881b1611001e1398ec704e606a40d78117003e0b1409b8125095a0384439800715620e3a070cf13007e092494e801f036a011409885cd26f603848aa413191fa0a0c3ff41259e26049442f8248824b09cc02282b6822f049408b81b51295049609880f90262007c05b80fd036a009408b81af008a04e4439854f0249054601283b88263045c0228ec7017e04c4180894c822f01140da82bd022e007c2e3809b02a20d7c14c82cb05ad030e0618da285af4f7c26542cb895a089215ec1a9121a04c214cc1b5261d0a5e31e8dc6850723f476542639c5a257c7ee40058532001212bc5190041035e0ef80d68147173c05142358e2a189208bc1d9022d08b64aa84e0843303f48a140fb8abe03ea04fc09f0469083e16a828c83e700f41e741e5802e0e0a02fc2c5027e4ec416a86b523fa1314a8d8011051a0c1c0ab82ef228a4ca497a94b50432017c1f08a6c838f4b6c0c186450635070e36f8bbe837f33a4601419b897217220c3c273159d05f630e81c682d726544a0411783ca148207dc56b070101662e7818680af2f1402b8059002a14e200cc01901f6040e1d980d48033006404389931316091200cc0190766004ca528c6d0206045c167817d03361c5c41c862d11fe078c17a914304de4b440b5419b8032045c0be82cf002631b4a52819b0c5a21341a0914311fe075c18f8aa6833700641d98103022e05f4167801318da52940f182f504de18a431692d111fe450c0b5417d8026529446d81e304de18b4968828282db098413a416b85963a0414b8ab908ae2b6208bc0131de9040e0098ef500320e5c1d883b30ada3ac4081861921523f9479a90690b3a05b2081c01300320ecc1d88397120e42a479a906920820d7465c83af0d3a14b48524063883e462a00cc019266203ec8bb40198b26018c2f79331003203ee06a80130045035601080868033018c06a8dd30206021c4c980fb003209aa081c01303d9018e139801f01aa164c998808708260ec43fc832f0d5e018c2c9864b0bb617d49a685cd29622f0418640d582d6035408b810282ef05dc7618e9908763ada0bbd2b508a63d120b6d2450ac9035613180d482d7083c1734117a7fa004ca52877d10620e5c08b81bd26622fd47018ed7037a2fd45408ec119f23fa40cd8db0822f4ff41318013294a4cc42c98bc10b9a0f6c2fa84c11839040e379805b06ea09b4043406382061be408b8063010d045e08186f305aa164c1b78013004603045fa8e03022e199c7ab801f0bd20a4c4b286c6822f007c2c992850cee06fc51784a30c7a182c66f4103803e1ad43578beb18ed035600f859323ca17d447093ac818f371c16640b5815e27f2054c0b507b1011e05980b513b900ee59e8a43164e031c5ab85e500762c5c0548a8f016a011c5a98511277a1fb43aa81f3004245da063c0a9151e09cc59380b50076030452180871346347a054cb2700762c5c0238b5323fa290c5ad85e701522d5c139826f13ea2b3405980cd07422cf2054cb27008e2d4c8fe8b5b0bce00ec58b861902a61544853816d167a27d41ab88b7207e0bf48f6403b964e011c5a9803b159a09bc5ab80c716b6178c13689f5040a02cc0a980d5151e290c59e81f511822cc407386150152256c6088b4512ee425206ac0c700762b34137815304da27d45ab80b316b6178c0c9944c818f011c5a9947f008e2d4c593803b159a09bc5ab826d13ea47f406085e5151e02d459e8205169a031c59881c30152040c71840c78bfe033c24787031ec900ee0238b53067a05ac4fa930f0026295452184ed167a2d1455a814b022e2d6c8fe947f151e2c9c5a680b503de05dc208803b2902031c06a876d180a2cc440682bd06e6119208bcb27008e2d4c0b589f5261e13b41398b57127a2c1439286df167a290c12a891b022e147454783370252133c9e48f93050245dc743867b29a5045e52a930f19da060c62e890d0a0203e422683530db2045c032840682d70cf412a804716a60814066911716ae15449ba848b168a2cf45218b27029607d4059803b16b6179c1168a8f1822))))) (q (q (q (ReplayFast.packedGroup 6 0x5c4abb8eed0d6e1bec38086cb03622f9c36b823d0e02481c27686fb283a122c3b8869702423bb48fe88b916361764455914b146a2dcc9e98b5e82e308f437d86cd0c5a0cfc7768439044905b65ae824f1719054630c93df0161053e2f585e904e105360a883bc828f36741288d6c828b35b41258d468283051c234413d961a01c64f58071147104e66b6900d07564022099cdaf0c5502e656f89df01722b0208bd14b146903be07e839a8187006c058827317ea04fc1f185691b6901de03b820504de0c0c2a884bb0d6626c4497894280ef030c03b8329060609cc19f826f01de045c65994ab136222842948bf5050e381a08bc26f018601dc1948239108603ee1f18e8680ef01dc07d86690d6232cc149826f0e3208da07dc07706061adc19f826f1d2e55da061c6b301f614dc08b80c30c521c6208bc26f046d03ee09f83e306523a1a077c03f1d3902c600d826f016200fc74e801b007e0892058c01b29b618b40fe826f038a02c48eb81c5154d02c60588aa6818b07f426e8007230d02f60e88ad48163062ca2989491589006e0628a41167602c4579814901f62b8417992af16a2006c4f981f50256312401d8b250a86542c58a40b1817a02c454694db003603ec5208b3b15c204ac06286570dbe19d475893ef13e607d401d8723281a2d0c2558117017a406c0778d78822f031407d833315c102f65a88a41018a03ec5708b3b017a20ac3b58505003627cc199840d01d200eca6d8a8c81f703145208b3b01f6045c01d865102662d4443f8281160504cea6b80fa822f03ec08b94d716a1045e07d80c514822cec00d89f3017a20ac3b593df05022a3474a80e881f703145208b3b003627cc07d803b022e0bc48bb93df16a22a3405e833722a603a208bc0fb022e00ea092c0072355045e0628a4116764f7c92b8a8d0fe22d4207dcaf3018a1b7c5208b3b0e46194425594430d0a0bdc54686ab01f6219c5a5884909f21b0c5c186e681f7031400d89f3148207d459d8c4905ee449409094e516a103be25c83b481d3144c05793a2818b290459d8b59018a2a34094801b13e607d40588b5122da141c07781d701d203ec01d8877105a20ac3b2876b02162bcc96f8b0302ea244ca4040fb818a2a34058801b060a24cc07cc3050cd607b44b394f881d32d640628a8d01d22902077cb59018a2a34520834101de00ec36b80e981d22b82077c2f116b203145468b3b01622d44283916d148204a400d89f303ea21dc489819e818b006c4f98a4103ea2cec8fe877116a245b40fe94fd169613bc2a0882d105220bc3b28805103217dc59280c515c204ac1a3817b039a0724579956d29b600ec32a8a2908ba1c2c26a40c5803627cc52081f523fa45b459d8b5103fa53f45a584ef0a8220b41a086d705fe00ec11080c481d7143411540b181de00ec00d89f3167603ac1958331066e45dc5818ae116b20bc4a6b8af314822c940a4812911be025c3b087630f5a1dac7d5932d016103ae59d8193003627cc4898b25012e154424580eb162a12e45208b430252052c03c8aba81d7025c00d80eb13e503be00d89f3040a1b5c5708b2516760cc404b950b162a03ae5208129095203ba062c3cb15e5006e75a80eb16a203145ac801b151a0cdc34982f123962cea075c0c516b2006c54683370d2645dc0088e8702522cea00dceb50042004c0058011018a2d6400f826d0a022b2c00d80dd170629340a785771605031634980c515c22cec09580eb0c5a09b40e980110042140407c8a4d1d0e002c12340eb951a03a6198813c818b031400f8eb5062209b40e9807b01d2008417f80f9297a002c2e2899b01f629348bc8de31ae61b342f983ad0af61662074c0111d6903961cb80db010e2f8206dc39717c200844bc40b9819a0f7a05bc2cd060d008e005802280fb26dc4238d728053098c35f803a80173ad4009839704e603ac09980db016e08049c083f1003e077403e80dd030e09b41a8800b077e0ee42b6914f289e256405c86f701ca075406280290a4a542c07482411cc634e41f1803b13765252074c0db03ba004c1a880b9016e09cc1f8801f00fa061c1df826d289e1bdc1dc80e503aa031408b8ad88053256400f883729a206242628d5f00521a7425a81250a5e2d8c1958a9681cb09cc9b085a3106e03a205cc0db03ba004c1a8813304e6130c36481d5183a4d8205bc273002604cc06d83f1132649240fd91fd04da399c12b81dd003e001c94e80b9016e0b4c9b080f900fa03941df87c11b8e2234262848b02e104de4b588bc8267007c2c9827307e2029c6b081dc8227044c96a41318a2a225a085c2f712f902d695483f902160532054c3d9015202d2092c3151a3a394c731411d81822f02077c0af00e203ba08bc2e71201025e27680e1012e18b40fe8145022a045c003924b03760604664811d031a4fa43c6411da3c23c7c380411789da038404b862d022a05148fe81bd0e0a045c3809435023a08f41138025115235ca08bc0e1012e07f427681b902fe2494316811505aa3a0c0138bb7022d04760a2943517b2089c2e0411781c2025c8fe952915bd025ea838096822b07f40c28573000e06e2070c0e11dfa2a1428a8b3e81c32f0c07085111672038427f851128fe2cda070cbc32a0e2a2a061c5370da21c643038a70806f1bd4293402fa13e3cb415a9008800f) (ReplayFast.packedGroup 6 0x1de26b950d003a0f5a038c2ff018d016602b8b3900b22a1403b830500e2006c64280af0146457c09e8b3f03da24ca051c07700b2015c27688f90cd603e4380407780b22a1402c813f07c6298c56c407180b2276402b8a1900e2286c1c8801a80e3015c03886d100ee03e4493407780b2276409f890b14c62802038c05913b2281c0388a0700b227643358305065605d4043813d1ad901c609f890b064e280202cc9eb00b2006c51c81f527be18b4a6d800115b201c459f85e30666480465f84ed022a2cda038cad915da08f477688d515fa2c7419282790bca3ec202ccb3900af015c59f80710036016402b8153130601da045c7f510aa4bba03bcb1d27be02cca858087027a3494078874d0ea63b1c42488551a6e352c05e82b908cd01c602c93df1402015c00d81530666178c038950b141501c61cb8071010e35da02cd257150a28e402c812715b1016609f80571d0e01645598331170901667438333179d015e8bb8001163a47f400d8e450bca5132027c68505ee3d0a01fc0011c3100ce54d8a9709de2a62011c15305aa0302010ce3b05463722000c0012702013c0108023006647f401f920f0aa212ec02b8e2f01ca09d41c6830328fe0f0a02bc03f0042008c02780010066154435a84bb241e47f406083f1010e0814182830328fe126c09f842912ae09d4132813d0516069a01fc023006647f401080c100024e041f8804f003e0814987855128fe0b9c9078275007e015c09f91a905fe0f0c57f80e51c5e24a202bc0c1066a3ce432380b6807f0304043813d2422391469140338002054a015cd8d07c63ac2000c023009e007c98785510c5200042f485eb0dee233c26888e4800300840278033241e021c137861900ae00fc00092d30b6e00ac6518b87163201dc12583330dde375a000c021009e09bc02b803f0c322b0c4f28a33163202cc0fa80cd00ee0cb419b833300b22be453f8ad316164b6c05882ff01e6180c360803b15d217dc0004077809e00fc0108b1900ae008c01986290aa2007c98782e7241e15b424580870c32176c03b80c315a60c1c01d82d10386194c7b08aa5203d01de178830505fe00ec574868506b22c3202cc03f009e008c010808700661544987920f003e0b9c58c8629040a1864196833706662be453f8ad325b61b6c82984051ce62c3415f8198807f47940108023009e1544907808704de081401f4057a3ca0084011804f0aa2483c043826f040a2c2401fc0e522424a7c2e78bd08067008c102826f00ae23dc46880d717a200fc8fe8c1120a64e7c019405785b62fc201fc0a3004239e2019c6dd11ad008e019803f00ae016401140578042021c03b803f0066008413a8261067e028c045929f00ae0bfc17082db110a14e414d8ad280af00cc01f80a3004209d470f8056811705fc01f4077806600fc02cc55b0b62015e0e78152807f00cc010803f04ea015c01184e71cfe010c63680e280af0084043803f8066008401f85930f5e054c16a8e78807f00cc01f807700420cfc00d85db04ea0fc402b805915aa277c059808a80b3008419f8be71722016436895370cf64b2c71183130489022e56a8adf13be025c937956315ae17e420480e71aae0edc16f4077804200cc00d85db120209d402b8ad515be277c04b80b323c649bc415950915ad015e0108033060a0bfc0f184cb00ad00fe0a98033804200fc019838923d500ce01f8305007e00cc03b88a9007627b404b829101be30e203bc02104de01dc04381f1294a263c1714077807e0bfc2c9862900ae0ef46278bba80af296c59a8f2d20122f741e38f6a807f00cc010804f010e015c01f8a5b2132365c04b821e80af015c01fc03f0c3202c403b824480af132c027c021071100ce314803300423c7c0118e230c32091413792d127ea02c42658a5b136500ce0a786190042013c02b80870066165418280b102360ca4a4b403380ae013c0a7801f011600ca058c3050161022e9cf91e5126e17d434685cd08920e32019c02100ae021c045804f007e00cc30c89370d661a343588495213e3cb475482b9030d022e051804f007e091202bc04f029e008c544859500ae24dc2e5868d0171013e0a7804f0116008c544859500ae24dc2e5869901731fec2ef408b8042021c027814f0076296c13782ff130e240405c83930289013e0a783070312013c2e580570046022c5ee8b348117053c02785cb00ae008c26540578b2a17d2027c3071242053c0f5803b009e1ecc02b8023151214ac0cd84c480af483c0728056809f09bc604818903d600b418382910c32062c23c88a91b2e426c7968ea91eda42442c28207042a013c377834b02121e041cb8bdd0e5e0f1c0458bd683170ef452d8186831300840c5414f8c32008400f85e90bd61bdc37c89010c52235c0a7897b09a20c1c137892111ee378c0c4818b8032021c8e981f0831300b412484c5030f426c7968a5d0dde3db20bfc0a3048905ee003813e8043002c01041759d6a07b4678415192ea379c4d3414384ea050c2e788d10b9a1a3433082028287007c13a8259087e1afa017c62d02a205c413a8303005e0e9c0e7402f82a205c411e827501aa0cfc9ef85db23fa006c017848b0d6623440a184ed119e0fc42fc825f16fa49245f38ade82873a0c0a181e1000e06ea017d1fd047a52ac907849517ba00bc5694171847a)) (q (ReplayFast.packedGroup 6 0x1e1c6df87471bae4cdc1764005806a38ec6e480cd006a38ec00980050079004e0188012807b38cc6e48075191238da002c0d51bee372471b893b000900d6018807506aa005c01a8a6d0b6e045a01ac5931ead00c601881b11c3100c60d88031007a37dc34e805b1a3e372403a8355266e00d41538e02806b372403a859106aa00d400b8217042a375c3c282fb0e81016e6e4801700ea0ec402e8c57010a36d406a800f1bee0ab402d884b20ca38c202dcdc9000a38da01ec0310d3a00f2020c39d06e100f6710825500ea0d5471b80e5007a096c03a8dc90b220d5401a8017110e347c00c8a6c807b38dc6e48dd717361e2c1914031806238dc00b83cc80632984005c001001607b40a94017802e01d41aa8dc9006a16440d88df705f208543c387cd007a38cc02d806318ce025c71a8031002a006449d8e39229601041a7950d00ee14fc62d8c6d0ba252f2020c041043900c603a80171b9216441aa8035036237dc17c82150f0e1f3401e8e3300c6319c04b8e350f021e7c87182f71a3e05846da8e371276392c6eb80310772218c718827d1be2309c530406380ea0d5499b807500b6005c6e4859106aa00d40d88df705f208543c387cd007a38cc0728c5700cd016e03a80171b9216441aa8035036237dc17c82150f0e1f3401e8e3318b2231c1cb80971c6a016c06d80631b69016e03a80171b9216441aa8035036237dc17c82150f0e1f3499b8c58807b12cc2558c58806338dc00b81b11bee0be403a8dc91a3e05846da859106aa00d410a87810f3e1cc417b869d0996131c22f93411c420d6c2d58e311ac609f46f8814f058604fa00bc0d11c6600c44eb8df700ea0344719803d1c6e160c0188dc900b6036c6da8041002e01fa06dc01906aa157415683650f0a0d748a5883f072e036c043405b9c6e372403a801700fe003c0208db5055a110c65c8e311096388200bc07506aa00d46e48e37002e016c02e80e503220a44156928b1b69019e03a8db508a6110c71a8e3126ae11b42ba8832807b06c471b803101a238cc6fb8dc9000b01d471d858d007a0abc2bc8cb90f021e14710883f0762040c1ad846d1bae00142168df0806303447198d1f036237dc0b08db51c6e347c6e48df700ea380c15388eb197238840188e3508a210ec0d38e3a806338dc03a8355266e347c6e48df71c060a9c62a87830e6616f430c80311ca6375c65c8e2100ce491c2cd88eb155e007c08989291146452c01d86af0232255420083ff0cca0d3445c87928227007c4318c43267214fc16485710ac645242f68ae2820738ec03a83551c6224a49f940d1836a059c68f81651b6a01d41aa80351b9201044188e371bae0e940cb8e53086a0a449998e30819b0ad470140759b9238dc2c280751b6a248c0108e3314c200046fb86a902ca0ab41044021804201d60688e128043384c6da8021266238dc68f8dc900ea388402881ae80eb0bf470940219b92384c71b802102060a4408981a080430334709802100e9040e71b80cd1c2601d603a8db501a33c7c53040cd872e384c9078a571c7101d671d8e13084e38cc03a84451c6206e406f8e3880eb38ec2138e331c26248c41387830e661e043988585019a38840cf9289272e000471c81031a3e03442c280751a764d0416c815f25fe033c90f880e819b38ec2138e33019a384a0dcce131246209c3c08585040e115471a8c2b1c4a0d242e181bd1c4223cc6eb859f037222ea0dec8270f021614103859d251206e6326877e835f06bc0dacdf70363000453041af9c26165c2c28cb7072e0da20d4c04d02a5069e4318e3083371424a3e83e4809b066c02686090816076c0008340833700fc00c819a833f37dc7108e371b92099c71d419b8336037c02680e48337037c0008e19091601341dc827301ae00045848097016645dc137829e809b00fc00c8dbb0002037c0264199800218b20c8cc65248d03462c0862f0696081c15c949f0e3a03443c085dd0b5d063622b84411d4d062e0c5829d1cee1cda0c5c4771d0d062679f8457113d036e1aa887100c60fbc86d85d91bba09cc00d835701b601842da8edb0a7e0d345e3865b01a2178484a41879e8e26fa0c2c5e5135106062f18b5481ff11c40f380ff0ae207820bad0bd00c316d401d401180c20044316406182fe01820a7c20f058619d2030c62d00c2000402f8175029e0004137818127be22e489a8d508303000400f84c5099611b41d691350b3218aca2b8c170c9105d60ba817f800e18b20bac1fd078a05d49ef862d060622e45de86bb154d05d631681fd003e0184000805f02ea1a1c0f38aa30302061426584c5075a0e1c4388c1b11662ee4852417588ea1312030d1fd03fe0a6403083c522ee4c3c608800100be2a8c17e8bbd05ca0bfc18188b91992452c5dc816880c345dc0089177000e0004030814f84ea09745364061a2ee0004030814f226a2ff4315414f8972346a0a2c4a5167d01a60348a60824f0004112812514c1046e796824d2139042604d8db3186d03e600082248027004c13a404380860aaa079cff31e1e038c126903e81c700047e780e31f16264c3b880c117ea384a071cff3047e3c3a06bc0e507722792066c3ad1619031e1d18a208187097c7bd402b827e00aa00ac015001a01fa05cc19106f502de6d08d34816307d493940a3818226da01cc0391ca9) (ReplayFast.packedGroup 6 0x1b34380888b033a0044009802100b200b407086fb10720cfc0d78ef32aee1adc25f86d10e02222c0118015006600f423f8289146a2dbc5b98b7116c207ec3d24033805a008407095770d6e12fc6184015806604fc69c81c3002a02e2019c103035a0dec69c40238022004c0108059005a038437d81af1de60e5c01188fb0b3600cc081813e80671a7418a854d1a39008e016802101c255dc35b84bf186200b401080e10026016437d81af1de61b3436888390e0200f419f88db01c24dc40d588cd21ba29b2008c02101c200b446d88d50026016437d81af1de655dc35b8701031604fc23f80110771008601680230df6323402e802d004600bc46d88d500660d5491684b5043a051c0104033805a008c46d88d5005e00cc09f805d0d3a01640ca821d01e635646978d9f03120a92019c02d00461902016c02d1c3200cc051866b005a00fca8294f52692152c03181b3047a1ac4a1a86ff183a06bc021808f026e2b7456f8a7909ea3af2021cbef03a6025c0f84033805a028c01f94df0cc6013491a800f085e19a41b680a3005a152c0318043036619ac11e8055043a02dc687803280ab028c335802d007e5414a7a934900c60a6a026c0a30cd600b401f950529ea4d24031829b005a028c2a58063008606cc335821d17be01ca016c0a30cc619a435786b503fe308c65a89a522ee076c0168c0f042100b60218063047a06cc35a81ff0cd21abc65a80a3184654148bb802d069a013425e8ef30b361b3460e86630d3a043c0f982250f8a096c02a816f015229f2087c397075a13dc0a68176809b07fc35a917701461abc6119505183a018c021866b047a549c43a804d2992339427b8969021d010e33480430d5e07fc65a8c23069a4cc435a80a30cd608f4088867f027e4ff4438816e8223010c0ff86af18464cc4051866b047a04ec0888a65073e526c0b74111808607fc1a686cf0cd21abc65a861121b63322021c03f014650d401f80a30cc619a40888ba7008607ca088c23d0cd6080409f895300ba00fc05181b3035e3bcc2198e9b049a0442100c0a30d7a00fc92a40fb9a120682051c0a30cd608f409f80fa8147028c0ffc6630cd20ac414981a083e3294c24684a514a1028e37a895322ee07ac34681b30cd608f4051808f0662074a051c23d0dea0d3437c80a283bb02bc39681f083a7289c24684a51445018e33580628367004c02c41a58b1a331a0b8c0e112650496092939c823b004c0d0410383321a5a071d17700050386a85800281bf06648a240a981c229da053c7b303d5013614888b08097000c84a404783660802018c3612ad9002e060800a804701340008142801702a40024003801600046ad804d000a06a4011848b0002176c0a1801b000633345918d7502e1000e0d480df01c60fb4001877103ba0d5c0ff40038002000c7ef4023809601340d080310046000435f862d1b56011c54080af0205012e0008d5a8047002c011920f0095008e02680228097002c10182d50df2012c00280a7175e069408e81ff0942074a025c0050c2e40240259098840719c4053c00b00023c6402681a92702029c01182d50dd600149079215071a03940ee400b809a002a08ec0c10002226c0268005023a011c05386a483e3220c0e592c4810b021458c4177a326491c0bb403d807a03ca0a6c14d03e23bdc1548f0483e30acc1568fc8829b39741148e8080f70534335807b03e213120f9d435040505360a681f1a3fa03020a6c66b00f60924000811b8236402203dc44b0412030433586670cde004c00081a105fe0ac48a283c3228a004c9a8915b00f60efc0a68473070a111c0f8407ba3fa01ec52d909b28d2333201cc26903e600e2110c2b104d508260608001041208843eb805b04490886060823d060d049611e928480cf019c092412780ce049a051c0670145035e03380d6843f019c48b421d80ce0e4a02bc06700ad054603381508047019c011405980ce01620a1c067028500be033802e803f007c2bd411d80ce047209dc0670275011e0338046842f019c14a421580ce145a054c067015104160338104841f019c107420980ce0a32101c01f145508060338720827b019c09e41ff80ce39120fdc06712e507c600f8c2c83db019ca2c41e3803e3d3a0f0c06717e907760338e2e83ab019c5f441d380ce22720e8c0670a75073e033821e8387019c63641bd803e13420dcc06712e906d603383428363019c9d441af803e1eda0d3c06726b902fe03380be8183019c06041a180ce09d20cfc0671401065e03389fa8323019c501418d80ce272a0b8c06713cd059e03389de82cb019c4f0415f80ce27420a9c0671411053e03389e28267019c4fc412d80ce281208cc06713d1045e03389e48227019c4f5410980ce286a081c067142903f603389fe81d7019c4f840dd80ce272206dc06713a5034603389f6819b019c50e4087908e174c4dc405d80ba021a04bc12d064d021603389e514fe03ac589407f892645f203dd1fd02e2132a03bc971059d01d623982ea80cf3ad4100826d00f6017475a800122d20374526822480c708f409f405d81fa074a02dc25b11ee0422020c591012900f60c6952a806b05ec480401380260134112809b0265005e1cb83a901aa3672002c005002701345304005806a38ec01880751b920d5400b80051a3e06d4020858f1c42))) (q (q (ReplayFast.packedGroup 6 0xb401f80ab03620744031815900de534c18f82cd0e2a547c047804300e7038405b813d1b59010e2408b1d1472006c0898b2b167e07d4021406f83620bfc0e8815900c636cc01f81e9058216640de406d807e0892035c04b005a002400386751201012e0078e1906060c14004817b009607f4062837b00d6414c96d81c7191a1b5468183bf092a1e82035c11d1b6609740b5896e80973864182817b00120c0c007897f00d6047419f8db304ba00440b594d3009624fc1948e7515222a2c0af92010035012e00d804b143d01ae182800906060c6c25b81be80972894025404d920e0b3c004404b81ba0cc48fd8a75038229ba022c0030446368c6ca892b137900b6368801d00061bec016820f259d00b600e80030da21bfc37d802d023a102410c8bd326a2011426583b900ea111c12f80030449011600183bf14b6046a010ce4d0db6063c6d9825d03d60c5c4a381e6801b003400d40178e4a145419b813110aa21f48ff400d81ba008400b800d003a2912020c01d0ce900ce31682c1154100360068a3e802f003400b8c11147d005e0198a3d002e28da019ca3d001a28fc08e80dd016600cc440887d0fd649b40264033823a0ccc00494d70785005e39285e50115003606e80b3023a00342f280dd24de28da006c5e500de064c06e81f90066005c1bf90f7078200340cd80dd008a01048f1404590561f9c1fa80418a0629a200bc6150a7a000c06e800508124b640e88083291a085405f8d9d01e601147a48f331d5e0104981909d105e11b4428804b068a188400b80f4806728ec2f2806f03260374019806d1016203c40487e70bee20a4078930300d6102424583bf07820d541f940338c2a14f400181f9000a102496c81d10106523410a80bf06e6390c6ce80f3008a00cc8538f6f0b063ccc75783a9012a086a036c0dd00de0e5c03685090a0610240068a6880db179493781f90e5a478c0c290e1258a558c41581cd0192032c3f1870f0bfa17ec3cb87e700e60fdc1fa858300da0f04210846a80df008406e400ba7260472004c00b017a0022015c01d001e19d401540598d061244a09404f9c8e1a1419d91e31056212441688690f621d94414872d09620bdc7d5952327a6013c3568631020e01bc2d98cd50f221e3c3ae883f0f4604d432f827f02fa4132009c2d10d3a04fc17a830707c63a02004c01b0012179456a400980262ddc0044013801213b400186ff2a0a1b3453088470449002656a8adf0026059c39681f923c6558ca7f80b321c220b4414882b106a45d4387870d0bfe17f42fd92c50f7620643cb87e70396073406480cb0fc60fd41fb83490752160c039806d09a60f4c62587e50e7201643bd827b02f2002431a406d869201b41e98c4b21e61ce43e3877b08360d8a039c2070416094a036c41d0f8e0d8c20c841722c900262c183a9069201b43c480591df6094c105830b001201cc1e987e121e620fc3e381a50eae0432039c4d3083a216c0d2406d8fca21841e981a509a501663ca8789045e3bec12940138bc62b7c1c886df0006004c807832d00b2036c0cb81fd00da01cc0fb818c80e74a949058d6f290e20b407e81330e1e203496c80e727260dcc35d8141032101b656f818d094a067a009c6df0026059a02cc013072e178c02c8adf03f2000c807832d00da01cc316809109da13cc08a80c516c9024634e85e315be297c0c385fd0bf616040d9864f0b7623b4478830e80e7000c2f1867521564f2456c406d8bc6429a009c5e300b2000c31680d50025016653c8adf190a2b92009c21d1b39003e8bb950b0002154425d8013245a0dac0368369001e158c8c8836680271544359801d060a4ec4987805d00e6004c000820500b23044048817b013a20446c988e719fa087204ec5d5227d02468a581c519910166000813f0a5203048a584d700b1023e05c8e9a80e7073c02e8305003a35b4594833315a901664ab860501e5007602991fd0182298200cc01908962982006c19903fa037c02c9577283a33941168cc903ca003400e809d01422aa40f188b906fe0fec4664059805a066492a943501be07f4382822d0375014e00080e280a3081c7578cf320f6429c8338fbd10d60d244138051018e041c3c0872f03ea056c029805880c3006c5e48bd50122042202bc061003500b601680df01821be4530402d80e61be40168525011e015c16287711369015e0478073005a149410782c7036e015c8ac408f80e600b4292820f036a01ec163402d805a4a1426f83db227e01cc29288b9036d01ce8bb851b0dea15442a480730cde199c04783d700af047417f83c28027004c02b401b8026006a070c0131305033600982328173004c5c140b780264842054c013019902960098b968147004c55e409780262f6a049c0131731023e009820d014202940f3842304420682039c0130a3600b42a885490dea4a1426f83d51196079c21180fa8093165c0248c3480e3004c53584c917de08746688da8808301040c980c080d3248403840638136087a02cc09302a9015606792c4809b178427e83f48087033c3f94033892e1a0c94181cd0061008e0608004804303040598004802b05b41218ec5216a11148644011805a004400a849902e2050c4994015860a0046010802d01c255dc35b8011076601a43804011804200b407086fb10720cfc46d81af2aee) (ReplayFast.packedGroup 6 0x1f401089b68023014c8068d6d005e382a005c00b001e14f42628011001e14f4013852b002e004c0d980210016009c00c8305027e002400a842d0969005602980148033004c00b8027023a0d040eb88390642014c118846f009a04fc03b8f36802f004c0088021001e14f4005802700a6000400c86b50d5e0d040ec8123002e149c73a801d023a095401c813f052202b46948d2d0069007629390d9008a030c08e40179c9a534ca6880c30b6d004e007853d00161314008800f0a7a002c013848b098a3b840d9811d0086004c99785051056212400d85e308c6482c0968c85153d004e00b8a9100260cac5834017814602a40498507015e0cac3a240138e5a141c69591fb006e20ac0a981290ebd003e00d801d0026003c01d801700222d5200ec69d0026003c00584c4802f178c07580171645003e0138033001a003c00d85e30056007400b8b1d066e116490b80e8803b1c8c089944318f20594140814e801f006c00681ef0066003c00e811d04aa002c013848b0e5203440158b3f168e02bc14881290d06052ca6b868f15ee3094667807f087a1d8455d87ad10120cac05a40138016009c1cb8013001e01e401d800f150a007408e82550036287c543802b15222afc02c94d70ca2178c432886d14f6127c3d6885126024bbc1bc4013804e2a2a005c0270972004c545848b072e009c25e84b90026287c0058151023a006c54192a5105e17dc41487ef105a1ea412a845f0002482c01d815f150a4c141fe9547049e1f641098e47001253ec53d40138972122c0098a3f01ba02bc00d8031019e04749c98a36802712e40dc84bd004e122c00f802d007600fc57680bb002500fe094850710ee20b43b2810b003607740b2402d800253ec4a78008803f12e425e848b167204a40168b53023a0004198800929f60cdc19580531ee62bc40a4897d0ec21da43d6886f183e09dc01f80a5012e0c7442e8eed0d2a007a01fc68521ca2d543b78b00805b12e425e8129007e2d4c0258e81005a014c4da404b804e014c743802d27ea017c06c8169071619445aa403f897212f400082f11b963df201bc507006d009e013803e804b009408e4027804e18b4010802d0012011c02980b907d24ec4746402780964f7c08e8021005a011c12e825f013608ec9d680268097014c1124047823a18b40fe8053044a2984093825d04be008421c802700f60492021c001278101062f1833312c500de00d91fb01b900be029800115dd0096012802f0082010a012c117005e1a7400d872900a60894530825d004a02ac01b809b108e15448c285d7019a2c4c06986ff161613b402a404380a64034853824d1e61010634e8056804b009401f4035806a335487187811df63bfa01ac053000226047674025804a026c12e805d006a019c055825f005e1a74000833f0042009c043823b073219f438a804105fe1f5c339801d00e1010639e864b05e2122c017869d0002029c70b80e500364394437875314662c2c0588116806b00bc34e800122ee13246e58035005a00844238039009a0a5c2b881fd12fe0a3a01ac02f0d3a014c4da8d2900ae2d02017c02f007e00d4020802529320392020c03f006a041401d80d500723c6401b94f5023e207a01ac03f0076004401780350272386401b830507d2002201ac03f007600d4017403f80a6298201ac02500a600b40108035108e0a8404f896d004d00f60108638805f00bc019c00f007500be01d8033005e4f7c58c80090666006c08b8b13256606ca019c03b00220212000c03d22ee00cc0008d07023900f60018a61006700cc02d80f8806700841ee803280730b1c174800880674ff48bb8003005a088c6ca8033137900d64de89c10752299c8068fa5047e46da013c04d067e009c034800880670584006c00d14690086010802d82fe513a010c0c103fa356c000802d004206c40e880330502056435d8063044900ce0078009008200d2016c037006612e4010cd5b0182137408e802d006e06c40e88523067e0082019c11d006e03040fe818309ba00cc30a92d90812523411a8c98806700b406084dd035200dc023818303fa0094471803f001e45dc039803920a613ec019803c8073131c0d4804700e6009407981d1036200e40c180ab00c603dc12f89ad0f9e245407f8307128e353c05c8291018601446ce403f83520094055822500c6245407280d7003602e4585926f162500de01b8183013238640eb81df03aa063c03683190c3e00fc18280091b5e254c0ca403f806e063c0c1802d03ae077c0ea8551007e149c035403f806e060c04c8ca503da0efa016c011005900de70c8037009600b4030803f058219d201fc03700c6010c2a8804b005a393401f88791cea368a030c35304ba0c6a01bc043006e0224617831a806f010c2a8804b005a018419f81e7006e0a0416e815718a2002201bc21912fe12dca69831f0636085c1df803700d739d452d899902ea006a030c04b00d60024a0a82ff00862f4c4bf811d067e079c0ac80611c9a0c8438a871704d61d049794061808625fc5e9804b00d6002417f833f03ce056408e82cd0aa200b401f80ab042e07a46d980c30462040423e840b010222242938e751152186c030406b8522065418382dd0911010e021806a80c7097408e404380da047412e806d023a08c40fe80c50f9e0dec17f80070096)) (q (ReplayFast.packedGroup 4 0x1ba2008c11d04aa07f40c18021007a06ec810847f0092004200ac00f16720006003800500021414542801b000e003c0018025001a00549ef803b0962002cab340158012001c0008505001e000c012800d0036002c2f18333002a06cc01d401589624062000c007000a003400781a7000600941cb801b002a057c0fe80270002178c08e8255003200249ef803b0962482c3628f7502320de40a780e720da00f414086bb078a0dfc0324019803601040894015801a00940078003034e001c00d91e310562124392800b2a02178c23191750012061c3258029060a0bfc01d84b1002a26dc0108ae6800f0014006800f034e000c00b8b55152200640138007160e00840a289b6800f047400e80d10036478c41785f7106a20a41848007260a007a003c309067204740688007225e007e0218b32800f009c06880ed1c32058c0978af702ba0fec003401d82e607240e5801b01a21cb49628027015606dc70c812105e2051480a4019802e13b40078b55000a2a443168115169e13bc59f4005802e0064007800501a100660078019001e001200cc01b072203aa00bc047002d001e08e81fd004e00246b989b704ba0c4c0038bee802f0784011400f8a7a00940078550800b064c00280250006002c11280ef042e0efa002c0af000900560d1804e8027) (q (ReplayFast.packedGroup 1 0x194486293ad0025001600a8025001e0004005801b002e06040028a8b000e1c94001800d27be0024a7a83330cae04ac578808d00222c044cf82bb0f56) (ReplayFast.packedGroup 0 0xe003c0018025002e006c000818100160054002803b1152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30112 : (runProg 6 (evenMask 217) (s30112,get4 s30112 0) p30112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h76 h82 h84 h86 h88 h94 h96 h102 h104 h106 h116 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R (R Z7702 u94 94) u116 116),(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4819 u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2016,Z6040,Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z6984 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z189 u76 76),Z3880,Z7804,(R Z189 u76 76)⟩,⟨Z1262,(R (R (R Z5064 u20 20) u84 84) u102 102),Z1262,Z1262⟩,⟨Z2236,(R (R Z6423 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u63 Z3023 63),(R (R Z7111 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4218 u20 20) u84 84) u102 102),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1424,(R (R Z5254 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2358,Z6656,Z2358,Z2358⟩,⟨(R (R Z3229 u94 94) u128 128),(R (R Z7242 u82 82) u94 94),(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z646 79),Z4580,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1797,(R Z5568 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2543 49),Z6842,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,(R (R (R Z7437 u40 40) u94 94) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7732 u94 94),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R Z4911 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2105,Z6124,Z2105,Z2105⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7002 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z4036,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u65 Z233 65)⟩,⟨Z1296,Z5151,Z1296,Z1296⟩,⟨Z2253,(R Z6499 u94 94),Z2253,Z2253⟩,⟨Z3085,Z7141,Z3085,Z3085⟩⟩,⟨⟨Z459,(R (R Z4250 u20 20) u84 84),Z459,Z459⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R (R Z5280 u20 20) u84 84) u102 102),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2390,Z6727,Z2390,Z2390⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z7262 u82 82) u116 116),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z694,(R Z4652 u106 106),Z694,Z694⟩,⟨Z1827,(R Z5769 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2610 49),Z6869,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3555,Z7484,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R (R Z7753 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u22 Z1082 22),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2144,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2144,Z2144⟩,⟨(R u113 Z2953 113),Z7027,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4104 u76 76),Z7845,(R (R Z297 u86 86) u102 102)⟩,⟨Z1318,(R (R Z5208 u20 20) u84 84),Z1318,Z1318⟩,⟨(R Z2289 u106 106),Z6552,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3124,Z7166,Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4412,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R Z5299 u20 20) u84 84),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨(R Z2476 u40 40),(R (R Z6753 u82 82) u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3341,(R Z7285 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z726 15),Z4720,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,(R Z5810 u102 102),Z1871,Z1871⟩,⟨Z2700,(R Z6905 u82 82),Z2700,Z2700⟩,⟨Z3595,Z7622,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R (R Z7777 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),(R (R Z5036 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2191,(R (R Z6268 u40 40) u104 104),Z2191,Z2191⟩,⟨Z2991,(R Z7052 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z341 79),Z4172,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R (R Z5232 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2341,Z6628,Z2341,Z2341⟩,⟨Z3182,(R Z7201 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z579,Z4484,Z579,Z579⟩,⟨Z1735,(R Z5523 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2526 113),Z6820,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,(R Z7352 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4771 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,Z5918,Z1930,Z1930⟩,⟨Z2767,(R Z6935 u94 94),Z2767,Z2767⟩,⟨Z3666,(R (R (R Z7670 u40 40) u104 104) u116 116),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R (R (R Z7713 u40 40) u94 94) u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4848,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),Z6064,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6989 u94 94) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3885,Z7813,(R (R Z193 u76 76) u84 84)⟩,⟨Z1283,(R (R Z5068 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2241,Z6436,Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R Z7122 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R (R (R Z5268 u20 20) u84 84) u102 102),Z1447,Z1447⟩,⟨Z2362,Z6676,Z2362,Z2362⟩,⟨(R u63 Z3235 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4596 u102 102) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z5577,Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z6846,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R Z7443 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z7736,Z35⟩,⟨Z969,(R Z4920 u76 76),Z969,Z969⟩,⟨(R Z2130 u106 106),(R (R Z6143 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2889 88),Z7011,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z244,(R (R (R Z4056 u20 20) u76 76) u84 84),(R (R (R Z7831 u40 40) u104 104) u116 116),Z244⟩,⟨Z1300,(R Z5163 u102 102),Z1300,Z1300⟩,⟨Z2257,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2257,Z2257⟩,⟨Z3091,(R (R Z7153 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z472,Z4340,Z472,Z472⟩,⟨Z1507,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1507,Z1507⟩,⟨(R (R Z2399 u102 102) u106 106),Z6735,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),(R Z7270 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,(R Z4668 u106 106),Z702,Z702⟩,⟨Z1834,Z5775,Z1834,Z1834⟩,⟨(R u113 Z2635 113),(R Z6875 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3566,(R (R Z7571 u40 40) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7757,(R u65 Z70 65)⟩,⟨(R u22 Z1086 22),(R (R Z4972 u76 76) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2149,(R Z6216 u82 82),Z2149,Z2149⟩,⟨Z2961,Z7033,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z302 15),(R Z4120 u76 76),Z7851,(R u15 Z302 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5218 u20 20) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2293 u76 76),Z6572,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3140 63),(R Z7171 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4424,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5303 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2493,(R (R Z6761 u82 82) u116 116),Z2493,Z2493⟩,⟨Z3359,(R (R Z7290 u82 82) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1880,(R Z5822 u106 106),Z1880,Z1880⟩,⟨(R u113 Z2727 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3633,(R Z7639 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z3860,(R (R Z7781 u40 40) u104 104),Z139⟩,⟨Z1174,(R (R Z5041 u76 76) u106 106),Z1174,Z1174⟩,⟨Z2214,(R Z6283 u116 116),Z2214,Z2214⟩,⟨Z3002,Z7067,Z3002,Z3002⟩⟩,⟨⟨Z349,(R (R Z4194 u20 20) u84 84),Z349,Z349⟩,⟨(R Z1389 u95 95),(R (R Z5237 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2345,(R (R Z6636 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3199,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z587,Z4502,Z587,Z587⟩,⟨(R (R Z1759 u102 102) u106 106),Z5543,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2530 113),(R Z6830 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,(R (R Z7363 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4776 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1934,Z5968,Z1934,Z1934⟩,⟨Z2781,Z6940,Z2781,Z2781⟩,⟨Z3675,Z7677,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4872 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2084,Z6080,Z2084,Z2084⟩,⟨(R u127 Z2849 127),Z6993,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3984 u20 20) u84 84),(R (R Z7818 u40 40) u104 104),(R u1 Z207 1)⟩,⟨Z1288,(R (R Z5072 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2245,Z6456,Z2245,Z2245⟩,⟨(R u127 Z3056 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4238 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,(R (R Z5272 u20 20) u84 84),Z1471,Z1471⟩,⟨Z2366,(R Z6714 u82 82),Z2366,Z2366⟩,⟨(R u63 Z3244 63),(R Z7251 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z669,(R Z4612 u102 102),Z669,Z669⟩,⟨Z1814,(R (R Z5618 u102 102) u106 106),Z1814,Z1814⟩,⟨(R u49 Z2551 49),(R Z6853 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,Z7466,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,Z7743,(R u1 Z39 1)⟩,⟨Z1064,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1064,Z1064⟩,⟨Z2135,(R Z6184 u82 82),Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z262,(R Z4076 u76 76),Z7836,Z262⟩,⟨Z1304,(R Z5175 u106 106),Z1304,Z1304⟩,⟨Z2261,(R Z6520 u94 94),Z2261,Z2261⟩,⟨Z3101,(R (R Z7157 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z481,Z4356,Z481,Z481⟩,⟨(R u22 Z1517 22),(R (R Z5290 u20 20) u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6742,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z710,Z4684,Z710,Z710⟩,⟨Z1853,(R (R Z5796 u102 102) u106 106),Z1853,Z1853⟩,⟨Z2655,(R Z6884 u82 82),Z2655,Z2655⟩,⟨Z3575,(R Z7586 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,Z7761,(R u1 Z92 1)⟩,⟨(R u22 Z1096 22),(R Z4996 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2153,(R Z6232 u82 82),Z2153,Z2153⟩,⟨Z2977,(R Z7038 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z315 15),Z4136,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,(R (R Z5223 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2313,Z6584,Z2313,Z2313⟩,⟨(R u127 Z3154 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4448,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5307 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6782 u94 94),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3395,(R (R Z7300 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4751 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1892,(R Z5846 u106 106),Z1892,Z1892⟩,⟨(R u113 Z2738 113),(R Z6916 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,Z7646,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z159,Z3866,(R Z7794 u116 116),Z159⟩,⟨(R u88 Z1218 88),(R Z5050 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2219,Z6315,Z2219,Z2219⟩,⟨(R Z3012 u106 106),(R Z7096 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4199 u20 20) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1394,(R (R Z5243 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2350,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2350,Z2350⟩,⟨Z3203,(R (R Z7227 u82 82) u94 94),Z3203,Z3203⟩⟩,⟨⟨Z591,(R Z4554 u102 102),Z591,Z591⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5554 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2534 113),(R Z6834 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R (R Z7382 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4780 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1944,Z5996,Z1944,Z1944⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6964 u40 40) u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3682,(R Z7689 u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R Z7725 u94 94),(R u65 Z26 65)⟩,⟨(R Z939 u20 20),(R Z4885 u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2090,Z6096,Z2090,Z2090⟩,⟨Z2859,Z6997,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),(R Z4016 u102 102),(R (R Z7823 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1292,Z5110,Z1292,Z1292⟩,⟨Z2249,(R (R Z6468 u40 40) u104 104),Z2249,Z2249⟩,⟨(R u127 Z3063 127),(R Z7134 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4245 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1493,(R (R Z5276 u20 20) u84 84),Z1493,Z1493⟩,⟨Z2373,Z6721,Z2373,Z2373⟩,⟨(R u127 Z3255 127),(R Z7255 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,Z4632,Z689,Z689⟩,⟨Z1820,Z5706,Z1820,Z1820⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6865 u40 40) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3536,(R (R Z7472 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R (R Z7749 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2140,(R Z6196 u82 82),Z2140,Z2140⟩,⟨(R u113 Z2943 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z284,(R Z4092 u76 76),(R Z7841 u116 116),Z284⟩,⟨Z1308,Z5186,Z1308,Z1308⟩,⟨Z2273,Z6540,Z2273,Z2273⟩,⟨(R (R Z3119 u116 116) u128 128),Z7161,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z502,Z4374,Z502,Z502⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6747,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R Z7279 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z720 u94 94),Z4700,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5800 u102 102) u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2670 u20 20),Z6897,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3585,(R (R Z7613 u40 40) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3837,Z7765,(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),(R Z5015 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2157,Z6256,Z2157,Z2157⟩,⟨Z2986,(R Z7047 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),(R Z4156 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1366,Z1366⟩,⟨Z2327,(R (R Z6603 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4466,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1729,(R (R Z5311 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u49 Z2516 49),(R (R Z6811 u40 40) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3412,(R Z7343 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z743 79),(R Z4761 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z5858,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6926,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3649,Z7658,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3875,(R (R (R Z7800 u40 40) u104 104) u116 116),(R Z167 u20 20)⟩,⟨Z1236,(R (R Z5059 u20 20) u84 84),Z1236,Z1236⟩,⟨Z2229,(R Z6408 u94 94),Z2229,Z2229⟩,⟨(R Z3016 u106 106),Z7102,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4206 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1410,(R (R Z5248 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2354,(R (R Z6649 u40 40) u104 104),Z2354,Z2354⟩,⟨Z3220,(R Z7237 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z630 15),Z4568,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1788,(R Z5559 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2538 113),(R Z6838 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,(R (R Z7416 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z767 15),Z4799,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1989,Z6008,Z1989,Z1989⟩,⟨Z2806,Z6976,Z2806,Z2806⟩,⟨Z3699,(R Z7693 u94 94),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4820,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2022,Z6052,Z2022,Z2022⟩,⟨(R u63 Z2826 63),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z190 u84 84),Z3881,Z7807,(R Z190 u84 84)⟩,⟨Z1267,(R (R Z5065 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2237,(R (R Z6424 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u63 Z3024 63),Z7112,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4220 u20 20) u84 84) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u96 Z1427 96),(R (R Z5255 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2359,Z6660,Z2359,Z2359⟩,⟨(R u63 Z3232 63),(R (R Z7243 u82 82) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4584,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1798,(R Z5569 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2544 49),Z6843,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R Z7439 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,Z7733,(R u65 Z31 65)⟩,⟨(R Z965 u84 84),(R Z4915 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2107,(R Z6128 u94 94),Z2107,Z2107⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7006 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z4040,(R (R Z7828 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1297,(R (R Z5158 u102 102) u106 106),Z1297,Z1297⟩,⟨Z2254,(R Z6500 u94 94),Z2254,Z2254⟩,⟨Z3086,(R (R Z7145 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z463,(R (R Z4252 u20 20) u84 84),Z463,Z463⟩,⟨(R Z1499 u95 95),(R (R (R Z5281 u20 20) u84 84) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6728 u116 116),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z695,(R Z4656 u106 106),Z695,Z695⟩,⟨Z1828,(R Z5770 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2632 113),Z6870,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,Z7485,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,Z7754,(R u65 Z65 65)⟩,⟨(R u22 Z1083 22),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2145,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2145,Z2145⟩,⟨(R u113 Z2955 113),(R Z7028 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4108 u76 76),(R Z7846 u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨Z1324,(R (R Z5212 u20 20) u84 84),Z1324,Z1324⟩,⟨(R (R Z2290 u76 76) u106 106),Z6556,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3127 63),(R Z7167 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4418,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1659,(R (R Z5300 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2477,(R Z6754 u82 82),Z2477,Z2477⟩,⟨Z3351,(R Z7286 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z727 15),Z4724,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1873,(R Z5812 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2706 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,Z7629,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R (R Z7778 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),(R (R Z5037 u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2203,Z6272,Z2203,Z2203⟩,⟨Z2992,Z7058,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z343 79),Z4176,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,(R (R Z5233 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2342,(R (R Z6631 u40 40) u104 104),Z2342,Z2342⟩,⟨Z3195,(R Z7215 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z580,Z4492,Z580,Z580⟩,⟨Z1736,(R Z5525 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2527 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3433,(R (R Z7355 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4772 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,Z5956,Z1931,Z1931⟩,⟨(R u22 Z2768 22),Z6936,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3668,(R (R Z7671 u40 40) u104 104),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4861 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),Z6068,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2841 127),(R Z6990 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z194,(R Z3976 u76 76),Z7814,Z194⟩,⟨Z1285,(R (R Z5069 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2242,Z6444,Z2242,Z2242⟩,⟨(R u127 Z3049 127),(R Z7123 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4232 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R (R Z5269 u20 20) u84 84),Z1452,Z1452⟩,⟨Z2363,Z6684,Z2363,Z2363⟩,⟨(R u63 Z3237 63),(R Z7248 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4600 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,Z5580,Z1809,Z1809⟩,⟨(R u49 Z2548 49),Z6847,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3498,(R (R Z7446 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z7738 u116 116),(R u1 Z36 1)⟩,⟨Z1023,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R (R Z6144 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z7012,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z247,(R Z4064 u76 76),(R (R Z7832 u40 40) u104 104),Z247⟩,⟨Z1301,(R Z5164 u102 102),Z1301,Z1301⟩,⟨Z2258,(R Z6512 u94 94),Z2258,Z2258⟩,⟨Z3094,(R (R Z7154 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z475,(R Z4344 u106 106),Z475,Z475⟩,⟨(R u22 Z1508 22),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6737 u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z704,(R Z4672 u106 106),Z704,Z704⟩,⟨Z1838,Z5777,Z1838,Z1838⟩,⟨(R u113 Z2636 113),Z6880,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3570,Z7577,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z7758,Z88⟩,⟨(R u22 Z1093 22),(R Z4973 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2150,(R Z6220 u82 82),Z2150,Z2150⟩,⟨Z2965,(R Z7034 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4122 u20 20) u84 84),(R Z7852 u116 116),(R u15 Z305 15)⟩,⟨(R Z1338 u82 82),(R (R Z5219 u20 20) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6575 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3151 127),Z7172,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4436 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5304 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6762 u82 82),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3392,(R (R Z7291 u82 82) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z732 15),(R Z4737 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1885,Z5832,Z1885,Z1885⟩,⟨(R u113 Z2731 113),(R Z6911 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3637,(R (R Z7640 u94 94) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7788 u116 116),Z141⟩,⟨(R Z1181 u95 95),(R Z5043 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2215,Z6288,Z2215,Z2215⟩,⟨Z3004,(R (R Z7075 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨Z353,(R (R Z4196 u20 20) u84 84),Z353,Z353⟩,⟨(R Z1390 u95 95),(R (R (R Z5238 u20 20) u84 84) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2347,(R (R Z6639 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3200,(R Z7222 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z588,Z4504,Z588,Z588⟩,⟨(R (R Z1760 u102 102) u106 106),Z5546,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2531 113),(R Z6831 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R (R Z7377 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4777 u20 20) u84 84) u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1941,Z5980,Z1941,Z1941⟩,⟨Z2790,Z6942,Z2790,Z2790⟩,⟨Z3677,(R Z7685 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R Z7721 u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4873 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2086,Z6084,Z2086,Z2086⟩,⟨(R u127 Z2850 127),(R (R Z6994 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4000,(R (R Z7819 u40 40) u104 104),(R u1 Z212 1)⟩,⟨Z1289,Z5105,Z1289,Z1289⟩,⟨Z2246,Z6460,Z2246,Z2246⟩,⟨(R u127 Z3057 127),Z7131,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4240 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R (R Z5273 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2367,Z6716,Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R Z7252 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,(R Z4620 u102 102),Z671,Z671⟩,⟨Z1815,(R Z5619 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2572 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3506,(R (R Z7469 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z7744,(R u1 Z40 1)⟩,⟨Z1065,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1065,Z1065⟩,⟨Z2137,(R Z6187 u82 82),Z2137,Z2137⟩,⟨(R u49 Z2932 49),(R (R Z7017 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4084 u76 76),(R Z7837 u116 116),(R u22 Z263 22)⟩,⟨Z1305,(R Z5177 u106 106),Z1305,Z1305⟩,⟨Z2262,(R Z6527 u94 94),Z2262,Z2262⟩,⟨Z3107,Z7158,Z3107,Z3107⟩⟩,⟨⟨Z483,Z4360,Z483,Z483⟩,⟨(R u22 Z1518 22),(R (R Z5291 u20 20) u84 84),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6743,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z712,Z4688,Z712,Z712⟩,⟨Z1859,(R (R Z5797 u102 102) u106 106),Z1859,Z1859⟩,⟨Z2658,Z6891,Z2658,Z2658⟩,⟨Z3578,(R Z7587 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,Z7762,(R u1 Z101 1)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4998 u76 76),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2154,Z6244,Z2154,Z2154⟩,⟨Z2978,(R (R Z7042 u82 82) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z318 15),Z4140,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1343,(R (R Z5225 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2318,Z6588,Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R Z7186 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4452,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5308 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2509 49),Z6783,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z7305,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z739 15),Z4754,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1897,(R Z5848 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6917,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,Z7650,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R (R Z7797 u40 40) u104 104),(R Z164 u20 20)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5052 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2223,Z6320,Z2223,Z2223⟩,⟨Z3013,Z7097,Z3013,Z3013⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4200 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1397,(R (R Z5244 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2351,(R (R Z6645 u40 40) u104 104),Z2351,Z2351⟩,⟨Z3208,(R Z7228 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z618,(R Z4556 u102 102),Z618,Z618⟩,⟨Z1765,(R Z5555 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2535 113),(R Z6835 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,Z7387,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4781 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1947 u40 40),(R (R Z6003 u40 40) u104 104),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6971 u94 94),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3684,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7726 u94 94),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R Z4888 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2093,Z6100,Z2093,Z2093⟩,⟨Z2860,(R Z6998 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z226 65),(R Z4024 u106 106),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u65 Z226 65)⟩,⟨Z1293,Z5111,Z1293,Z1293⟩,⟨Z2250,Z6472,Z2250,Z2250⟩,⟨Z3068,Z7135,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4246 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R (R Z5277 u20 20) u84 84) u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2377,Z6722,Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R Z7256 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,Z4636,Z690,Z690⟩,⟨Z1821,(R (R Z5754 u102 102) u106 106),Z1821,Z1821⟩,⟨Z2594,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2594,Z2594⟩,⟨Z3540,(R (R Z7473 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R (R Z7750 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2141,(R Z6199 u82 82),Z2141,Z2141⟩,⟨(R u113 Z2946 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4096 u76 76) u106 106),Z7842,(R Z294 u86 86)⟩,⟨Z1311,Z5188,Z1311,Z1311⟩,⟨Z2274,(R (R Z6543 u40 40) u104 104),Z2274,Z2274⟩,⟨(R Z3120 u128 128),Z7162,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z506 u76 76),Z4400,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6749 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,(R Z7281 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z721 u94 94),Z4708,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1868 u116 116),(R (R Z5801 u102 102) u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2671 u20 20),Z6900,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3589,(R (R Z7614 u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R Z7766 u116 116),(R u65 Z117 65)⟩,⟨(R u88 Z1156 88),(R Z5017 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2159,Z6260,Z2159,Z2159⟩,⟨Z2988,(R Z7048 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z334 79),Z4160,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,(R (R Z5229 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2328,(R (R Z6604 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R Z7196 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,Z4468,Z567,Z567⟩,⟨Z1730,(R (R Z5312 u20 20) u84 84),Z1730,Z1730⟩,⟨(R u49 Z2517 49),Z6817,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3417,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),Z4764,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z5870,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z6930,Z2753,Z2753⟩,⟨Z3651,(R (R Z7660 u40 40) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z174,Z3876,(R (R Z7801 u40 40) u104 104),Z174⟩,⟨Z1254,(R (R Z5060 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2230,Z6412,Z2230,Z2230⟩,⟨(R Z3017 u106 106),Z7106,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4208 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1418 u20 20),(R (R (R Z5249 u20 20) u84 84) u102 102),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2355,(R (R Z6651 u40 40) u104 104),Z2355,Z2355⟩,⟨(R (R Z3225 u94 94) u128 128),(R (R Z7238 u82 82) u94 94),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z631 15),Z4572,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1789,Z5561,Z1789,Z1789⟩,⟨(R u113 Z2540 113),Z6839,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,(R Z7423 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z786 79),Z4814,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2001 u40 40),(R Z6019 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),(R Z6979 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3701,(R (R Z7694 u94 94) u116 116),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R Z7708 u94 94),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4841,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z2024 u104 104),Z6056,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2834 127),(R Z6986 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3882,Z7808,(R (R Z191 u76 76) u84 84)⟩,⟨Z1268,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1268,Z1268⟩,⟨Z2238,Z6428,Z2238,Z2238⟩,⟨(R u63 Z3025 63),Z7117,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,(R (R Z4222 u20 20) u84 84),Z406,Z406⟩,⟨(R u96 Z1433 96),(R (R Z5256 u20 20) u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2360,(R Z6663 u116 116),Z2360,Z2360⟩,⟨(R u63 Z3233 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4588,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1799,(R Z5571 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2545 49),Z6844,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R Z7440 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,(R (R Z7734 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z4916 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2108,Z6132,Z2108,Z2108⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7009 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4052 u76 76),(R (R Z7829 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1298,(R Z5160 u102 102),Z1298,Z1298⟩,⟨Z2255,(R Z6504 u94 94),Z2255,Z2255⟩,⟨Z3087,Z7147,Z3087,Z3087⟩⟩,⟨⟨Z469,Z4320,Z469,Z469⟩,⟨(R u22 Z1505 22),(R (R (R Z5282 u20 20) u84 84) u102 102),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6729,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),(R Z7267 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z696,(R Z4660 u106 106),Z696,Z696⟩,⟨Z1832,(R Z5772 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2633 113),Z6873,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3560,(R Z7486 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,Z7755,(R u65 Z66 65)⟩,⟨(R u22 Z1084 22),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2146,(R Z6211 u82 82),Z2146,Z2146⟩,⟨(R u113 Z2956 113),Z7030,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4112 u76 76),Z7848,(R (R Z299 u86 86) u102 102)⟩,⟨Z1330,(R (R (R Z5213 u20 20) u84 84) u102 102),Z1330,Z1330⟩,⟨(R (R Z2291 u76 76) u106 106),Z6564,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),Z7168,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4420,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5301 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2478 u40 40),(R Z6755 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3352,(R Z7288 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),Z4728,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1874,(R Z5813 u102 102),Z1874,Z1874⟩,⟨(R u49 Z2707 49),(R Z6907 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,(R Z7633 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u65 Z129 65)⟩,⟨(R u88 Z1165 88),(R (R Z5038 u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2211,Z6276,Z2211,Z2211⟩,⟨Z2995,(R (R Z7061 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z344 79),Z4180,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1377,(R (R Z5234 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2343,(R (R Z6632 u40 40) u104 104),Z2343,Z2343⟩,⟨Z3196,(R (R Z7216 u82 82) u94 94),Z3196,Z3196⟩⟩,⟨⟨Z581,Z4496,Z581,Z581⟩,⟨Z1737,Z5527,Z1737,Z1737⟩,⟨(R u113 Z2528 113),(R Z6826 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z7356,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4774 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1932,Z5960,Z1932,Z1932⟩,⟨(R u22 Z2769 22),Z6938,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3670,(R (R Z7672 u40 40) u104 104),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4869 u102 102) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R (R Z6075 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u127 Z2846 127),(R Z6991 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3980,(R Z7815 u116 116),(R u1 Z200 1)⟩,⟨Z1286,(R (R Z5070 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2243,Z6448,Z2243,Z2243⟩,⟨(R u127 Z3050 127),(R Z7126 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z429,(R (R Z4234 u20 20) u84 84),Z429,Z429⟩,⟨Z1453,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1453,Z1453⟩,⟨Z2364,Z6688,Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R Z7249 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4604 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,Z5583,Z1812,Z1812⟩,⟨(R u49 Z2549 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,Z7451,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R (R Z7741 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u22 Z1025 22),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2133 u106 106),Z6168,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2912,Z7014,Z2912,Z2912⟩⟩,⟨⟨Z256,(R Z4068 u76 76),Z7833,Z256⟩,⟨Z1302,(R Z5173 u106 106),Z1302,Z1302⟩,⟨Z2259,(R Z6516 u94 94),Z2259,Z2259⟩,⟨Z3096,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3096,Z3096⟩⟩,⟨⟨Z478,Z4348,Z478,Z478⟩,⟨(R u22 Z1509 22),(R (R Z5288 u20 20) u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6738,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z706,Z4676,Z706,Z706⟩,⟨Z1846,Z5779,Z1846,Z1846⟩,⟨(R Z2645 u116 116),(R Z6881 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3572,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,Z7759,(R u1 Z90 1)⟩,⟨(R u22 Z1094 22),(R Z4975 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2151,(R (R Z6223 u82 82) u116 116),Z2151,Z2151⟩,⟨Z2968,(R Z7035 u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4124 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5220 u20 20) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2295,(R (R Z6576 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z7173 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4440,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5305 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2502 u104 104),(R Z6763 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3393,(R Z7292 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4742 u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1886,(R Z5839 u106 106),Z1886,Z1886⟩,⟨(R u113 Z2732 113),(R Z6913 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,(R Z7642 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z150,Z3862,Z7789,Z150⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5045 u76 76),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2217,Z6292,Z2217,Z2217⟩,⟨Z3006,Z7080,Z3006,Z3006⟩⟩,⟨⟨Z354,(R (R Z4197 u20 20) u84 84),Z354,Z354⟩,⟨(R Z1392 u95 95),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2348,(R (R Z6640 u40 40) u104 104),Z2348,Z2348⟩,⟨Z3201,(R (R Z7224 u82 82) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z589,Z4510,Z589,Z589⟩,⟨(R Z1761 u102 102),(R (R Z5552 u102 102) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2532 113),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3454,(R (R Z7378 u40 40) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z758,(R (R Z4778 u20 20) u84 84),Z758,Z758⟩,⟨Z1942,(R Z5988 u94 94),Z1942,Z1942⟩,⟨(R Z2800 u102 102),Z6945,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3679,Z7687,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R Z7722 u94 94),(R u65 Z24 65)⟩,⟨(R Z888 u20 20),(R Z4874 u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2087,Z6088,Z2087,Z2087⟩,⟨(R u127 Z2852 127),Z6995,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4002,(R (R Z7821 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1290,(R Z5106 u102 102),Z1290,Z1290⟩,⟨Z2247,Z6464,Z2247,Z2247⟩,⟨(R u127 Z3061 127),Z7132,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4242 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R (R Z5274 u20 20) u84 84),Z1491,Z1491⟩,⟨Z2368,Z6719,Z2368,Z2368⟩,⟨(R u127 Z3253 127),(R Z7253 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z676,(R Z4624 u106 106),Z676,Z676⟩,⟨Z1817,Z5694,Z1817,Z1817⟩,⟨(R u113 Z2573 113),Z6861,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3525,(R (R Z7470 u40 40) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,Z7746,(R u1 Z41 1)⟩,⟨(R Z1070 u86 86),(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2138,(R Z6188 u82 82),Z2138,Z2138⟩,⟨Z2935,(R (R Z7018 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4086 u76 76) u102 102),Z7838,(R u22 Z267 22)⟩,⟨Z1306,Z5179,Z1306,Z1306⟩,⟨Z2264,(R Z6532 u94 94),Z2264,Z2264⟩,⟨Z3113,Z7159,Z3113,Z3113⟩⟩,⟨⟨Z484,Z4368,Z484,Z484⟩,⟨Z1519,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6744,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z715,Z4692,Z715,Z715⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5798 u102 102) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2664,(R (R Z6894 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3579,Z7596,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R Z7763 u116 116),(R u1 Z104 1)⟩,⟨Z1129,(R (R Z5012 u76 76) u102 102),Z1129,Z1129⟩,⟨Z2155,Z6248,Z2155,Z2155⟩,⟨Z2981,(R Z7043 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z320 15),Z4144,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1356,Z1356⟩,⟨Z2319,Z6596,Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R (R Z7191 u82 82) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4456,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,(R (R Z5309 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2511 49),(R (R Z6786 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R Z7332 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z741 15),Z4755,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),(R Z5849 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6921 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3645,Z7651,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3873,(R (R Z7798 u40 40) u104 104),(R Z165 u20 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5053 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2224,(R (R Z6323 u40 40) u104 104),Z2224,Z2224⟩,⟨(R Z3014 u106 106),(R (R Z7100 u40 40) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4202 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1398,(R (R Z5245 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2352,(R (R Z6647 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3209,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),(R Z4561 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1786,(R Z5556 u102 102),Z1786,Z1786⟩,⟨(R u113 Z2536 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,Z7390,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4782 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1948 u40 40),(R (R Z6004 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6972,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3686,(R Z7691 u94 94),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3737,(R Z7728 u94 94),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),Z4902,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2102,(R Z6104 u82 82),Z2102,Z2102⟩,⟨Z2870,Z6999,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z227 65),Z4028,(R (R Z7825 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1294,Z5112,Z1294,Z1294⟩,⟨Z2251,Z6476,Z2251,Z2251⟩,⟨Z3071,Z7136,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4247 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R (R (R Z5278 u20 20) u84 84) u102 102) u106 106),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2378,Z6723,Z2378,Z2378⟩,⟨(R u127 Z3258 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,Z4640,Z691,Z691⟩,⟨Z1822,(R Z5761 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2597 49),(R (R Z6867 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3542,Z7477,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u1 Z45 1)⟩,⟨Z1075,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1075,Z1075⟩,⟨Z2142,(R Z6200 u82 82),Z2142,Z2142⟩,⟨(R u113 Z2947 113),Z7023,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4098 u76 76),(R Z7843 u116 116),(R Z295 u102 102)⟩,⟨Z1314,Z5191,Z1314,Z1314⟩,⟨Z2276,(R (R Z6544 u40 40) u104 104),Z2276,Z2276⟩,⟨(R (R Z3122 u116 116) u128 128),Z7163,(R (R Z3122 u116 116) u128 128),(R (R Z3122 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4404,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,(R Z6751 u82 82),Z2454,Z2454⟩,⟨Z3328,(R Z7282 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R Z722 u94 94),Z4712,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5805 u102 102),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2672 u20 20),(R Z6901 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3591,(R (R Z7616 u40 40) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R Z7767 u116 116),(R u65 Z118 65)⟩,⟨(R u88 Z1158 88),(R Z5019 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2162,Z6264,Z2162,Z2162⟩,⟨Z2989,(R Z7049 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z335 79),(R Z4164 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,(R (R Z5230 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2329,Z6608,Z2329,Z2329⟩,⟨Z3175,(R Z7197 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z574,(R Z4478 u102 102),Z574,Z574⟩,⟨Z1733,(R (R Z5474 u102 102) u106 106),Z1733,Z1733⟩,⟨(R u49 Z2524 49),(R Z6818 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R Z7348 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),Z4766,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,Z5872,Z1923,Z1923⟩,⟨Z2755,Z6931,Z2755,Z2755⟩,⟨Z3661,(R (R Z7668 u40 40) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z180,Z3878,(R (R Z7802 u40 40) u104 104),Z180⟩,⟨Z1259,(R (R Z5061 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2231,Z6416,Z2231,Z2231⟩,⟨Z3018,(R Z7107 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4214 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1420 u20 20) u32 32),(R (R (R Z5251 u20 20) u84 84) u106 106),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2356,(R (R Z6652 u40 40) u104 104),Z2356,Z2356⟩,⟨(R (R Z3226 u94 94) u128 128),(R (R Z7239 u82 82) u94 94),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z634 15),Z4576,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1791,(R Z5566 u106 106),Z1791,Z1791⟩,⟨Z2541,Z6840,Z2541,Z2541⟩,⟨Z3465,Z7424,Z3465,Z3465⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4817 u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2002 u40 40),Z6032,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),Z6981,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3703,(R Z7695 u94 94),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4842 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2025 u104 104),(R Z6060 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6988 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3884,Z7811,(R (R Z192 u76 76) u84 84)⟩,⟨Z1282,(R (R Z5067 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2240,Z6432,Z2240,Z2240⟩,⟨(R u63 Z3037 63),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4224 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5257 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2361,Z6672,Z2361,Z2361⟩,⟨(R u63 Z3234 63),(R (R Z7246 u82 82) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4592 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1800,Z5573,Z1800,Z1800⟩,⟨(R u49 Z2546 49),(R Z6845 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R Z7442 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7735,(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z4917 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2109,Z6136,Z2109,Z2109⟩,⟨(R (R Z2885 u24 24) u40 40),Z7010,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u65 Z239 65)⟩,⟨Z1299,(R Z5161 u102 102),Z1299,Z1299⟩,⟨Z2256,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2256,Z2256⟩,⟨Z3088,(R (R Z7152 u40 40) u104 104),Z3088,Z3088⟩⟩,⟨⟨Z471,(R Z4336 u102 102),Z471,Z471⟩,⟨Z1506,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1506,Z1506⟩,⟨(R Z2397 u106 106),(R Z6731 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3267 63),(R Z7268 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z697,(R Z4664 u106 106),Z697,Z697⟩,⟨Z1833,Z5774,Z1833,Z1833⟩,⟨(R u113 Z2634 113),Z6874,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3561,(R Z7567 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R Z7756 u116 116),(R u65 Z68 65)⟩,⟨(R u22 Z1085 22),(R (R Z4970 u76 76) u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2147,(R Z6212 u82 82),Z2147,Z2147⟩,⟨(R u113 Z2958 113),Z7032,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,(R Z4116 u76 76),(R Z7850 u116 116),Z300⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5214 u20 20) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6568,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3137 63),Z7169,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,Z4422,Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5302 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2479 u40 40),(R (R (R Z6757 u40 40) u82 82) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3357,(R Z7289 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),(R Z4733 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1879,(R Z5816 u102 102),Z1879,Z1879⟩,⟨(R u49 Z2719 49),(R Z6909 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R (R Z7780 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1171,(R (R Z5040 u76 76) u106 106),Z1171,Z1171⟩,⟨Z2212,Z6280,Z2212,Z2212⟩,⟨Z2998,Z7062,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z346 79),Z4188,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1388 u95 95),(R (R Z5235 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2344,(R (R Z6635 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3198,(R Z7217 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z585,Z4500,Z585,Z585⟩,⟨Z1754,(R Z5542 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2529 113),(R Z6829 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3436,Z7361,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4775 u20 20) u84 84) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1933,(R Z5964 u82 82),Z1933,Z1933⟩,⟨(R u22 Z2773 22),(R (R Z6939 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3672,Z7676,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R (R (R Z7716 u40 40) u94 94) u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4870 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R (R Z6076 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6992,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3982 u20 20) u84 84),Z7817,(R u1 Z201 1)⟩,⟨Z1287,(R (R Z5071 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2244,(R Z6452 u94 94),Z2244,Z2244⟩,⟨(R u127 Z3051 127),(R Z7127 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4236 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,(R (R Z5271 u20 20) u84 84),Z1470,Z1470⟩,⟨Z2365,Z6713,Z2365,Z2365⟩,⟨(R u63 Z3241 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4608 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,Z5585,Z1813,Z1813⟩,⟨(R u49 Z2550 49),Z6851,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3503,(R (R Z7454 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,Z7742,(R u1 Z38 1)⟩,⟨Z1049,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1049,Z1049⟩,⟨(R Z2134 u106 106),(R Z6172 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2920 49),Z7015,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4072 u76 76),Z7835,(R u22 Z261 22)⟩,⟨Z1303,(R Z5174 u106 106),Z1303,Z1303⟩,⟨Z2260,(R Z6519 u94 94),Z2260,Z2260⟩,⟨Z3100,(R (R Z7156 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z480,Z4352,Z480,Z480⟩,⟨Z1510,(R (R Z5289 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6741 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z708,Z4680,Z708,Z708⟩,⟨Z1848,Z5784,Z1848,Z1848⟩,⟨Z2652,Z6883,Z2652,Z2652⟩,⟨Z3574,(R Z7583 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R Z7760 u116 116),(R u1 Z91 1)⟩,⟨(R u22 Z1095 22),(R Z4976 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2152,(R Z6228 u82 82),Z2152,Z2152⟩,⟨Z2971,Z7036,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z309 15),Z4132,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5222 u20 20) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2300,Z6580,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4444 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5306 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6768 u94 94),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3394,(R Z7296 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4744 u76 76) u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1887,(R Z5841 u106 106),Z1887,Z1887⟩,⟨(R u113 Z2733 113),(R Z6915 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,(R (R Z7645 u40 40) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z152,Z3863,Z7793,Z152⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5047 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2218,Z6312,Z2218,Z2218⟩,⟨Z3009,Z7095,Z3009,Z3009⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4198 u20 20) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1393 u95 95),(R (R Z5241 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2349,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2349,Z2349⟩,⟨Z3202,(R Z7226 u82 82),Z3202,Z3202⟩⟩,⟨⟨Z590,Z4512,Z590,Z590⟩,⟨(R Z1762 u106 106),(R Z5553 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2533 113),(R Z6833 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3455,(R (R Z7381 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4779 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,Z5992,Z1943,Z1943⟩,⟨(R Z2801 u86 86),Z6959,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3680,(R Z7688 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R Z7723 u94 94),(R u65 Z25 65)⟩,⟨Z917,Z4879,Z917,Z917⟩,⟨Z2089,(R Z6092 u116 116),Z2089,Z2089⟩,⟨Z2855,Z6996,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z221 65),(R Z4014 u102 102),(R (R Z7822 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1291,(R Z5108 u106 106),Z1291,Z1291⟩,⟨Z2248,(R (R Z6467 u40 40) u104 104),Z2248,Z2248⟩,⟨(R u127 Z3062 127),Z7133,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4244 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1492,(R (R Z5275 u20 20) u84 84),Z1492,Z1492⟩,⟨Z2370,(R Z6720 u94 94),Z2370,Z2370⟩,⟨(R u127 Z3254 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,Z4628,Z688,Z688⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨(R u113 Z2575 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3528,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,Z7747,(R u1 Z42 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z4929 u20 20) u76 76) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2139,(R (R Z6192 u82 82) u94 94),Z2139,Z2139⟩,⟨(R u113 Z2940 113),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z275,(R (R Z4088 u76 76) u102 102),Z7839,Z275⟩,⟨Z1307,Z5183,Z1307,Z1307⟩,⟨Z2266,Z6536,Z2266,Z2266⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7160 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z491,Z4372,Z491,Z491⟩,⟨(R u22 Z1520 22),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6746,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R Z7278 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R Z718 u94 94),Z4696,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1866 u104 104),(R (R Z5799 u102 102) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2668,Z6895,Z2668,Z2668⟩,⟨Z3582,(R (R Z7612 u40 40) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,Z7764,(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),(R (R Z5014 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2156,(R Z6252 u94 94),Z2156,Z2156⟩,⟨Z2984,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z328 79),Z4152,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,(R (R Z5227 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2326,Z6600,Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R Z7192 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4460,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1723,(R (R Z5310 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u49 Z2515 49),Z6791,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3410,(R (R Z7336 u40 40) u104 104),Z3410,Z3410⟩⟩,⟨⟨(R u79 Z742 79),(R Z4759 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),(R Z5851 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3647,(R (R Z7653 u40 40) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3874,(R (R Z7799 u40 40) u104 104),(R Z166 u20 20)⟩,⟨Z1235,(R (R Z5058 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2225,Z6404,Z2225,Z2225⟩,⟨(R Z3015 u106 106),Z7101,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4204 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1404,(R (R Z5246 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2353,(R (R Z6648 u40 40) u104 104),Z2353,Z2353⟩,⟨Z3211,(R Z7234 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z622 15),(R Z4564 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1787,(R Z5558 u102 102),Z1787,Z1787⟩,⟨(R u113 Z2537 113),(R Z6837 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,Z7394,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4783 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1950 u40 40),Z6007,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6975 u40 40) u104 104),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3697,(R Z7692 u94 94),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3738,(R (R Z7731 u94 94) u116 116),(R u65 Z29 65)⟩,⟨Z943,(R (R (R Z4904 u20 20) u76 76) u84 84),Z943,Z943⟩,⟨Z2104,Z6108,Z2104,Z2104⟩,⟨(R Z2880 u40 40),Z7000,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z4032,(R (R Z7826 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1295,Z5130,Z1295,Z1295⟩,⟨Z2252,Z6480,Z2252,Z2252⟩,⟨Z3073,(R (R Z7138 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4248 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R (R Z5279 u20 20) u84 84) u102 102),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2384,(R (R Z6724 u40 40) u104 104),Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R Z7260 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z693,Z4648,Z693,Z693⟩,⟨Z1826,(R Z5768 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2598 49),(R (R Z6868 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,Z7481,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R (R Z7752 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u22 Z1081 22),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2143,(R Z6204 u82 82),Z2143,Z2143⟩,⟨(R u113 Z2952 113),Z7026,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4100 u76 76),Z7844,(R (R Z296 u86 86) u102 102)⟩,⟨Z1317,Z5192,Z1317,Z1317⟩,⟨Z2285,Z6548,Z2285,Z2285⟩,⟨(R (R Z3123 u116 116) u128 128),Z7165,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4408,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R Z2475 u40 40),(R Z6752 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3335,(R (R Z7284 u82 82) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z723 u94 94),Z4716,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5807 u102 102),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2673 u20 20),(R Z6904 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3594,(R (R Z7617 u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,Z7768,(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),(R (R Z5029 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2189,(R (R Z6267 u40 40) u104 104),Z2189,Z2189⟩,⟨Z2990,(R Z7051 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z340 79),Z4168,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R (R Z5231 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2330,Z6612,Z2330,Z2330⟩,⟨Z3177,(R Z7198 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z576,(R Z4480 u102 102),Z576,Z576⟩,⟨Z1734,(R Z5512 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2525 113),Z6819,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z7351 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4770 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,Z5890,Z1929,Z1929⟩,⟨Z2756,Z6934,Z2756,Z2756⟩,⟨Z3665,(R (R Z7669 u40 40) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3879,Z7803,(R (R Z188 u76 76) u84 84)⟩,⟨Z1260,(R (R Z5063 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2235,Z6420,Z2235,Z2235⟩,⟨(R u63 Z3019 63),Z7108,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4216 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u96 Z1421 96),(R (R Z5253 u20 20) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2357,Z6655,Z2357,Z2357⟩,⟨(R (R Z3227 u94 94) u128 128),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z645 79),Z4578,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1796,(R Z5567 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2542 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,(R (R Z7427 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z788 79),Z4818,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,(R Z6036 u82 82),Z2015,Z2015⟩,⟨(R u63 Z2814 63),(R Z6982 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,(R Z7696 u94 94),Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30112 ok30112)
