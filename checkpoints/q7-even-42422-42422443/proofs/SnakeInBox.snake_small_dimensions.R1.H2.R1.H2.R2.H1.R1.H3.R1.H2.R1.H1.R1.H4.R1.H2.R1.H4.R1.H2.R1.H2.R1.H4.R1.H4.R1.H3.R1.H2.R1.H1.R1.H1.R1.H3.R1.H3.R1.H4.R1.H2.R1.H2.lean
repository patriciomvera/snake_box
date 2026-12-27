import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s33919 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 7748569336651822268428) (lf 57349)) (node (lf 8486322021408760414342) (lf 954848888546885648) (lf 8560226102284798001212) (lf 8486322021408760414342)) (node (lf 48933166948361) (lf 9150485880549023481910) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 860288695843356722) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624369291) (lf 3490139) (lf 9002956945263654748180) (lf 13624369291)) (node (lf 4362412049) (lf 117653516156944) (lf 4362412049) (lf 4362412049)) (node (lf 8781650092016033906830) (lf 927851482723237960) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1925323) (lf 1044957722384859206) (lf 1925323) (lf 1925323))) (node (node (lf 5838659603) (lf 10939760656) (lf 120952453791780) (lf 5838659603)) (node (lf 4362543145) (lf 85770229088284) (lf 4362543145) (lf 4362543145)) (node (lf 64327672045637) (lf 122608700391432) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 93461307228168) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117288054694580748428) (lf 107214598537270) (lf 8560181060790966075442) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 9150539916047970631720) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9224371956382669815962) (lf 1099000914557960212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 990906273405468680) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335443) (lf 3522871) (lf 828743699055018004) (lf 1335443)) (node (lf 31338833158153) (lf 92367298560016) (lf 8117477227315245695044) (lf 31338833158153)) (node (lf 127557309112516) (lf 8855337977568157040698) (lf 127557309112516) (lf 127557309112516)) (node (lf 7986798663) (lf 1004406083345154104) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 3285391) (lf 936842186350477348) (lf 1171471)) (node (lf 4094107699) (lf 117656066375696) (lf 4094107699) (lf 4094107699)) (node (lf 5436416017) (lf 981897974504865868) (lf 5436416017) (lf 5436416017)) (node (lf 16175194287) (lf 1004423677142073424) (lf 16175194287) (lf 16175194287))) (node (node (lf 101165808402580) (lf 1080971123422527516) (lf 8117396146029278461990) (lf 101165808402580)) (node (lf 33539064487979) (lf 7822203205952626606120) (lf 33539064487979) (lf 33539064487979)) (node (lf 1098999269653364884) (lf 860268902083624972) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528306077753) (lf 936839987327189000) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269903) (lf 954870336271843392) (lf 8560136028093227171896) (lf 1269903)) (node (lf 97926090784102505085681668) (lf 7822257252446690033710) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369885) (lf 115461539381284) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 8559955859918876213260) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 7748434233061047418900) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 954863182198259728) (lf 909835982286176326) (lf 10994520702000933650442)) (node (lf 44535388921925) (lf 8043681241621995257920) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 1004411581171810364) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435957257) (lf 3506557) (lf 1044936275599491108) (lf 5435957257)) (node (lf 4093943829) (lf 7084333436405832597532) (lf 4093943829) (lf 4093943829)) (node (lf 102158438002440724053245970) (lf 7896161339924160348238) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731804368) (lf 1044957723861254236) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550627467) (lf 1080956280485314600) (lf 6936777505910978658346) (lf 12550627467)) (node (lf 1548349) (lf 8855274917277769089064) (lf 1548349) (lf 1548349)) (node (lf 1108007568553853078) (lf 1004413776973873164) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445854497302812360888) (lf 1098976173398310920) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319069) (lf 116553870311459) (lf 9002947957855609290808) (lf 1319069)) (node (lf 98530627489893313900199942) (lf 9150485876150976970798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8657805401) (lf 1004406082137194534) (lf 8657805401) (lf 8657805401)) (node (lf 3326211) (lf 7674611223571009454092) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205138888510980100) (lf 3359055) (lf 7748515297854340235284) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 954868679756480528) (lf 8560280153176907939914) (lf 3154468903)) (node (lf 43435743043599) (lf 8855401031261475225664) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803273) (lf 1004413780731969604) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013756563) (lf 102265520603152) (lf 1098986069003108388) (lf 12013756563)) (node (lf 135802102669491) (lf 7896071240443822080028) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133264076883) (lf 127558314950719) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867093) (lf 1044912086343319560) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663781805736230924) (lf 1080971124630487086) (lf 7453313365971596410930) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 8855337967672552390696) (lf 1564735) (lf 1564735)) (node (lf 12765696388745191374922) (lf 860280997248581652) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 68727329235005) (lf 936856480001851400) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88859811120685952419553314) (lf 1117009268907638868) (lf 8560172059089269456956) (lf 88859811120685952419553314)) (node (lf 8486466157489704943750) (lf 8855419035764380090414) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892581) (lf 860288695306485802) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 8560136003903971360780) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 9002947933666353479692) (lf 1106053)) (node (lf 31338833174565) (lf 85770228695056) (lf 990895278289256508) (lf 31338833174565)) (node (lf 57729796874249) (lf 1116992771199696950) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 891817741525762098) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559947) (lf 3440993) (lf 9003056024455457079316) (lf 15944059559947)) (node (lf 1369155863667130408) (lf 8322121744) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 5436465225) (lf 9150539933640156676168) (lf 5436465225) (lf 5436465225)) (node (lf 16846250155) (lf 1004417079669555274) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237127) (lf 783715955829489692) (lf 1098999263142838308) (lf 1237127)) (node (lf 106115288719529) (lf 8043735265026314502172) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510330785989) (lf 114362027737096) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 107756703219720) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615890572) (lf 102265520750650) (lf 8117504239017405317170) (lf 8117414157133615890572)) (node (lf 565315) (lf 963862687556223016) (lf 565315) (lf 565315)) (node (lf 8389369947) (lf 122606955348004) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 1098993765584617480) (lf 2023647) (lf 2023647)))) (node (node (node (lf 872488965) (lf 3506491) (lf 936830091722522644) (lf 872488965)) (node (lf 7046897705) (lf 900815587817930768) (lf 8560226106682844512324) (lf 7046897705)) (node (lf 58829979639883) (lf 1080966172667117626) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257863) (lf 936853738202202168) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222795) (lf 3252619) (lf 882803388063301668) (lf 11745222795)) (node (lf 4094058533) (lf 131949717749776) (lf 4094058533) (lf 4094058533)) (node (lf 131955422773448) (lf 963886874261880908) (lf 131955422773448) (lf 131955422773448)) (node (lf 16040911023) (lf 1004423677276291154) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 783718705078321192) (lf 9002857875967457067046) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 6863008542915004121128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106587207) (lf 860278797688422412) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 1098969576328445960) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1564823) (lf 1116999922857476160) (lf 7748515317645549535288) (lf 1564823)) (node (lf 117111478853765) (lf 7379562416274619760686) (lf 117111478853765) (lf 117111478853765)) (node (lf 68725718491165) (lf 120959097602084) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056833) (lf 846753699786424332) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 6936804515414115024916) (lf 4764803079)) (node (lf 12550791339) (lf 864793387331960848) (lf 8560226107782356140102) (lf 12550791339)) (node (lf 42336231399437) (lf 927847081589702720) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 945860937725395004) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422724115) (lf 3408255) (lf 936852081955274788) (lf 3422724115)) (node (lf 11363464596172407341076) (lf 8855220867485170778140) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 133605092925651) (lf 8043744303011894837332) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 1099005867393450088) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286173) (lf 92369916493864) (lf 7674692304856976687146) (lf 1286173)) (node (lf 4094124061) (lf 864783492532666408) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 1004418175020449804) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410180968632) (lf 990893079265738760) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 319523) (lf 117660831105100) (lf 990893079266000952) (lf 319523)) (node (lf 127007486189767) (lf 963865983540887598) (lf 127007486189767) (lf 127007486189767)) (node (lf 1585317652275527712) (lf 909832139229970470) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3227913) (lf 9002812825677532119052) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152083120300036) (lf 3490127) (lf 7453376399873705295892) (lf 9740205152083120300036)) (node (lf 131403384938639) (lf 1116998268757737488) (lf 1044949469739286608) (lf 131403384938639)) (node (lf 114912858300615) (lf 9150566950839874437184) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150666052579048063176) (lf 122608700555332) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1220629) (lf 109962102112272) (lf 108857557303332) (lf 1220629)) (node (lf 7010591510958326464662) (lf 864776898684125212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995625029) (lf 122605478772744) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566565) (lf 765693303332175880) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506572230797) (lf 107214061666350) (lf 7231970451485188653106) (lf 121506572230797)) (node (lf 516143) (lf 954855485617045544) (lf 516143) (lf 516143)) (node (lf 138003542139091) (lf 882810540257738772) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227422780) (lf 1098986069003108360) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 96218610196615) (lf 1117010368419266646) (lf 7748524327043827548220) (lf 96218610196615)) (node (lf 57729259987013) (lf 7084387493895012302902) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 1004411579963850794) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 7674728317161321299980) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 990868890010189836) (lf 1597573)) (node (lf 2751782921) (lf 864783491727163408) (lf 9003002003250161090620) (lf 2751782921)) (node (lf 128106595147973) (lf 864793388137316410) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 105015306551346) (lf 15638241477) (lf 15638241477))) (node (node (lf 42332338626565) (lf 3539297) (lf 936839987327189028) (lf 42332338626565)) (node (lf 3959873587) (lf 113258019799056) (lf 3959873587) (lf 3959873587)) (node (lf 5436465169) (lf 8855419050058031251528) (lf 5436465169) (lf 5436465169)) (node (lf 16108044516) (lf 1004423676739420234) (lf 16108044516) (lf 16108044516))) (node (node (lf 14429642899) (lf 864780749122306076) (lf 7305712385186817523750) (lf 14429642899)) (node (lf 136901614297257) (lf 963856090486456348) (lf 136901614297257) (lf 136901614297257)) (node (lf 117112149942421) (lf 12818513928) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 115454224138248) (lf 16577781975) (lf 16577781975))) (node (node (lf 221199) (lf 963877535123947578) (lf 1098976173398622258) (lf 221199)) (node (lf 1614019) (lf 1116985074887098408) (lf 1614019) (lf 1614019)) (node (lf 68725718605901) (lf 105015977410596) (lf 68725718605901) (lf 68725718605901)) (node (lf 1827007) (lf 1044956066809085960) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1098959680723779604) (lf 1409392645)) (node (lf 12349415590) (lf 981880382318559248) (lf 9002956971651933814852) (lf 12349415590)) (node (lf 99740291233317385788735498) (lf 954865383906115642) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 990896933730746424) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892968591) (lf 3449251) (lf 97862440861732) (lf 13892968591)) (node (lf 7852154917) (lf 6862945485923151052828) (lf 7852154917) (lf 7852154917)) (node (lf 131955422773448) (lf 116556554731596) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584161873) (lf 1099000918718709842) (lf 7584161873) (lf 7584161873))) (node (node (lf 6107127827) (lf 878304193193394216) (lf 891803991590617126) (lf 6107127827)) (node (lf 102816351084699) (lf 7822239234749645635624) (lf 102816351084699) (lf 102816351084699)) (node (lf 12618104419557713788998) (lf 860288693293219852) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775554793) (lf 1098971775351734280) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140627507527822) (lf 927851487487967304) (lf 9002893914660080746552) (lf 8191210140627507527822)) (node (lf 8412670170696942895236) (lf 8855301942174068244526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 121510666338460) (lf 134153237332004) (lf 121510666338460) (lf 121510666338460)) (node (lf 141303889133760) (lf 936825693676011532) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 9002839851673342902292) (lf 11208417415)) (node (lf 15772115115) (lf 954865381221548048) (lf 1098987168514900038) (lf 15772115115)) (node (lf 51132727140365) (lf 1080969471202000960) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789404873) (lf 990896933999181884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5570453523) (lf 107215269134371) (lf 1098981670956531748) (lf 5570453523)) (node (lf 31339772796967) (lf 7379517370382741323804) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605361377491) (lf 9150566962934502342742) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 828739301008310280) (lf 16443662515) (lf 16443662515))) (node (node (lf 51129237020685) (lf 864786796906020910) (lf 7674737340853250474026) (lf 51129237020685)) (node (lf 8389140541) (lf 8855301938875533361192) (lf 8389140541) (lf 8389140541)) (node (lf 66526426865737) (lf 1004423672578670604) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389615675) (lf 891816085010481160) (lf 8389615675) (lf 8389615675))) (node (node (lf 1400995) (lf 13087244364) (lf 9003002001051137835064) (lf 1400995)) (node (lf 127007083520135) (lf 95665833738286) (lf 127007083520135) (lf 127007083520135)) (node (lf 843877) (lf 122606687289382) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 8560117989505461846028) (lf 3195149) (lf 3195149)))) (node (node (node (lf 5033517067) (lf 3277139) (lf 7748542319452104507412) (lf 5033517067)) (node (lf 1071961176664227982) (lf 954873077803057168) (lf 9003056057440805912656) (lf 1071961176664227982)) (node (lf 114912858267791) (lf 927851479636213832) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579047833768) (lf 1098986074036666436) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14295408787) (lf 113262784528400) (lf 945866977925742628) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 8855337961075482624028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 46734814781461) (lf 122606686879752) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 891794094777597960) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121506840682645) (lf 900827140072210486) (lf 9002857882564526833714) (lf 121506840682645)) (node (lf 1564847) (lf 1116985074618302504) (lf 1564847) (lf 1564847)) (node (lf 138003542139035) (lf 945860935041040404) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007735) (lf 990900775847247880) (lf 1007735) (lf 1007735))) (node (node (lf 127004935774343) (lf 1117024662070427760) (lf 9002902924058358759484) (lf 127004935774343)) (node (lf 44535120453641) (lf 7822284278442500816950) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 105014769680426) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 7674737324360576057356) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 9003001976861882023948) (lf 1597575)) (node (lf 57727112241161) (lf 954855485616750608) (lf 8560181070686570725444) (lf 57727112241161)) (node (lf 114362699792580) (lf 9150449853951027707962) (lf 114362699792580) (lf 114362699792580)) (node (lf 1892455) (lf 1044940128856637490) (lf 1892455) (lf 1892455))) (node (node (lf 9887797112474035109892) (lf 3178857) (lf 1044926379994693668) (lf 9887797112474035109892)) (node (lf 1089973376620322978) (lf 116556554731536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583965261) (lf 1080973870054113352) (lf 7583965261) (lf 7583965261)) (node (lf 7449731119) (lf 1099000918181838922) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416376981) (lf 927848736091652124) (lf 7231952430489609371686) (lf 12416376981)) (node (lf 16711688377) (lf 6862972514117985091624) (lf 16711688377) (lf 16711688377)) (node (lf 134705007206549) (lf 127556167467016) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 134148203511816) (lf 2039929) (lf 2039929))) (node (node (lf 1319055) (lf 900825489529700416) (lf 7453331383668640809016) (lf 1319055)) (node (lf 1613893) (lf 819750798014988334) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 108864469516324) (lf 8389369941) (lf 8389369941)) (node (lf 8658067569) (lf 7305577262904345001996) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 6936777493816350752788) (lf 4630683653)) (node (lf 127555698237606) (lf 864791188308672528) (lf 8560280149878373056580) (lf 127555698237606)) (node (lf 981897982089117834) (lf 900825483691229248) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1908841) (lf 882810542942093372) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 3375485) (lf 846777889042399268) (lf 1140957193)) (node (lf 7852236857) (lf 7895963154052764991516) (lf 7852236857) (lf 7852236857)) (node (lf 63228026216531) (lf 119855089664076) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192074449) (lf 127558314950744) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550643867) (lf 92369916100648) (lf 8560226090190170095654) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 7084387486198430908456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 118211661586583) (lf 1004410478438940684) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 936846584397053960) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270365) (lf 1080973874818842696) (lf 9002902921859335503928) (lf 270365)) (node (lf 43435608825863) (lf 7822320302841473335342) (lf 43435608825863) (lf 43435608825863)) (node (lf 1827035) (lf 1004400584578973734) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 1044912086343516172) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133315338247) (lf 3375437) (lf 7748479269057321205780) (lf 40133315338247)) (node (lf 1400973) (lf 102262903357456) (lf 8560226109981379395658) (lf 1400973)) (node (lf 12249052440094493409292) (lf 9150512907644345892928) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 128108608430249) (lf 1098983325056270396) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013707411) (lf 95668450738192) (lf 945863679390810148) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 837755300919853084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929188018558074372242) (lf 14965792804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 909804095508938760) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127537679366701088780) (lf 954870335063883822) (lf 9003001993354556440618) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 7600959370658021179432) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398278219) (lf 1099000914021089292) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 1044938474622779400) (lf 16846250203) (lf 16846250203))) (node (node (lf 30239724216359) (lf 113262784905294) (lf 7674728343549600366652) (lf 30239724216359)) (node (lf 8486466157489772093634) (lf 954858786836348974) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 942183) (lf 1044957720237375526) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 7674692288364302270476) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624254603) (lf 3277145) (lf 8117504222524730900500) (lf 13624254603)) (node (lf 7583686697) (lf 1117002666804314128) (lf 1044956066809086040) (lf 7583686697)) (node (lf 8781650092566125297862) (lf 1117002666804346952) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255266891) (lf 1004417079401119814) (lf 8255266891) (lf 8255266891))) (node (node (lf 14295408773) (lf 131952334995472) (lf 114355115524132) (lf 14295408773)) (node (lf 8120639543) (lf 963856087936237596) (lf 8120639543) (lf 8120639543)) (node (lf 51133264076821) (lf 105015708942344) (lf 51133264076821) (lf 51133264076821)) (node (lf 1117027414004498644) (lf 990873288056143880) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 121506572181645) (lf 981891933365026870) (lf 882803389405626418) (lf 121506572181645)) (node (lf 106115557171361) (lf 9150512894450206359592) (lf 106115557171361) (lf 106115557171361)) (node (lf 9224371956933029675210) (lf 1004423673115541524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 111056580591624) (lf 2105583) (lf 2105583))) (node (node (lf 127005875298439) (lf 783712100156669968) (lf 8117477222917199183932) (lf 127005875298439)) (node (lf 48933703852101) (lf 864791192335286326) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 1044940128319766570) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 7674755338759085572108) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 936825694213242892) (lf 155655)) (node (lf 8486322024707295297670) (lf 963856087935844368) (lf 9002947960054632546364) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 900819989354315830) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 1004406082942500914) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3318163) (lf 990873288056700948) (lf 13624500363)) (node (lf 7583834153) (lf 119852807847952) (lf 7583834153) (lf 7583834153)) (node (lf 1712209) (lf 7896161336625625464904) (lf 1712209) (lf 1712209)) (node (lf 1925291) (lf 1098987173548294214) (lf 1925291) (lf 1925291))) (node (node (lf 3691175943) (lf 13087244304) (lf 127550328864804) (lf 3691175943)) (node (lf 8120705081) (lf 7896134290838605381660) (lf 8120705081) (lf 8120705081)) (node (lf 51132995510293) (lf 108864469516296) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 97859890610184) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615939732) (lf 864793393975787578) (lf 9002902918560800620594) (lf 8117414157133615939732)) (node (lf 1153027620231151776) (lf 954855488301465640) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1810525) (lf 105014500835364) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 1044949469739221000) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597587) (lf 3359035) (lf 846758097832935444) (lf 1597587)) (node (lf 57728185999397) (lf 819750793317302288) (lf 8560199085085080240196) (lf 57728185999397)) (node (lf 1663051) (lf 9150485882748046737466) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 882810542673657912) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3441009) (lf 1098971775351734308) (lf 3154255887)) (node (lf 3825623077) (lf 1080983764853276688) (lf 3825623077) (lf 3825623077)) (node (lf 62127843385361) (lf 1080977167783411788) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943823) (lf 1044957723055947856) (lf 16040943823) (lf 16040943823))) (node (node (lf 12349259924) (lf 1116982328255512604) (lf 8560118003799113007142) (lf 12349259924)) (node (lf 94902964506261946789871642) (lf 8855220874082240544808) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1098995421161226388) (lf 1004384090159480844) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528305946681) (lf 91265370996744) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1564827) (lf 981891934036115520) (lf 9002857885863061717048) (lf 1564827)) (node (lf 97926681079912863791333380) (lf 8855274920576303972398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68725718556749) (lf 122609640030244) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658034753) (lf 9002677717688710758412) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 107762072780933) (lf 3342661) (lf 801722103438393364) (lf 107762072780933)) (node (lf 10994736874783047434250) (lf 963870381587218448) (lf 9002920943954426413126) (lf 10994736874783047434250)) (node (lf 51132727140427) (lf 8855337980866691924032) (lf 51132727140427) (lf 51132727140427)) (node (lf 108807751488355205487820872) (lf 1004413780195098684) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 1098979471933243428) (lf 82209907356971112272592904)) (node (lf 7852236837) (lf 7379481341585722294300) (lf 7852236837) (lf 7852236837)) (node (lf 102158438020455122562727954) (lf 8043744299713359953998) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 1098999268176199772) (lf 1990771) (lf 1990771))) (node (node (lf 14698111115) (lf 1080971124227833896) (lf 9002812842170206535722) (lf 14698111115)) (node (lf 4362575931) (lf 9150422822457658785832) (lf 4362575931) (lf 4362575931)) (node (lf 9076798001593970114710) (lf 936853735249412108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 882806686598234120) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12953329821) (lf 116561319460940) (lf 945857082723811384) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 900815591307804718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6241853473) (lf 882810541465698342) (lf 6241853473) (lf 6241853473)) (node (lf 3350935) (lf 6789203536828359393292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 882786896731209748) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 963875879145439248) (lf 945870276863344720) (lf 7449468967)) (node (lf 12322785372643846045710) (lf 9150548936441364922432) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 136905372803241) (lf 1004417079266902084) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161240211) (lf 107214866432016) (lf 909835981346619428) (lf 14161240211)) (node (lf 101717107859607) (lf 8043645193033766928412) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369477) (lf 105012755791880) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389599349) (lf 1098955282677071880) (lf 8389599349) (lf 8389599349))) (node (node (lf 86322065875085) (lf 1116988376039227438) (lf 7674674294856513683506) (lf 86322065875085)) (node (lf 532543) (lf 9150485872852442087464) (lf 532543) (lf 532543)) (node (lf 12765696388745191374874) (lf 1004396185324437524) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 14020102025499227619420) (lf 107758045659144) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88859811084653856798556166) (lf 116561319788628) (lf 9002893916859104002108) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 9150666020136072118318) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 1004406082405629994) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 9002857861673805905932) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 945832893468000268) (lf 1138821)) (node (lf 22542605918217) (lf 783718697226534928) (lf 1044938474623008828) (lf 22542605918217)) (node (lf 57730333745161) (lf 100063880249398) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 1004411580500721714) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626571) (lf 3473761) (lf 801731996492808228) (lf 42332338626571)) (node (lf 1369155862459121680) (lf 963883575726948368) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 62127843434569) (lf 954873080487510088) (lf 62127843434569) (lf 62127843434569)) (node (lf 15772246187) (lf 1004418179181199434) (lf 15772246187) (lf 15772246187))) (node (node (lf 1499287) (lf 878297595318222876) (lf 1099005860212703268) (lf 1499287)) (node (lf 12953526455) (lf 9150539909450900865052) (lf 12953526455) (lf 12953526455)) (node (lf 134705007206611) (lf 122609505796104) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130743) (lf 108856349065224) (lf 16712130743) (lf 16712130743))) (node (node (lf 270363) (lf 107214866579514) (lf 9002947954557074407474) (lf 270363)) (node (lf 581699) (lf 981877086065737768) (lf 581699) (lf 581699)) (node (lf 6241869853) (lf 105015306240036) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 120952453791752) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 945837291111481364) (lf 1409359877)) (node (lf 7046766601) (lf 95662612267024) (lf 9002947964452679057476) (lf 7046766601)) (node (lf 99739700883462732043010058) (lf 1116994970222952506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257831) (lf 101160975851576) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706443) (lf 3375481) (lf 891810587452260388) (lf 13892706443)) (node (lf 4094058517) (lf 136347764326416) (lf 4094058517) (lf 4094058517)) (node (lf 14027440328) (lf 981901273039798348) (lf 14027440328) (lf 14027440328)) (node (lf 16040714415) (lf 1044957723190165586) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946378251) (lf 878297596123529256) (lf 7453367402570055188518) (lf 1946378251)) (node (lf 103916399648939) (lf 7084369471799921393704) (lf 103916399648939) (lf 103916399648939)) (node (lf 65426915254355) (lf 1004393985764278284) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643491687329514818043960) (lf 882798990016725000) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1826967) (lf 105564056027200) (lf 882806687940509752) (lf 1826967)) (node (lf 1026937276696404162) (lf 864786791067549742) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 121510733455517) (lf 122610311200804) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018097) (lf 882782497342259212) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 7305739396888977145876) (lf 4765048839)) (node (lf 11745452171) (lf 900822184887795728) (lf 9002956972751445442630) (lf 11745452171)) (node (lf 51132458688525) (lf 954868679756578880) (lf 51132458688525) (lf 51132458688525)) (node (lf 108807751488355205487591464) (lf 1004418178241675324) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5570207763) (lf 3441023) (lf 103359999082532) (lf 5570207763)) (node (lf 11363716799950966112276) (lf 9150368772665060474908) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 133605361361107) (lf 9150548947436481200212) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 666609712007053320) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537051025421) (lf 107213659013160) (lf 9002857878166480322602) (lf 33537051025421)) (node (lf 8389107771) (lf 7822284270745919422504) (lf 8389107771) (lf 8389107771)) (node (lf 66526426882121) (lf 105012756414476) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056315) (lf 1044936275599491080) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 119859854393420) (lf 1044936275599753272) (lf 352291)) (node (lf 113812943986823) (lf 981880382318805038) (lf 113812943986823) (lf 113812943986823)) (node (lf 1585337443753328672) (lf 1004413778718703654) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3293449) (lf 7674674273965792755724) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138699) (lf 3539279) (lf 891794095985967124) (lf 1138699)) (node (lf 855780147877691534) (lf 105561438289936) (lf 1098992666073038928) (lf 855780147877691534)) (node (lf 131405666967755) (lf 9150666030031676768320) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150666052579048063144) (lf 1004423676336767044) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5704491029) (lf 109964249595920) (lf 1044943972181000228) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 900805692481929244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045651) (lf 12818087944) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566549) (lf 801722100888010760) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719730843) (lf 878304194132918326) (lf 7674692309255023198258) (lf 121508719730843)) (node (lf 1581247) (lf 963862685006004264) (lf 1581247) (lf 1581247)) (node (lf 121510733439131) (lf 1004410478975811604) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824769596) (lf 936857579513495560) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 127005338443943) (lf 117660831416406) (lf 891816086218522684) (lf 127005338443943)) (node (lf 40136939708425) (lf 7379535399074901999670) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 1004413778987139114) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 882782498684698636) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 1044912086343942156) (lf 1138823)) (node (lf 7046766631) (lf 900812289282998288) (lf 9003056046445689634876) (lf 7046766631)) (node (lf 128107132035271) (lf 7822284280641524072506) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007269) (lf 122607492595762) (lf 2007269) (lf 2007269))) (node (node (lf 42333143965709) (lf 3162467) (lf 945847186716147748) (lf 42333143965709)) (node (lf 102816619585683) (lf 963886874261880848) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434513) (lf 9150566955237920948296) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1044946177043005514) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 878307490923020316) (lf 7674647266661679644710) (lf 12282159239)) (node (lf 16711622839) (lf 981870488995971100) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319253) (lf 14965997576) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 5905874952) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551816850932691550222) (lf 981891933633462330) (lf 9003001997752602951730) (lf 10551816850932691550222)) (node (lf 1630403) (lf 7084369475098456277038) (lf 1630403) (lf 1630403)) (node (lf 51133398229021) (lf 122608163455012) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445859000902036996286) (lf 1098999263142838280) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 9002758786880050085908) (lf 2483134469)) (node (lf 127555698237606) (lf 1080959575597105168) (lf 990899676335767620) (lf 127555698237606)) (node (lf 120410416439435) (lf 9150548933142830039098) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781927) (lf 1044940129259290680) (lf 16577781927) (lf 16577781927))) (node (node (lf 927837190347636870) (lf 3539321) (lf 990889780730806308) (lf 927837190347636870)) (node (lf 7852154901) (lf 7084306414808068325404) (lf 7852154901) (lf 7852154901)) (node (lf 16107839688) (lf 981902372551442508) (lf 16107839688) (lf 16107839688)) (node (lf 13577380161132323209296) (lf 120959097602136) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 6107389979) (lf 864783491727163427) (lf 7674755353052736733222) (lf 6107389979)) (node (lf 138001260109995) (lf 8855256902879259574312) (lf 138001260109995) (lf 138001260109995)) (node (lf 12618104419557713788950) (lf 860290892316508172) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905775554745) (lf 828760191729549320) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1318945) (lf 954873085252239432) (lf 7674737348549831868472) (lf 1318945)) (node (lf 1026937276495052932) (lf 9150449847353957941294) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 14832844956) (lf 134155384815652) (lf 14832844956) (lf 14832844956)) (node (lf 3162371) (lf 945832893064970252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 7231970434992514236436) (lf 13355901063)) (node (lf 102816082649227) (lf 963872580610506768) (lf 9003056051943247773766) (lf 102816082649227)) (node (lf 51132458639373) (lf 1116998268757835840) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404841) (lf 1004423675799896124) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 82814444134824463330082835) (lf 107212852920336) (lf 891820483057057828) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 7084387479601361141788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133605092909203) (lf 981902374833176662) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 846753699786227720) (lf 16577880275) (lf 16577880275))) (node (node (lf 51131384569877) (lf 878307492130979886) (lf 891806190613872682) (lf 51131384569877)) (node (lf 68723839311901) (lf 9150449844055423057960) (lf 68723839311901) (lf 68723839311901)) (node (lf 8120901705) (lf 1044940126306500620) (lf 8120901705) (lf 8120901705)) (node (lf 8255135803) (lf 936852081955274760) (lf 8255135803) (lf 8255135803))) (node (node (lf 1466531) (lf 954876383787122766) (lf 9003056044246666379320) (lf 1466531)) (node (lf 127008023109831) (lf 9150512897748741242926) (lf 127008023109831) (lf 127008023109831)) (node (lf 876645) (lf 990896932522786854) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 9002839847275296391180) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597722763) (lf 3293523) (lf 8560199058696801173524) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 963880277192015888) (lf 990907372917162066) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 954873077803089992) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150666052578913616040) (lf 1099000917779185732) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117108525670547) (lf 116561319460880) (lf 111056580591652) (lf 117108525670547)) (node (lf 1515577) (lf 9150485866255372320796) (lf 1515577) (lf 1515577)) (node (lf 64327135158293) (lf 122606955347976) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004498644) (lf 909808493555515400) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 121506840682637) (lf 107214598144054) (lf 7305793456577180106802) (lf 121506840682637)) (node (lf 1581121) (lf 92367298854952) (lf 1581121) (lf 1581121)) (node (lf 120410684874907) (lf 1004418175557320724) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093889000144529899582) (lf 1044943972181000200) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 100617059360903) (lf 131954482577520) (lf 7674755365147364638780) (lf 100617059360903)) (node (lf 57730333745223) (lf 7896071254737473241142) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 122606955724842) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 8117459182130410602508) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 747678904554389524) (lf 1204363)) (node (lf 3825541157) (lf 963862685005709328) (lf 9002902928456405270596) (lf 3825541157)) (node (lf 1044949476249747652) (lf 864793391358541882) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274567) (lf 1044957721042681906) (lf 7047274567) (lf 7047274567))) (node (node (lf 10537246859) (lf 3211625) (lf 1098969576328445988) (lf 10537246859)) (node (lf 1089971177395601554) (lf 981902372551442448) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5436448785) (lf 1117002667073142856) (lf 5436448785) (lf 5436448785)) (node (lf 16175194347) (lf 1004418179583852624) (lf 16175194347) (lf 16175194347))) (node (node (lf 12416458901) (lf 954870333855924252) (lf 7453313359374526644262) (lf 12416458901)) (node (lf 16711622825) (lf 7084333443002902364200) (lf 16711622825) (lf 16711622825)) (node (lf 134704470204565) (lf 127558314950664) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621122665) (lf 801731996492808200) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1564833) (lf 900827140743299136) (lf 7674692312553558081592) (lf 1564833)) (node (lf 46734412161093) (lf 7084387489496965791790) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 122608834625572) (lf 6241820701) (lf 6241820701)) (node (lf 1056893) (lf 7674512144379207122956) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 7231925398996240449556) (lf 4630814725)) (node (lf 15570763945) (lf 900819985864507408) (lf 9003002007648207601732) (lf 15570763945)) (node (lf 1053955576127045770) (lf 7600959383852160712768) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642313) (lf 1004410481660166204) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361882121) (lf 3391869) (lf 936849882931986468) (lf 44531361882121)) (node (lf 3825508373) (lf 8855193845887406506012) (lf 3825508373) (lf 3825508373)) (node (lf 50033618214931) (lf 1117024657037197388) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952553) (lf 134153237332056) (lf 17248952553) (lf 17248952553))) (node (node (lf 14698127515) (lf 107213658619944) (lf 9002947947960004640806) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 7379535391378320605224) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108007568553951430) (lf 891817738975625228) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641238713) (lf 97862440861704) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4362346513) (lf 1117002671837872200) (lf 909828285704781880) (lf 4362346513)) (node (lf 47834057990151) (lf 7896107279136445759534) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827031) (lf 860288695038050342) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 1098955282677268492) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133315338245) (lf 3391821) (lf 846758099712180244) (lf 40133315338245)) (node (lf 1548429) (lf 900825483422728208) (lf 945866978328461386) (lf 1548429)) (node (lf 1695823) (lf 8855392024062220468288) (lf 1695823) (lf 1695823)) (node (lf 136905372803301) (lf 1099000917242314812) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161191059) (lf 107214061027344) (lf 107758045659172) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 7379562406379015110684) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8929206032956583854226) (lf 122607492390962) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 936825693675814920) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736280084) (lf 963865988708352046) (lf 6936804531906789441586) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 7822320299542938452008) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978123) (lf 105013292859412) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 1098981670956531720) (lf 16846250171) (lf 16846250171))) (node (node (lf 56627600613383) (lf 963886881576763476) (lf 7748515319844572790844) (lf 56627600613383)) (node (lf 7896134315035445444742) (lf 8855401021365870575662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 942187) (lf 1098983323579875366) (lf 942187) (lf 942187)) (node (lf 3391763) (lf 7748479264659274694668) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11476787339) (lf 3342681) (lf 9002947938064399990804) (lf 11476787339)) (node (lf 4362461201) (lf 109959484866576) (lf 1098999263142838360) (lf 4362461201)) (node (lf 8191291231262545068174) (lf 109959484899400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7181262891) (lf 108864469663814) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108525670533) (lf 131954482479120) (lf 990906273405468708) (lf 117108525670533)) (node (lf 35737953558569) (lf 981870486714155036) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327403610181) (lf 105015977410568) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706416615636) (lf 1044916484389896200) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 121508719730837) (lf 1080971125167358006) (lf 9002893911361545863218) (lf 121508719730837)) (node (lf 141300197728441) (lf 7896161319033439420456) (lf 141300197728441) (lf 141300197728441)) (node (lf 8191345281055680184474) (lf 1044940126843371540) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 990902974870536200) (lf 2105567) (lf 2105567))) (node (node (lf 6715398561535624495238) (lf 864776894657298448) (lf 9002920938456868274236) (lf 6715398561535624495238)) (node (lf 57729796874309) (lf 900819986133090358) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 1044957720505810986) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 909804096448970764) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155659) (lf 3326247) (lf 8117504218126684389388) (lf 155659)) (node (lf 1384489) (lf 1080949679992307728) (lf 945859281747066940) (lf 1384489)) (node (lf 57730333810761) (lf 963870381587398710) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258149) (lf 882810542271004722) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 1098959680724205588) (lf 7453250302387237781643)) (node (lf 7583637521) (lf 131948912148496) (lf 7583637521) (lf 7583637521)) (node (lf 5436465229) (lf 8043735289215570313288) (lf 5436465229) (lf 5436465229)) (node (lf 16040943819) (lf 1099000917913403462) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 756694358065217564) (lf 134148203937828) (lf 5838921751)) (node (lf 8120639529) (lf 9150512887853136592924) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045589) (lf 122608834625544) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 101158828146696) (lf 16712130803) (lf 16712130803))) (node (node (lf 8117414157133615939724) (lf 878307492936286266) (lf 8560199075189475590194) (lf 8117414157133615939724)) (node (lf 1153027620231119008) (lf 8043744278822639026216) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6241869909) (lf 122606686879780) (lf 6241869909) (lf 6241869909)) (node (lf 2056383) (lf 1098992666072973320) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 882786895388770324) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 837765192095219728) (lf 936856480538820676) (lf 57727112224777)) (node (lf 50033081294923) (lf 900822188377571386) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 1004411580903374904) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301739535) (lf 3482023) (lf 828760191729549348) (lf 5301739535)) (node (lf 3825623061) (lf 119855089664016) (lf 3825623061) (lf 3825623061)) (node (lf 7583965201) (lf 1117005965339246668) (lf 7583965201) (lf 7583965201)) (node (lf 16040943791) (lf 122609640079442) (lf 16040943791) (lf 16040943791))) (node (node (lf 12349341846) (lf 1116999920441557020) (lf 7231970444888118886438) (lf 12349341846)) (node (lf 94905178124558541550665770) (lf 9150368779262130241576) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1098999269653250196) (lf 105012755988492) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66527500640313) (lf 990883183660941320) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1826971) (lf 1080971125838446656) (lf 7305793459875714990136) (lf 1826971)) (node (lf 97926681115941660810297348) (lf 9150422825756193669166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 51132995575837) (lf 12818513956) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056881) (lf 801717702841630732) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1105927) (lf 3162439) (lf 8560090972305744085012) (lf 1105927)) (node (lf 10994736881380117200906) (lf 1080963973643681808) (lf 936857580050448454) (lf 10994736881380117200906)) (node (lf 44535388921869) (lf 9150485886046581620800) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205487820840) (lf 936853738470637628) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1204243) (lf 3359103) (lf 882808885621522468) (lf 1204243)) (node (lf 7852236821) (lf 783712102170083356) (lf 7852236821) (lf 7852236821)) (node (lf 102158438020456222074355730) (lf 8855401038958056620110) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 1099000919389798492) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698373275) (lf 1116985077504344104) (lf 828755795830571050) (lf 14698373275)) (node (lf 35738222026781) (lf 837761897989619752) (lf 35738222026781) (lf 35738222026781)) (node (lf 5973401685) (lf 1004417075508805644) (lf 5973401685) (lf 5973401685)) (node (lf 1121531563521933496) (lf 936849882931986440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1581217) (lf 117653516156963) (lf 8117513249515194957880) (lf 1581217)) (node (lf 98531217821732469624815622) (lf 927837185985052718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 5973352481) (lf 1004410480183771174) (lf 5973352481) (lf 5973352481)) (node (lf 3178761) (lf 6936777489418304241676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205152082650513412) (lf 3440975) (lf 8117450179329202356244) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 981890277923356688) (lf 9002956978249003581520) (lf 96218744414351)) (node (lf 12322920481182758551566) (lf 963875881695756352) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132506789159081) (lf 945863686705791044) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161436819) (lf 105564055535632) (lf 936857579513495588) (lf 14161436819)) (node (lf 135802102669479) (lf 8855301932278463594524) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610195) (lf 122604941836296) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121131109) (lf 81366276538376) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914386186389) (lf 1116999921649516590) (lf 7748461271151486107698) (lf 103914386186389)) (node (lf 516155) (lf 900812292772921384) (lf 516155) (lf 516155)) (node (lf 12765696388745191309338) (lf 1004400583371014164) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020102025499227619388) (lf 990899676335603720) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 88859811120682653817520134) (lf 981902379597906006) (lf 7453376421863937851452) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 1080959576402952238) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 882810541734133802) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 7305793435686459179020) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 8117513225325939146764) (lf 1204357)) (node (lf 57727112241189) (lf 819747494782369808) (lf 1098981670956761148) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 9150548930943806783542) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908965) (lf 1004413779524010034) (lf 1908965) (lf 1908965))) (node (node (lf 42333143932939) (lf 3490145) (lf 828753594659684388) (lf 42333143932939)) (node (lf 1369155863667081232) (lf 1080977167783411728) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 44535523123217) (lf 8855401035659521736776) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974507) (lf 122609103208522) (lf 1974507) (lf 1974507))) (node (node (lf 1761431) (lf 878301993364799516) (lf 6789203551122010554406) (lf 1761431)) (node (lf 136902151184567) (lf 954848891231698972) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510330785941) (lf 115461539381256) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 111055640756232) (lf 16577880279) (lf 16577880279))) (node (node (lf 270359) (lf 927848738104918074) (lf 9002956961756329164850) (lf 270359)) (node (lf 614467) (lf 9150666016837537234984) (lf 614467) (lf 614467)) (node (lf 68725718605909) (lf 122607492284452) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 127550328864776) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 81369766330388) (lf 2483101701)) (node (lf 57728185999369) (lf 954858784151683088) (lf 945863679793578052) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 102262903504954) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 105015709204536) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 3408249) (lf 936846584397053988) (lf 11745222791)) (node (lf 7852236851) (lf 6420223628153316507676) (lf 7852236851) (lf 7852236851)) (node (lf 131955422773448) (lf 1080980466318344268) (lf 131955422773448) (lf 131955422773448)) (node (lf 8855513644349823500462) (lf 1098993765584617535) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3959660571) (lf 819747502097350696) (lf 7674728331454972461094) (lf 3959660571)) (node (lf 103916399648923) (lf 7379517376979811090472) (lf 103916399648923) (lf 103916399648923)) (node (lf 65426915254343) (lf 860285394758287372) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445145505848) (lf 936842186350477320) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1564815) (lf 107215269625920) (lf 8117450199120411656248) (lf 1564815)) (node (lf 954873085387358340) (lf 7822284274044454305838) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14832845012) (lf 127556167467044) (lf 14832845012) (lf 14832845012)) (node (lf 17249018049) (lf 891789696731217932) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 7748461254658811691028) (lf 11208351879)) (node (lf 15772016811) (lf 102259682131984) (lf 990900775847395398) (lf 15772016811)) (node (lf 51132727140421) (lf 963875879145537600) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807751488355205353373736) (lf 105015977639996) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5570224147) (lf 3506559) (lf 990895278289027108) (lf 5570224147)) (node (lf 11363716799950965997588) (lf 783712105391308828) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 120410819158163) (lf 9150566961834990714964) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 76968229961736) (lf 16846332147) (lf 16846332147))) (node (node (lf 51129505521677) (lf 819750800632234030) (lf 7674728333653995716650) (lf 51129505521677)) (node (lf 68723570860061) (lf 7896071247040891846696) (lf 68723570860061) (lf 68723570860061)) (node (lf 5973385289) (lf 122604942458892) (lf 5973385289) (lf 5973385289)) (node (lf 8389615723) (lf 1098979471933243400) (lf 8389615723) (lf 8389615723))) (node (node (lf 417827) (lf 131954482479180) (lf 1098979471933505592) (lf 417827)) (node (lf 127008023060679) (lf 1080959575597350958) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585337443753263136) (lf 945860936248999974) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3326217) (lf 828739303156154380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2885787659) (lf 3162451) (lf 8560181044298291658772) (lf 2885787659)) (node (lf 1071961176664260774) (lf 109956263641104) (lf 8560280156475442823248) (lf 1071961176664260774)) (node (lf 114912858300559) (lf 1080969472007602240) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855486620552901755048) (lf 1044942878508122180) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182981046450943836164) (lf 10939367440) (lf 1098987168514752548) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 7822320292945868685340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995624981) (lf 14965571592) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 828743699054886920) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 88521223348365) (lf 864791194952532022) (lf 846774592386596914) (lf 88521223348365)) (node (lf 1564859) (lf 981877083783921704) (lf 1564859) (lf 1564859)) (node (lf 138003542139083) (lf 909832138022010900) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 945864778902454280) (lf 1056887) (lf 1056887))) (node (node (lf 100616656707719) (lf 1117012567442522202) (lf 8117459208518689669180) (lf 100616656707719)) (node (lf 48933703852103) (lf 7379562420672666271798) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 1004417077522071594) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 8117450174931155845132) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1098955282677694476) (lf 1204359)) (node (lf 31338833174537) (lf 92364077334544) (lf 7674737355146901635140) (lf 31338833174537)) (node (lf 128107132035269) (lf 7896071256936496496698) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876165) (lf 990896933328093234) (lf 1876165) (lf 1876165))) (node (node (lf 9887580933094851559428) (lf 3309923) (lf 91265370996772) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 1080980466318344208) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448841) (lf 981894678251782216) (lf 5436448841) (lf 5436448841)) (node (lf 7584211023) (lf 1044957722653294666) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429642887) (lf 900827138327379996) (lf 9002812839971183280166) (lf 14429642887)) (node (lf 12953526441) (lf 1116978477817331740) (lf 12953526441) (lf 12953526441)) (node (lf 134705007206597) (lf 120959097602056) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 120952453365768) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319067) (lf 1116999922454822970) (lf 9003056040948131495986) (lf 1319067)) (node (lf 1663171) (lf 8855256906177794457646) (lf 1663171) (lf 1663171)) (node (lf 68725718605853) (lf 107764957872164) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 1099005860212703240) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 6567806583544469602324) (lf 4630618117)) (node (lf 15570641062) (lf 1116988373152940048) (lf 1044942872669519940) (lf 15570641062)) (node (lf 129206509461643) (lf 9150566947541339553850) (lf 129206509461643) (lf 129206509461643)) (node (lf 15503777959) (lf 1098983324787834936) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973577) (lf 3187075) (lf 1044932977064558628) (lf 1140973577)) (node (lf 4094107685) (lf 7379454319987958022172) (lf 4094107685) (lf 4094107685)) (node (lf 1728595) (lf 1117010363385823308) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 122610311200856) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537361555) (lf 864783498371137576) (lf 936839987864404006) (lf 10537361555)) (node (lf 138001260109979) (lf 9150404808059149271080) (lf 138001260109979) (lf 138001260109979)) (node (lf 12618104419557713690646) (lf 1004406080392364044) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775456441) (lf 882803388063301640) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214830097) (lf 963880284506996808) (lf 891813887195267128) (lf 2214830097)) (node (lf 1630279) (lf 864786794288775214) (lf 1630279) (lf 1630279)) (node (lf 121510666338460) (lf 1004396186532397094) (lf 121510666338460) (lf 121510666338460)) (node (lf 3187075) (lf 76971719819276) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 7305757411287486660628) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 1080966172666970128) (lf 936859779073704010) (lf 8633913991695749628042)) (node (lf 12249052440094493458500) (lf 105561438388288) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136904835915977) (lf 1044940129527726140) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10134659219) (lf 92369915805712) (lf 909834881834975268) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 7379535384781250838556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929206034056162730178) (lf 1117012562677792858) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 882782497342062600) (lf 16577880243) (lf 16577880243))) (node (node (lf 51131384569869) (lf 900827139535339566) (lf 8117477213021594533930) (lf 51131384569869)) (node (lf 8389107741) (lf 864783495753891880) (lf 8389107741) (lf 8389107741)) (node (lf 12691900403601495457864) (lf 1044957718492545036) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846315739) (lf 103359999082504) (lf 16846315739) (lf 16846315739))) (node (node (lf 10773348921001831055364) (lf 963883583041880142) (lf 7305793462074738245692) (lf 10773348921001831055364)) (node (lf 118211393151111) (lf 8855392014166615818286) (lf 118211393151111) (lf 118211393151111)) (node (lf 942181) (lf 1004423674323501094) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 7231970430594467725324) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10403029131) (lf 3342675) (lf 9002920916466635718676) (lf 10403029131)) (node (lf 4362461225) (lf 981894675969933328) (lf 1098993765584666706) (lf 4362461225)) (node (lf 113813078204559) (lf 981894675969966152) (lf 113813078204559) (lf 113813078204559)) (node (lf 1925227) (lf 1004413780866187334) (lf 1925227) (lf 1925227))) (node (node (lf 10537312389) (lf 117660831105040) (lf 990902974870536228) (lf 10537312389)) (node (lf 4362543159) (lf 900805695703154716) (lf 4362543159) (lf 4362543159)) (node (lf 51133264076869) (lf 105015306240008) (lf 51133264076869) (lf 51133264076869)) (node (lf 136355885498596) (lf 936830091722391560) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 121508719763613) (lf 954870335600754742) (lf 7674728338052042227762) (lf 121508719763613)) (node (lf 4362575929) (lf 7822347321140702724136) (lf 4362575929) (lf 4362575929)) (node (lf 138003407855771) (lf 105013293285396) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 1098987168514752520) (lf 2105595) (lf 2105595))) (node (node (lf 127005875364007) (lf 136352529088632) (lf 7748542341442337062972) (lf 127005875364007)) (node (lf 48933166964745) (lf 8855301946572114755638) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 990896932791222314) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 8560181039900245147660) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 765693303332306964) (lf 1335435)) (node (lf 2751766537) (lf 1080956277062172688) (lf 7674755369545411149892) (lf 2751766537)) (node (lf 127556839325892) (lf 900822185156345914) (lf 127556839325892) (lf 127556839325892)) (node (lf 7047274535) (lf 1098983324385181746) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246853) (lf 3309929) (lf 801734195516096548) (lf 10537246853)) (node (lf 1089973376418857106) (lf 1080981565829988368) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843418129) (lf 954876376337989708) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 114362027802704) (lf 16175194343) (lf 16175194343))) (node (node (lf 101165808402580) (lf 963877533110681628) (lf 7748461264554416341030) (lf 101165808402580)) (node (lf 1116998273120780456) (lf 7379481348182792060968) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1098999269653364932) (lf 134153237331976) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 70926621122649) (lf 828753594659684360) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1826977) (lf 107215269232704) (lf 846777890921480248) (lf 1826977)) (node (lf 55531042086981) (lf 7379535394676855488558) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389369933) (lf 122609103093796) (lf 8389369933) (lf 8389369933)) (node (lf 8658067521) (lf 7748299120674179547148) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 7305712375291212873748) (lf 10000375941)) (node (lf 1400875) (lf 100060658843664) (lf 9003056050843736145988) (lf 1400875)) (node (lf 1053962173196812426) (lf 7822320312737077985344) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528037642281) (lf 891816085010505788) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 3416479) (lf 101160975794212) (lf 5435957261)) (node (lf 7852204069) (lf 9150341751067296202780) (lf 7852204069) (lf 7852204069)) (node (lf 102158438020456222141603906) (lf 131949717749836) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175145169) (lf 134155384815704) (lf 16175145169) (lf 16175145169))) (node (node (lf 12550627475) (lf 963877533915988008) (lf 8560280133385698639910) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 837761894768394280) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917328870719638) (lf 1004411577950584844) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956185273) (lf 990889780730806280) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270353) (lf 109964250021960) (lf 936849883469054008) (lf 270353)) (node (lf 56630687883271) (lf 8043681231726390607918) (lf 56630687883271) (lf 56630687883271)) (node (lf 1827023) (lf 1004403883113906214) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 7231871351402665394188) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926016521) (lf 3457357) (lf 8117414150532183326740) (lf 40134926016521)) (node (lf 12617859212) (lf 105558217064464) (lf 9002956974950468698186) (lf 12617859212)) (node (lf 44535523139655) (lf 9150539929242110165056) (lf 44535523139655) (lf 44535523139655)) (node (lf 136904835899561) (lf 891820491177246788) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013723795) (lf 100066497314832) (lf 990899676335603748) (lf 12013723795)) (node (lf 101717107957927) (lf 864776895462899740) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929206034056095482002) (lf 122608163479612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 76971719622664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280076) (lf 963877534318641198) (lf 7231952437086679138354) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 7896107275837910876200) (lf 12953559197) (lf 12953559197)) (node (lf 51133398212635) (lf 122605478903828) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 891820483057057800) (lf 16846119099) (lf 16846119099))) (node (node (lf 56628003266567) (lf 981901280086278228) (lf 882808886963765308) (lf 56628003266567)) (node (lf 8486430125394151096454) (lf 9150548926545760272430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876579) (lf 1099000915765919782) (lf 876579) (lf 876579)) (node (lf 3277077) (lf 846753701665669132) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13624270987) (lf 3359067) (lf 945837291514511380) (lf 13624270987)) (node (lf 7583834159) (lf 113254932774928) (lf 1099005860212703320) (lf 7583834159)) (node (lf 8781650092566125297806) (lf 8855365006862502707272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958123) (lf 122608834773062) (lf 1958123) (lf 1958123))) (node (node (lf 954848892909928580) (lf 136350381572112) (lf 1044949469739221028) (lf 954848892909928580)) (node (lf 66524816023607) (lf 1080949679992700956) (lf 66524816023607) (lf 66524816023607)) (node (lf 48933972254741) (lf 122608163454984) (lf 48933972254741) (lf 48933972254741)) (node (lf 136355885383892) (lf 1098959680723648520) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 121508719730829) (lf 1116992774085738550) (lf 7453376416366379712562) (lf 121508719730829)) (node (lf 869299194305118368) (lf 8043735271623384268840) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9224371956933029675162) (lf 1044957719029415956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 1098989367538040840) (lf 2105535) (lf 2105535))) (node (node (lf 8486322024707362447522) (lf 900805692213133328) (lf 936852082492309564) (lf 8486322024707362447522)) (node (lf 44535120437257) (lf 7822320307239519846454) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 1098983323848310826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 8117477196528920117260) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 8560226075896518934540) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1116978477548142608) (lf 9002956967253887303740) (lf 2751782949)) (node (lf 48933703852041) (lf 1080963973643862070) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 1004410480989077554) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3408225) (lf 9003001981259928535060) (lf 1155085)) (node (lf 7583834129) (lf 136347495530512) (lf 7583834129) (lf 7583834129)) (node (lf 44535523155985) (lf 8855392028460266979400) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846250187) (lf 936859785985917002) (lf 16846250187) (lf 16846250187))) (node (node (lf 1237139) (lf 878294296783290396) (lf 1044956066809085988) (lf 1237139)) (node (lf 66524816023593) (lf 7896161312436369653788) (lf 66524816023593) (lf 66524816023593)) (node (lf 64327135043605) (lf 122609103093768) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 103358119837704) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414155484147122316) (lf 900827140340645946) (lf 9002920932959310135346) (lf 8117414155484147122316)) (node (lf 1597507) (lf 9150548923247225389096) (lf 1597507) (lf 1597507)) (node (lf 6241869901) (lf 105014769303588) (lf 6241869901) (lf 6241869901)) (node (lf 2023663) (lf 115454627168264) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3440955) (lf 891794094777729044) (lf 1089541)) (node (lf 3825541129) (lf 864786790262095888) (lf 8117504248913009967172) (lf 3825541129)) (node (lf 58829174317131) (lf 954865381221695546) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577798375) (lf 1004413779926663224) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301985295) (lf 3277173) (lf 846774590507466788) (lf 5301985295)) (node (lf 7852204083) (lf 1117024657037197328) (lf 7852204083) (lf 7852204083)) (node (lf 132505178595529) (lf 113258019799116) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 990907379560972370) (lf 16040911055) (lf 16040911055))) (node (node (lf 12349341844) (lf 107212853706780) (lf 8560136018197622521894) (lf 12349341844)) (node (lf 94905178124558541550665754) (lf 783718702461075496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761367) (lf 122604942032908) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 1044926379994693640) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237135) (lf 1116998271643877440) (lf 7674728341350577111096) (lf 1237135)) (node (lf 97926681115943859833552900) (lf 837765196524503086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68725718556701) (lf 14965997604) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969217) (lf 828739301008506892) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 9002812830075578630164) (lf 2617319431)) (node (lf 90068884532267569981440010) (lf 1116992771199516688) (lf 8117504250012521594950) (lf 90068884532267569981440010)) (node (lf 51132458688581) (lf 900825486912454720) (lf 51132458688581) (lf 51132458688581)) (node (lf 108807456308923179341512744) (lf 1004417078730031164) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812111379) (lf 3383707) (lf 909830483788398628) (lf 1812111379)) (node (lf 7852040213) (lf 7822203199355556839452) (lf 7852040213) (lf 7852040213)) (node (lf 120410953392339) (lf 9150548944137946316878) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 1099005865245966440) (lf 7852679219) (lf 7852679219))) (node (node (lf 8043618171440365453450) (lf 1116999921246863400) (lf 8117396148228301717546) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 7379562412976084877352) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973401673) (lf 945860934504169484) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410315186360) (lf 101160975794184) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 303139) (lf 117653516156995) (lf 9002956965054864048184) (lf 303139)) (node (lf 118211393167559) (lf 954858784151928878) (lf 118211393167559) (lf 118211393167559)) (node (lf 1585337443753328720) (lf 1004411579695415334) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3211529) (lf 8117369110137863028748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152083120300038) (lf 3457359) (lf 9002893894868871446548) (lf 9740205152083120300038)) (node (lf 131403384971431) (lf 1080969471201902608) (lf 990906273405534288) (lf 131403384971431)) (node (lf 12322920481182758518798) (lf 8855419045659984740416) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 136904835670185) (lf 1004418178778546244) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7748434236364146507923) (lf 107215269134352) (lf 945864778902454308) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 9150449837458353291292) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972369429) (lf 105013292728328) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131093) (lf 747678904554258440) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506572230805) (lf 95668451377198) (lf 9002839868166017318962) (lf 121506572230805)) (node (lf 516151) (lf 927833887450169384) (lf 516151) (lf 516151)) (node (lf 121510733439179) (lf 1004406080929234964) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 1044942872669356040) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100617059377319) (lf 1080981571400237142) (lf 7674737350748855124028) (lf 100617059377319)) (node (lf 48933166964805) (lf 1116988373421981742) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 1004410480452206634) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 7453367388276404027404) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 9002956940865608237068) (lf 1335429)) (node (lf 3825541159) (lf 837761893560287248) (lf 8560280145480326545468) (lf 3825541159)) (node (lf 114912455614661) (lf 7379562422871689527354) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 1004418177570586674) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559941) (lf 3514795) (lf 846767993437601828) (lf 15944059559941)) (node (lf 1466419) (lf 1117005965339246608) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 9150548940839411433544) (lf 7583965263) (lf 7583965263)) (node (lf 1974501) (lf 990902981514461258) (lf 1974501) (lf 1974501))) (node (node (lf 12282159251) (lf 878304192388087836) (lf 6936777503711955402790) (lf 12282159251)) (node (lf 12416639145) (lf 8043744272225569259548) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 122609640030216) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 114354578292744) (lf 16577880247) (lf 16577880247))) (node (node (lf 221207) (lf 954870335869190202) (lf 1044932977064869938) (lf 221207)) (node (lf 680003) (lf 1080956277868068904) (lf 680003) (lf 680003)) (node (lf 51133398294557) (lf 105015708942372) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 134148203937800) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 1044916484390027284) (lf 4630585349)) (node (lf 128105521160359) (lf 963865983540641808) (lf 8117513256112264724548) (lf 128105521160359)) (node (lf 99740291233316286277107722) (lf 9150539925943575281722) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911015) (lf 122607895248952) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706439) (lf 3424633) (lf 945853783786012708) (lf 13892706439)) (node (lf 3422855189) (lf 6715371533333206204444) (lf 3422855189) (lf 3422855189)) (node (lf 16107839694) (lf 1117009263874179148) (lf 16107839694) (lf 16107839694)) (node (lf 1974385) (lf 1098993770618060882) (lf 1974385) (lf 1974385))) (node (node (lf 6107144219) (lf 878301994170105896) (lf 882796792335859750) (lf 6107144219)) (node (lf 138001394393267) (lf 819747496258879528) (lf 138001394393267) (lf 138001394393267)) (node (lf 48934106488855) (lf 1004400582834143244) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955257345633878072) (lf 93464394285064) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1826959) (lf 109964249628744) (lf 8560172056890246201400) (lf 1826959)) (node (lf 1026930679425286276) (lf 7896071250339426730030) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 121510666338460) (lf 127558314950692) (lf 121510666338460) (lf 121510666338460)) (node (lf 17248952513) (lf 909804095509135372) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 828743701202665492) (lf 13355835527)) (node (lf 12550758539) (lf 927843783054671888) (lf 1044943972181147718) (lf 12550758539)) (node (lf 44535388872717) (lf 981890277923455040) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 122608163684412) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570256915) (lf 3539327) (lf 1044938474622779428) (lf 5570256915)) (node (lf 1499191) (lf 7084369465202851627036) (lf 1499191) (lf 1499191)) (node (lf 133604958691475) (lf 1117009264142909524) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662547) (lf 801717702841434120) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537050976269) (lf 837765199141748782) (lf 882798991359115306) (lf 33537050976269)) (node (lf 4362575901) (lf 8043645199630836695080) (lf 4362575901) (lf 4362575901)) (node (lf 8120901717) (lf 990896930777956364) (lf 8120901717) (lf 8120901717)) (node (lf 8389615707) (lf 882808885621522440) (lf 8389615707) (lf 8389615707))) (node (node (lf 1368227) (lf 136352529055820) (lf 8560280143281303289912) (lf 1368227)) (node (lf 118210990497927) (lf 1116988373153185838) (lf 118210990497927) (lf 118210990497927)) (node (lf 1585337443484827680) (lf 105014501244966) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3178765) (lf 8117396131735627300876) (lf 3178765) (lf 3178765)))) (node (node (node (lf 5033271307) (lf 3227987) (lf 9002902902068126203924) (lf 5033271307)) (node (lf 1071961176664260750) (lf 927851479636181008) (lf 9003002014245277368400) (lf 1071961176664260750)) (node (lf 131405666967751) (lf 1116998269026631744) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150634525732254580904) (lf 1044957722250641476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10537312403) (lf 13086851088) (lf 936859778536783908) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 8043681221830785957916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135158341) (lf 105014500835336) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320661) (lf 846758097832804360) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 103914654638229) (lf 900819991971561526) (lf 8117414167024857743410) (lf 103914654638229)) (node (lf 1564855) (lf 1080956277062467624) (lf 1564855) (lf 1564855)) (node (lf 121510733373595) (lf 1004413777510744084) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 108857557303304) (lf 1056879) (lf 1056879))) (node (node (lf 127005875314855) (lf 119859854671962) (lf 8560181066288524214332) (lf 127005875314855)) (node (lf 57729796874311) (lf 864791189114060854) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 1004418177033715754) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 8560172032700990390284) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 8560280119092047478796) (lf 1335431)) (node (lf 57728185999399) (lf 927833887449874448) (lf 891820484265033796) (lf 57728185999399)) (node (lf 1044949476249747652) (lf 8855301948771138011194) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443547845) (lf 1004423675128807474) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797105876965343236) (lf 3342691) (lf 990883183660941348) (lf 9887797105876965343236)) (node (lf 837769598262853778) (lf 1117009263874179088) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 44535388905489) (lf 9150666034429723279432) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449960527) (lf 1098989372571549770) (lf 7449960527) (lf 7449960527))) (node (node (lf 14429905047) (lf 107212853313564) (lf 6936804525309719674918) (lf 14429905047)) (node (lf 136902151184553) (lf 6715398561528040243240) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510330671253) (lf 122610311200776) (lf 121510330671253) (lf 121510330671253)) (node (lf 9150697582724241866934) (lf 127550328438792) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319063) (lf 107214866972730) (lf 7231970454783723536440) (lf 1319063)) (node (lf 1728707) (lf 9150404811357684154414) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 122608700391460) (lf 6241820749) (lf 6241820749)) (node (lf 8658067577) (lf 666609713080860684) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 9002776801278559600660) (lf 2483200005)) (node (lf 127555698237606) (lf 95665833492496) (lf 1098986069003272260) (lf 127555698237606)) (node (lf 1053962173398212802) (lf 981886981670387770) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9076870068535266164902) (lf 1099000916973879352) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898505) (lf 3219847) (lf 1098976173398310948) (lf 44531361898505)) (node (lf 4094107669) (lf 756690504405811228) (lf 4094107669) (lf 4094107669)) (node (lf 47834460741651) (lf 1117012562409111628) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194321) (lf 127556167467096) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537361547) (lf 900827139132686376) (lf 8117504232420335550502) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 819747499480105000) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 135804116164807) (lf 882810539720867852) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 891810587452260360) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4362346525) (lf 981894683016511560) (lf 8560181064089500958776) (lf 4362346525)) (node (lf 47834058006599) (lf 900815588086579246) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832795804) (lf 860285396503117862) (lf 14832795804) (lf 14832795804)) (node (lf 3219847) (lf 990868890009763852) (lf 3219847) (lf 3219847)))) (node (node (node (lf 891803995751956615) (lf 3342667) (lf 7674692292762348781588) (lf 891803995751956615)) (node (lf 1548459) (lf 1116994970222805008) (lf 8117504252211544850506) (lf 1548459)) (node (lf 12249052440094493458444) (lf 8855365002464456196160) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835915945) (lf 1044957721713770556) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403094675) (lf 107213658325008) (lf 936856480001851428) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 837755297698627612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8043744303020015894674) (lf 1117024657305698416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 891789696731021320) (lf 16846315731) (lf 16846315731))) (node (node (lf 85835946946058649289785356) (lf 95668450983982) (lf 936842186887659562) (lf 85835946946058649289785356)) (node (lf 12953559227) (lf 900812289551695912) (lf 12953559227) (lf 12953559227)) (node (lf 1794139) (lf 1098983321835044876) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 990895278289027080) (lf 16846315707) (lf 16846315707))) (node (node (lf 1368103) (lf 1117005970372755534) (lf 7453367414664683094076) (lf 1368103)) (node (lf 127007486173319) (lf 9150539919346505515054) (lf 127007486173319) (lf 127007486173319)) (node (lf 876647) (lf 1044940128051331110) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 7305757406889440149516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11476770955) (lf 3424599) (lf 936830092259754004) (lf 11476770955)) (node (lf 3154452497) (lf 1080973869248479248) (lf 9003002015344788996178) (lf 3154452497)) (node (lf 131405532717199) (lf 1080973869248512072) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960523) (lf 936857586962661446) (lf 7449960523) (lf 7449960523))) (node (node (lf 14295474325) (lf 119859854393360) (lf 1044946171204288548) (lf 14295474325)) (node (lf 3825655849) (lf 954848888547278876) (lf 3825655849) (lf 3825655849)) (node (lf 64327672078421) (lf 122607492284424) (lf 64327672078421) (lf 64327672078421)) (node (lf 136355885498580) (lf 81369766199304) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 103914386137229) (lf 963877534855512118) (lf 7748515314347014651954) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 8855364989270316662824) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138003407790235) (lf 122605479329812) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 936859778536783880) (lf 2105591) (lf 2105591))) (node (node (lf 127005338427527) (lf 756690501989793808) (lf 909830484728037436) (lf 127005338427527)) (node (lf 57729259986953) (lf 9150449851752004452406) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 1004423674591936554) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 9002902897670079692812) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 801722100888141844) (lf 1597579)) (node (lf 7046766629) (lf 1116985074618007568) (lf 909834882774548548) (lf 7046766629)) (node (lf 127557309112518) (lf 7822320309438543102010) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449927751) (lf 1099000916571226162) (lf 7449927751) (lf 7449927751))) (node (node (lf 85771370446980) (lf 3342697) (lf 846770192460890148) (lf 85771370446980)) (node (lf 8929061901273685835922) (lf 1117010363385823248) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965257) (lf 963883575726948428) (lf 7583965257) (lf 7583965257)) (node (lf 16175194319) (lf 122609505861712) (lf 16175194319) (lf 16175194319))) (node (node (lf 10738647188) (lf 981891931620196380) (lf 828753596807315494) (lf 10738647188)) (node (lf 1531963) (lf 783718699239850024) (lf 1531963) (lf 1531963)) (node (lf 990909030104334484) (lf 134155384815624) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306077785) (lf 846767993437601800) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269911) (lf 927848738507571264) (lf 8117414170323392626744) (lf 1269911)) (node (lf 97926681115943860034904130) (lf 837765193303277614) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241755165) (lf 114362027737124) (lf 6241755165) (lf 6241755165)) (node (lf 8658034801) (lf 8117234002149041668108) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 7674647256766074994708) (lf 13221601413)) (node (lf 58827831894059) (lf 927841584031383568) (lf 7674755370644922777670) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 7896107289032050409536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 891817742196850748) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2214731785) (lf 3441021) (lf 990893079265738788) (lf 2214731785)) (node (lf 7852204053) (lf 756690507627036700) (lf 7852204053) (lf 7852204053)) (node (lf 102157552558725185994768402) (lf 136347764326476) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952529) (lf 1044956072647655516) (lf 17248952529) (lf 17248952529))) (node (node (lf 14698111123) (lf 981877088682983464) (lf 9003001991155533185062) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 7822257249148155150376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1108007568553951382) (lf 909832137485139980) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284712) (lf 1044932977064558600) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 532513) (lf 113262784528460) (lf 8560226100085774745656) (lf 532513)) (node (lf 98531217821735768226848834) (lf 8855337970971087274030) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6241853521) (lf 860290894061338662) (lf 6241853521) (lf 6241853521)) (node (lf 3318163) (lf 7674593209172499939340) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 3490125) (lf 9002857866071852417044) (lf 9740061023700435124228)) (node (lf 1433647) (lf 927847081589604368) (lf 990902974870650954) (lf 1433647)) (node (lf 61028197556295) (lf 954868682440998976) (lf 61028197556295) (lf 61028197556295)) (node (lf 128108474212521) (lf 1004411581708681284) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14161207443) (lf 107214597963792) (lf 1044942872669356068) (lf 14161207443)) (node (lf 101717107957911) (lf 7822284264148849655836) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 122608700391487) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 990868890009567240) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 981880387217866798) (lf 7305739413381651562546) (lf 85837127663780156267462668)) (node (lf 105565801365660) (lf 8043681228427855724584) (lf 105565801365660) (lf 105565801365660)) (node (lf 67626072694859) (lf 860278798225293332) (lf 67626072694859) (lf 67626072694859)) (node (lf 1130536563082215610) (lf 909834881834975240) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 88858040197222780681601030) (lf 1080980471888609364) (lf 8117450201319434911804) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 963865986091106350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 1004400584847409194) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 8117414146134136815628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11476885643) (lf 3391835) (lf 8117513229723985657876) (lf 11476885643)) (node (lf 7583686673) (lf 116553870311440) (lf 9003056064037875679324) (lf 7583686673)) (node (lf 8781650092566125265038) (lf 9150512912042392404040) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056427) (lf 1004423676470984774) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 136352529055760) (lf 1098992666072973348) (lf 1237015)) (node (lf 66524279136297) (lf 1116978477548535836) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327403610133) (lf 107764957872136) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 91262015537160) (lf 8121147479) (lf 8121147479))) (node (node (lf 6936696433977169445004) (lf 1116999922186387510) (lf 891810588660383794) (lf 6936696433977169445004)) (node (lf 1153027620231151800) (lf 8855392010868080934952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224371956933029609626) (lf 1098983322371915796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 114355115524104) (lf 2056439) (lf 2056439))) (node (node (lf 8486285992611741450374) (lf 85767007469584) (lf 8117504244514963456060) (lf 8486285992611741450374)) (node (lf 57730333745221) (lf 8855337975369133785142) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 1099000916034355242) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 8560199054298754662412) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p33919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xce29b2c27f176513661cb80db09b14d8e1cb84d8a6c3186c024935f8c92019444ec89d0f97220c3e5535d82160bba9adc1cf0c5607f219ec36d06794d6609c8184a6af1e5c371876684e30dc4138535586d6070c1be53538c0619229a8c26d269f1aa435285fc8aab14a42aa43a187120e829a6c1cb00da09129a5c421083a11bc1f05349a69248d41fb9216a693100c1f5924ea68f100c30183a4a68b1144227844524414d0e5e08c4504f629e2768c0bd01823b429a0c77f0eea1d1a99fc10d0a7d4cf61b686cd0da20cfa99dc195033e047a99cc36d0d9a1b4419c5337839601c412248419106210299ac195033e0492999c6130de91f7e41687dea66317ac2f6875ea56b18d495a532f81d6056a996c7850f021dfc0fa82f1034e09ca995c54f0b954ca63ce8376a64f1e9425285cca64b026c0b6804d00494c8e40387f4a6430e4c2de85bb07c11cd639a873d0f254c7e0388242a63b092c126843c824f09e41418a268247048c0cb8126a637039426e42d786ce0b5a98cc7bf10794c5e01783a2a62b0e4c02780b107c14c4e16e92b4a62301e421c530f8b764aec012813503614c36252848f14f905662e681592617221c984c8bd0fc54c1e086812483ff073c0ff530580f210ea95ac1cf25690e161b587ad061a0e12981c36b070911f62de80b108f94c0603c843ca5ff1d54265857ca5fb20d4446c88f11194bee08581c50616049297bc75302660c9a978c36d0eb61a6c3c952ef8b720db43ae8792a5d701041d752e78db6039414d41898d9617f438386f8830f061c0ca8188a5c7188c02583c4a5b3082c715d2a1108b018c3e3c7f70f7f22dc3e340b7816e18348e545ff807a027a05bc615016d0406009809e816f3d1c85e8225020217fc9508f472356100c3098101016e46ec1c691cd0bfe1fec3df884107460e94224844709be141c7e691c9209e1ede0bc85b68f6b12d428e474984fe191a3a2c7490eee1d12080c02d217902de05b8389020102de05b81018c2a46aa05bd2e30bce178c21e80b72392184c8e692e725c63d1c20192eb10761ed442283990c72179c2f185e108764bbc8de8421089a31cc28e84c70202011402492f6820318e41cc8613239a4b8c7a3840325d620ec3da884525de108422d883d0f6e1f1c9608f470bce17848da83df00aa447c10c8064816f184c8e692e725c63d1c20192eb107a1edc3e3883b0f6a21b442283990c72179c2f18e2b25e2155c2b392d92386413c36284c3097a000c08080cf08764bbc8de8421016e113c7e692db807a05e404f40b78b0631cc2d58aeb18f61e6c96d80b700c14bc697185e70bc610f2973c5070a0213bc82791c92386036c97352eb8bfe179c2f183a50a0213bc975843ca5c73d1c30991cd0bfe006c03c8fcd005218548d5838908064bec97183a525e24b9c8e452fb9e8e01e47e680290bfe21043df87fb217a4be611292a0a5e3114c22392f0a5cf179c2f284df09de4b9a97bc3df23694bd60e08120a5db4bb48d552f3843e4a82978d1bb00f23f32977c45b08d246d430d804907854bb62018f46a5d747242b391c2a5d31c5408b82eca5cf470c2b384daa5cb1abc25641d5806a072c30581d4a5c70e241d1802f1e8d4b8635d86b50f254b7e36c875d05394b7638a81170a7d4b6e0dc81930b961fac4638884a5b3155c2b391c325af0e3c36280cb09851f7645087dc909f213c45a87ce8e631cc439b8792a5ab00fc1d752d38332065c138878705dd4b463508270a5870e5496152cf8c5608bc171805104014b3608d92cb823206c2961c68b010610ea06bc75b0671035606b80d503611ffe96187fe88fb1aac23e52c986e209ba946c5bd0d5612020b6c16302da026c0d880d5039e027c012816302da4a32955c1d3255520162de847c8f871f0c402484991062122963c8b5109d4b163da8844a58722d444c485d914a217242ac39110a9201e45a880690e304340d847bb8f7621c2960c61b0785226e3db889aa57f184495f48099012202a95fc391082a0eba42ac6170a360eca135c37104d520263df88549003200445b8808a57b22d43ff47d9911622943ec52bb8222045401252b98226043c01252b78212041c012438386d60e0a95ac05504014ace1ac81c307054ac606c829a8dfb1df43bc824b04dd1bde37e85e50ded4abe957830305ea0c0459a52afa55e2fdc17b8b52a55f0be41828b2aa55b2a5c2a48a929f9f3f3c05c8f48a5570364368829aa55307040858124a3a304dc09d843ca17f474416190bea54f0fa420183ff1edd4a860e381d4a53b073c2f6829504054a6694e92a12531458e8b192a705420ad485652a7a2d60a8c8644fc59f8a3ea41588fe2a5434a8486882a322e14a963be8775049e0cf294ed29d05720a8415a90b6a5471df43ba813906754a8615382bd214d4a4694889a5253f239c13f8952a5234a444b0827b11f54a6694c929da53a0ab416190a4a53b430c1549166a53709f41438a24a53342e48ad82b123454a5694a8499093e4a5e2528a6ca52b4a5454284a118ed4a5624a9293893629da8b1d16321760aa48cd529184fa0a1c46d528f809a4a3602881b0a51709f41438a34a5130c3c0858122a50f153c2a28cd0a50b00fc1d95283807a03f2765d2831d9600a40168f969d974a0c77280331d954a0e0158031006e3b32940c1bf06ed) (ReplayFast.packedGroup 6 0x502e2d0879b0b99502612487750ef20cf40d093e2a80f0924a02d3e30f020cf2194c751065121c62dd8870a8071ebc36054018ed24ffe4538830909b213444553fd81ea03bc01253fb90ee14d29fcc4c7267d4d463d29351264d4fde3fe8842a7eb1d4c2128564a7e74ae4177411d85e604729f8c0a708cd4fbe3d793e0a7db1d742c053e1838a4f829f5c68f0bf94fa62c0857f098e16da9f3c199034e04729f2c10b05d94f8e12492c8a7c30c5498153df828a15fa9eec7690fd31fa446153db8332069c08f53d9a6a217329ebc62b03fd4f5630a83aaa7a704ec2bf53d18c6a0f7a9e7c82d11814f360e080f703014f2e0a2875d0afd4f263c38540a78f03a408f53c5a5fa17329e1c10b02414f060ae930b0b994efe3d9883aa77b1a8496453ab8d564b229cec7510ed14dde30883aaa6cf1eec41f53618892435a9aec0f7023d4d463b49347914e221a995c80d0fe14ca63e08884912b064c44a5325878e150298fc6a104d94c764158890a62f039436d829ca5e7002400a80fca5b3229c3b552d3807a4c92960c6130d2109be0e7826ea5030dbc9ae48cf86e24d42466c3f726c105660dc8158919700b496c48c9839e4e72463d38d26ed23163d0932a917b0db49d548bb805e4d1a45bc37126cd049e1428126916b0d8c99448b187124c5a454c67b263d22961ca931c911f066c969488387164b02440c60525e509160e58244848f072c12342438396090a218c38d08610efe1c583be878b0e2c1e242d986ce0b620f2c1c903c907860e481e083c707240f141df8392077a216c38d08590b6e1b382da85ab0d9c16a42d386ce0b4a192c365064909060e5824090730d8c940437786c60dda1d1c38907450e7e1c4839e874f0e241d344c1871e13021e0c38b07810f0e1c583c2897b0e3c25e44c5871e131225fc38f097d1fae41c87ea906f20e441b482b907220aa410c8391041064e44781928fcf223c3f3485f911e217a434c88f10d120b64478880800f20b400347fd905a1ff23ebc82d0fad1f3641687cc8f7b220c3de47d591061f52439c88310e5219e4528866909b229442648179162205a43bc8b110ed034e45e80d2914f22f445d487f917a21fa42dc8bd10b5209645e8824902b22f440a47f3918e1fca3e0c8c70f8121f6463887c90c3231c4304823918e208a40cc8c71031228645088a690f3228443c485191522142408c8a910211f4e45487d2901f22dc40745df916a177a3d9c8b50f6521b645a886c8ee7233c3b9489791921dca44ac8cd0ee5224e46587728fe723143b945df9126177a3f8c8970bbd1fbe44a85de83271fc40c947eb8fe6064a3edc7ef03251f063f5819281a71f6c06940078f82001a3dec7bd000d1ee63dc80068f671ecc00347e38372173444388bd0fc604b40ad88bb0ea21d9c44288c710460acc19353bb8082145c1d9432386ca0c8a193c365064d0ca61b2832888570e34215442f871a10ba261c38f09854e6e1c8939aa71f06fc9c7528587224a1299fc5bb267d4dae1cb936aa62718d49895327837a4c9a99bc67b266d4c461ca9310a6371b6c98d5301872a4c0296fc1d325bd4bde1b292f6a60b0e5498252e387164b8a975c39125d54b561c892d4a5ff16e497f52d186e24b4206bc36d01ad09b61b8826c84e70dc413944818b7a12021d8c39107610ebe1c883ae8af316e42bc43ad87220eb21d9c39107650eae1c883aa887f0e5421f4439872a10e221bc395086d4ac60e992b088f716f423d44798b7a11e223fc5bd08fd0bae1b782ea85df0dbc17742f186de0bc219fc36d067d0ce61b68338866f0db419b4201839e08020fec1cf03f9080e0e78202852f074c14b429b83a60a6a26ec39709b9135e1cb84d683f7073c0fd43df87260f7a2a1c5bb0a8515062dd85408a7f16ec29f42e986de0ba2176c36f05d91bf605486fca5670db4959429f83a60a7a14cc1d305310a760e9829c84ab074412a43e187260f821eec39307b90f661c983d887b70e4c1ed443b872a10ea21ec3950879136e1cb84da8a7716ec29d453d8b7614f21bfc36b06fd0e061b5838086fb0dac1be45818b7216022bec5b90af915ee2dc857a8aff16e42bf51d1872a47429cbc393272d4e46189939089ab0e5c26a52dd8b764b72973c1d325cd4ba61b792e8a77300fc95f52cf839e4b3a42ac04110a94ede30786f4a76b1a84360426f83f60804317826e8fdb1fb40c953b38c1e19ac9d8c5ed0de94ebe086811e903b22c440e53ad809a06c29d5c249066d4ea6085831d02454e9e0e0811ea74b04e40bf53a383860e0a9d0c1c507054e7e0bf813b0b594e76026939503fd4e6e30a83b2a733015420e539780aa18d41f05395815a02a401243a587120e929c9c5ef003207fa9c8c36f0e16042c176538f8f52172a986c49926194a960a092a4a71b4e3427284ff09f641829c6d38d09e613bc831538da0fa141c916536f821a4dba9c5c1b7068a4e26096815aa70f13cc91753858c1a19ba9c1c1b91122056c3f4c8390fd14e06315866ea6ff1a7434d85fca6fb0dbc08582e8a6f72224457c8b1115d4de6315866aa6ef419c91b84e724614dd6843923b09e249da9b9c3970722148a9b8c137013605fa9b7c5bb0e220f342a0433b86da0cea9b6c19f02392036416880ca6d7036c26d44d58b7216ec26a53698c6618bc3c953678492)) (q (ReplayFast.packedGroup 6 0xb44664c0daa5e3034595552f965654760d4819b06de0dc4a8e935aaa5b00241d7552b8cf610b2a94c28704fe2eaaa93cbc704f6312aa92ca5d145609f454255238bd610eaa90c55915f554761178124981b06a40cd811f00824bac60683b298670db41b78db6908f1eec4234c0d8f16544c0d4854106da1df40cd836f06d6049408f88550a221cfca3d831d040a5474a8f877d0f161cfc1f18c0d1d7638441588da4981b0db41b79521005a36b46d88da11b161c7c2948c3305223032a90d5211d8e36b41588e18aa43012403287c5258a186ca8c83c50a523abaa8fcd1d19ea0ac4675551d9b3238241588e828f8f1f1c032551b8f8e4a82a8cc6010e3e2332972c45b25c9220e3fa92c51105545603680d12a2a4a82a8bc8730ff554563de87faaa270dbc1b88eb78c6a01541014e2d9c5a544c75d87211d6d544e39287231d8d38b67168e330e3e38d2a88c6610e7d543e0098202aa1b1a04980550b8c22105497552858c224eea6edc06f0ff61f5404c4dd388d24b0a6e7c56726013736038867b085d370e30b8515250936fe1b6836f01ca1b6c14f4dbb8d021a4208ec1a9033604726dbc6d10531360e036809896572cac6c14d5f82f233be03c809e96572cac6df8db7054636ec18d8cee9a531f4c3fc4cef9b7e36dc1588ddb055e357c595820519de00b469487fb2542182c6e68dc29a5333bc0168dcf1082374c6e1860b1a51374e6df8db7055e357c15888551bb5373628d86f69a5310041d28d290745372630786f89a53137c27e84e309ea13ec6af8dcd1ba6376c06d86cf26d6159c6e484491a5254260bc9282aa0f1b3c37d550387ee186c02483c4a9fb0fa430d93529baf18a41ef4dbf86da0dbc6df4b2b86da0dbc6c18b2b1b6e36fe14c947b0da2357c1638dda9657360ca838dbf06de0dc41b582a31bae36ec18e8cef005a53f45958b172a064a82a7cd4f90639541ea838ddb0c12360aa83cd830c16541c6e188551abd541e07494faaa0b05ec1af55038ff61f2c13d8068a9ff06a40cd8124a9f706a40cd811ea9f31df43c5873e9b7f53ec6df4dd7a9f236dc1b7836b05460ac46dd8ddb063a1cec6e78cef0816375a6dfd4f91b6e0db41b7836b1b060a8c15782a91b76357c6df831d19de53f4a7f8b3f2a0303dc1af54ff86da0dac5a2835f02f616646e954f986da0dbca7c54fd844a0ac46eb873b1bb553ee1b6836f052236dca7cc29928f61b446af8ddb058e360aa7bc351116953d61b287510fe553ce1a58351181d53c61a381050e060a4417a82d7116a53be40c882ea7ef4fdc95054ed83a2073c136541f8db2507aa75c70105220be416a54e986061b8c8e0545f804a4e54a2f54e7812606d40ae54e5a59209c412681eb0bf9538e341869098370d5460d54e18f420562a6fc5890e9e1e6c0dc940b06aa51caa6ec1c506f9536e023802f00ca4c641d05475828a1d742be412b8f3651d2046c08d02560572a6cc12d0ea20c9aa6bc79b0b121732a6ac587084a121492b54d386ba0e0aa68c703020a0b62a62c3172989533e40e8826a99b16a49ee54cb8ffa1fc2a64c60b0749531e9a3876aa98b1eb498153dd869a4f72a61d4c30456087486054c39e96087c78254c1a5761502a5fc1170a8552f61a693d8a9771d3c9ec40e38dfe1ca206fc0e301be06c2a5cc59d0b3e161c58954b7898e14eaa5ac59d0b3e165c58654b38936121454754b186da04e40d85443815e1a7ca2154af82720cf2a56c6ab016211faa55c4110469519e0829466a953104411d54a7a8f64a62a52c8251061528e242849b092a29baa50d4a1154e126454354a18936129465d549f85ea291a2c7c12f0b1e4cba338c6710bc219caa4ec1050e06064c40f82d6a93702b40f98270a93303c407c8024a92f131c29f549584b20cf2a49c04703c9524612d93cca8d31aaca34548f81ee060aa46c74f0ed1522ea30815aa91316842ce8afea90f1d3c6345485853a4b7c36d857ca9071dfc96f82eca9031194433c867111551fe09a80f303014bde14892f6a8fb0a441935471820a51c2a3dc0d9052d51e641192f6a8ef045c2a054758b9651ce9a38766a8e30d94381829105ae20843b9546f814a028c5e953d98f364f62a36d39504e151ae1cb83950af551a60588270a8cf1c0c16b5465824a048c07c92b6a7f74fec432486b8fd621aa61ac7510e9e30d2a2dc30926061ddc3bc945aa8c71fa40ae54618fce20a29eec12d0ea24f740ae47e38b421f8aa2fc24b259151760869324a8b3079c136826b0f0e5162a2dc1e704e251660d382eea8af131c96e543786ae50daa2ac249275702c49d55453812e51463eb8842a89f226c41e544d807e4e6aa10c36d2841512e906905b0a0e4772a24d3470b95511e28d83b0a88b4adc0925443879611fa43fc87f110d51060ae943f8fce20d2a1ecfd901723d4aa1dc1c102fd50e634f9402a86f50241248383032a0664a0254358f024f8a194c12d065150ce09a8137004950c6086854086530d34194542f82760612431c87f10c550b607b8120a857070407b933b02fd50a63a883470ed1509e124825ca84b1c343c95423884a1a6423254218eae0ceca0fc6d50f2550760e1941b8f5e0e0aa0cc1c10305505e44d87f6a82b47442405413906a22342e754078272501aa08c75b0679503e263857d0efe14faa06c7af2741) (ReplayFast.packedGroup 6 0xabc15d8205041a3d047a68f2905ba36c42f68200877f4b1443683bf097e116c21295431ef9545e3028f852a92545c7ba821f1102505c74e55499f0a1a047be84452a91545e7c280cb2a9211147be843b087a0f242ab85fd0d86130ca8b8880aa933e1405e8a7eaa871a0421d48479e32032c30a83ab07c6009c0058009096a10542088f8f1f0a3dd427385292a9211147be8681087610f422d94ad0aae211c25f86190ba2188c43a8f290ffa550c0ff55499b4232a2aa3c40f1e1614a478955158d1610f2a89d417254154162728ef6a97f16b409d85b6a93b16b42db9493827616029b3c7f525414cae30d83f700920f0a980c2dd040136fe30e94929b6f0f7c7ba4db185760a6c16e8f4c908f0efc42384be9b43043429e44c590e6212422d848107820efc21e80030bb2155c2624d8b8e2a52fa6c3c5e30bc211a41ee80130875353e019802d1da9351e1278141066d34ee305803b1a5a0aa41518d331a6235b46a78d4b09ea34ec6a386cf2a6e34fc3fd8841074a0ffc6a9873b266534fe305803b254134ee305803b1a7634fa6a1d367074d34fe305803b06c20a8269dc0d10d9213d43fa87fb10da21046b084c1074e0e942ac8529089a0f8c1ff8d3f1a76350c6a984691ae31af42544d6d86da0daca824d6985a234c26b0c0d10d92130a6adc6130df5355e13f81e2986f184ca8348b3906e22ca190c0c51b1635841908d5b05563642190c0c51a4a35846c88d8b186e0c849958d86986f36546c882ad1b6236946ab878506da068c6b485130a3215f46d480f7186e0db41b5835106aa2b4a61bcc370b162b626b4c36d06e20dac5d08c1304f629426abc03d09be138c27a8da11b52036c6ab4d6184b634926abc17901f934863e18842818b0314692836d06de51ec14c86d104b636c46ad82c51b21047695e81e2818b0a3c062860b0c1236da062c0c52a3a35a408e8d571ad25474062811d058e348208ec11d058e0b04619825b1cb10d8610392a083bf003400d809e823b0db41b78d7b053236fc6b8811d186635fc36284ef051e0a841b8836b0be6544c6b081df0a46081c1308b21175a28b4331828717a9077e2f995131ac217942f6803b054207241b0820704c24a843fa87fb0ff2201c95e886d1082204445483a51ada0f8c98086690aae1abc26184bd2a2a0a2c6738003019e06ec05a949d03bd355e6198d569c7f183471f553d87fa3972a9bc207054154761b6836f28f554561308288aa270db41b89546aa030a840eb82309bfb011c03240c586da0dbca3d8d691b7e03146b88dfd09c635d26fec03b1bfa3a5e1d288430ffa22026fec3ff1ae903166b4803b054218746df836d06de0dc416382970532031400d86c30be61b4412a8d571bfa3abc278888107120a840e487f510da177c261867b0aae543474b4d69851e0db41b7947b1b6e0b1c6b4532b86da0dc434195469d8715642174e9d8c360fbc741c6b10c8d338e671802f005234da671ccff006a338a73dc61b0c8d39c63e792c7085939b67368e7b080e39da736c3f107ea3a72595c36d06e23922150cb2b2a3a0a82732c6cf0bf9397601783a52632018a724c25d0d06095271fc6bd0cd1303633d932b266d0a8660682a11c6338c430286031b2938c6736860b1b590a8660682a11655382640e87da9c0317ac3484de18be61a426ccc28704fe2eb267ac68126090a962f986f48543544c1b6836b2a9a0a8472e8d951c0a55441c581c705520abc1518e711c7238246b48e230c2639241af8cff0a2605dc12b802d0092399469b95151bc90a86aa6951319ea36b46cc8d8b07d233ac01782a11b620acc1568d5b1b220db41b5835f029205ec0bb82571b5234946c3850108a637841d242a1aa2633d46cc954d1b1636b41f482a11b1e33ac024802f039a0e241b6836b054a356c06482ab1b220d7c0a4825704b6361c692806d01721ecc3e78094854b184c6d295131b3233ac024802f1b5a0fa430d8ec31c9220ec28992c51b4214a41e242a186da0dac15282a11ab636441af814902f605dc12b8da91a4a361c229803507463786a288d8299eb00ec7008cf505520abc1518e091d06184c71f825704b64a843fd87d510823784a898d191a0633e41f48e4909be0e926f0c36d06d60d7c0a4950102f63b0c7188de11a62114c6c155019a42358405c806d01293b0ea898e4909be0e9420093489c930dbc1b886fb0dee17b418d81fc9c7f00eca898e551c7e0fa47268cfb2a7a0e9426f84e30df61b3c7244e839c1200eca89836d06d63a0c7638e591afe0fa468e80492a6e0e8c1af817b02ee3b0c2298d569c130dbc1b8820503fa17842f68e091d8e089468e4e0986da0dac10f8e551af6540437d4cf5aa9a544c70e95491c3238241128cf49c1300ec95083e90ff61fdc420889b074a53f426f87190ded380601d954d2a261b7c15882bd1c02382470c83e92aa6081495087fb0fee210444d83a50dce53f2aa9c36f06d653e2aa8cd9505623812aa7c04900c955361b6836f06e2552e14c82970bda0054101554986da0dbcaa44db786da0dbc7388db71c0955267048db71d05551e03b8254aa8b01b404b5543840a4a82aa0d3f7074554fea9b83a2aa7b00b41fb953b809254daa9cc68b01060952a9bc8430f9a0192606c615181954d6a0b8646aa6700b4a98c7c7254154be288811e919b))) (q (q (ReplayFast.packedGroup 6 0x91e02581e2800b11b402085d508da010400282bd1dd9001602081db000a11b430486c5047e0ea426f8615004e0034004824725421fd43fb886d113613042938ef70a523bc41ef86190c523bec38f86450d5e1a42123c205077a4c0412343bd8bda0a6c16e8247840e3b9a002c46d0082009c00480d101963bac00287f5048d0a7e336866f0d3e1cd2123c609057a3bb495082051102081c77d8ee703bb18ac98040058196010423681db057a0b0c77780d1000a0104776880719d2339c77586090c2a009c00680090d22095c0ee86af1dd217b436a86d925c23bec440821f0fee226c12383bf0c89091e2eb861d04863b9c12f82dd0405077612b829d05363ba418f82dd0482098477341db88da0104013800d0cea17cc0ed80d101963bac77281dd0fea201c161829d1dde0c7c195934d1dd1077630485f3057a0a6c77682dd06c23b9a0edc23f08da1a042f986750d8a0ea426f8041004e0034004838f03ba3b9477981c70c1201bc12387f50baa0b0c15e829d05363bbc776831f06560b747748ee7269a4a84606880b03b61ef2123c5eb0cea0e3c43685df0f66130429383bd053d077611f846d05660b1c33986810bd619d436283a90c2a0104013800d00120e3c7868f030d0601bc78084bf10ea21bc43987df101a001c42888471e2a11ac3f781dd057e3c120eec5f30cea0a7414d831f05ba091c0ee8efe88d7137c3008f1708d6155c0768b07829216ca235cceb19da17ac33a843108d63c3c6138122908f01bc2258ec2897f0ea426f8009098212fc7894673838e072c3418f00897f149c29484be8bab175415882b31dc9175677582c71e0512fe1ef8f0a88db11b47be8f1900823bf4065823f09be00340058681087a155c25f880710da130c6b085db0d863d041608f5b04ae3cc49a6831f053912fe11f800b08da3df4340843d0aae3c640e380411dfa032c68e8d1f0752137c30a8027001e00340048391071e1fd415782c105763d047ad8f4d25be095c25f8b071e623e542e985d500da130c43a880d000e4d34423831f0bfa0a5c36a92e10ce60c44334446d80de3c640e380411dfa032c68e8d1f047e0ea430a8027001a00241c782af05820aec7a08f5b1e9a2f1c2228f8504ae3cc433d8c271f2a181425f87f5100e4d3418f829d052e1b0c16e846d1e51309e35e86910bd619fc33e87351c7d2f1e0058f1900823bf41578f4105823d6c15d8f4d00de071c065823f0752137c30a8027001a00245e384bf160e3e542e985d51ae21f3c6138f8e9ae3002400680270c2a08fc1d480411dfa3c6400582af1e820b047ad81c705763d345e38b070baa174c25f8f9500de032c26f838f012e3e3c6b8885710a6001c3dd88470982149c2948db69ae301bc216845b1ae202f47c24c27871e4b1c43687b3085a1304423845b0a520f747ba4bc780de347468f87f50ff6201c96387d50132052412b8f310cf64d34454842d085e0c7c12f845b0aae0a5c1af814701660b7c1bc81b0960f0aec7a682c11eb60abc7a08d1d1a3e12fc9508f95040a19cc35a86bb283e36c41038f28908f18ac3148f2900963dd2339c66d0ce617b4312829d065e1cd2262c62907b911b633d88070f66177c0ee88a888d7116c22e83dd1e150a7e1ef8ef0847f010414f8efd0082541436280411dca182430a83ab001a002c25a8b071dd201b4aa39549108e155caaa843b08d64eaca548bc72aae08fca3a8c2688d7002c0208ee92aaa10ec30a83ab108e155c0368ee507c6009ca5495571df2114477a840f082a11b42358ef11df63bdc4408529098a1feaaabd3ab1dd21a442538ef5017a28b411f8a5106b616daa54c0411dd23b940138009275652a43fa92a1110208141038efb27ae3b9aa54c0411dca071c004838f100e21b42ef82431ac212f430c82611dd63b9c0ff820305ba52a477885291ded555600580410c2a0eac42385571dca071c013838f1de619ecaa884451dea103c20a8ef11df6186ca658880aaa319ec036842f10ae20343eb87fd0486025c13b92a0908f10f477985ad108d55262f9867f0d023bcc9b38ef92aa212d42c081452a9155462da82b11dd60d6c14e5549853a0ac47755367896a160c9b35547807e0972423c8471df12c1e0208b0704ae3bba583c04105863b921dfc71f1ded0a7e14f82c7077e0b1478343bfaa920b1c00580270c2a0eac1df95511e1a095c780867b0b5a3c3403784f30d8a032c00684b50aae130c4378851085e0acc2228f031e1e4b7c20795470b02067c09d8b06aa9355241df555189e61b140658681087610f42ab84c310ea1f5c1628f0704ae1a4478084a700da3c3c05e80952a9305242db43bf858e13cc0658615075600fc020802700163c540a883be960f14f458353678af2211e2ac844b19550efe78a86c5096a0efc12b8f01108e4d9c33f86811e1a15e4a8bc55919554d9e6c187cf10da130c2ab8559087a3c32423c45108963c3c78686810876129c34843bf9e2a3c1c0c3876116190a7e14f84e71f1d0a7e4238f951e32032c30a83ab07c6009c007800d001600241c89517081e3dd47c7852926ce3dd430d8605038e032c1c784b50cea17cc3418f31097e1fd440383bf0bbe4d3465486c9063e362c14f8f40a6cf3dd430d8605043e4d9c7c78f750a5212d443683bf098232a4361853b0e2217f225fc6052542) (ReplayFast.packedGroup 6 0x399c7308e6b1c7615640aa8b1307060d4423547b9806618143dc83a515360ffc75a47b98066181441d8843258e21b43eb87fd2542088c10682251986112403780990fba394c72585590f71330e72182a919091ee636f8d610f7232166e58e271c1a271e16e92aa8f733584224806f0856026421780970bb606d405284c3019a033c3dc87dd82aa345a3dcccdd059620543f644d78b7216f498844b78096188c1e143998f761ee20a8d37b0e5903b60d5819d1dce047a047c50f09a902260d5819d10aa047a018c1ab033a03b401880891a3639ba044c08f1d7206ac0ce811f006203b426f886f1d2a02242dd85bd0a32144c7608eab088e36bc2948e81272e271c6ec4031806235542dc81511d8236dc72b8ec882a306ac0ce811f02a239bc30a80311aaa4b5475c886f1d2a02247738eab0ab214a47758e810886103c75141518b0603b41cc8daf1d920ac470d8b030a3903b62dd85b901da3aac1cb931b181a135470d8d7d05663b22076c86f1d2a02242dc880b1d82156475c84e10a523a042df85471d4632142078cab088e39ba018c86f1d2a16e401884b71d82112c26b8e6f01da1354755855909d232aa076c4d71cde00d44378e95096e3b0422585bb0b72137c7728eab072e4c6c2898e1b1afa3ae4064815101da1f7441f8cc307413b9625b84df09ae39bc01a886f1d2a3b042258089035616ec3c485bd0ab23b9475c85291d024e5c66183a1107621b46b08e1b25561b44177831326653b9625a851e89af06ac0ce84d71a37146c08f44d7896e184c4378e951d82112c04385bb033a06942dc83b310aa00346be818109ae0544a908eaa896f35c40e4c5b90a3216b2018c86f1d2a01bc76480311d8235c468d8c0d1d5612dc7618e6f09de00d43038dfb1076072475c4ec38c2a4eea6fdc449074d12de6068eab011212dc25d85b90ef61e2475c873f0a92333268dcd711d9221bc74a806f01121dec3c485b909be145c2868e6f1d563ae439f8449006a181c1d3883b039212ec77441c98b7a16ec04485291d024e5c6ec81c910de3a541c687b3008e346a018cec91d8637ec0188e579dca35f2018c03110de3a542258ec900de3bb473786070a022a6c42187d70132055412b8e56806300c401a8d7d1cde3bb64378e95089602247738eab0ab23bae3bd87891d721cfc2dc8ee98a9232da773c51118193b0e764886f1d2a3b0c0198dae9d87112c7618eab1b5e156430495509dcb0b1c6d74ec38b7616e41cb931b1c360ac46d7468b8b7216f4041868b087d37f60748d7099c316e42d94cc38802346a3b7c76f0b99330645086ec961f4ffc3b24b038b7616e45e349c7938e346a57cc03b27ee0e9a54dc453074d271e10594da938b06ac0ce8124811f346c2008eb8811306ac0ce8089023e16ec2de8c9f0b72330c2c38ec1153637f475c808f181a330475584e509c63b0c764408f81d216e42de85bb1986161c3bd878901ee1464581873f025e024ca708cc681132a6c0de85bd1bfa3a8c25583e319c21dec2dd87890b72029458789c71966271468d8d7101d23b9465480f715f2162c0978ec10a32145c286873f1cde10747558cb5272e1e846ec85cd02b2221404487c1019a023c1d08047277d3b9675c877b0b761e2426f854f181a32d4755873f09c63b0e42a8e6e9ae306ac0ce811e961f06ac0ce811f1ae23b042c38b0e9ae316e46b88e6f10de3a542248d551b6f05e42d94d718b7216f46db93bb084a178c21b8e94953716f42dd85b915022a2c6b88a9a9bfb16ec2de8dfd150212145454dfd8b7616f4248849b193d2c3e2dd85b90b2e167c66480f7161d36de75c85bb0b7232cc3bd878910aa1cfc9438cc901ee145c587859f1d8136c63e987c89ae310944378e94831b06342e74d57837e1ea43a7858906a253dc9ff87669a4700a405c8ce7aa3601a2571c55307c616ec2de8eb91a26100c1fb8e691cfa0f6c1ec8675801217841d740398b7616f46aa86030cea353401c8ae319ce348c1d288430f9a3394a9d8d3d272e37f46954d2f84c2078a691c02f19c9339e26f84e3181a3522571cae31aa91f7e06d84dc8073348c01c8d59058e349a01ccd231aaa353427e8ce70e3200e433a8603074a20f444d8ae30fbd339e69193330da234bc1578d26981b16ec2dc8c0c89ab1b3c26a4c0d81b6135a5e3c39726352b8e10f8d26918b191c6ab806290e734f49cb8d2a90df16e42de88518d0210da405c5b90b591f7e30185bb0b7a53f469e93971a561874324867588063392339c79b0ed512fe3ae8145067911de0e28319260508ce0e7823288db01549e8446b8b0616242be8ae2877f129c23f43bd8b321b844628241a6f61ca211fc7ab0e8d076e18782ee800b0014789800500823b94236823f03b60afc78282c51e0e17540658ceb19da1b1426f800d0016002425a8521077a3c3421d843d0aae15bc2d5856d098621d440683bf063e0cac780806d04824eac1308eff05ba4a7414d43bf852e0d7c17082df06f20dec0d884770f250ef60208ee5057e3c141628f070baa00341de8875101a095c78081cb266e22a418f8261052e0b7477f43bd80823b941628f070baa032c36284df001a0e3c26083bd097e14a477f85ed0c323c2c0e4829d0c520c7c1958f171e02180460643bd80823b9406584df098212fc29486351e15001623682c70009)) (q (ReplayFast.packedGroup 6 0x12ba3efc60525f11eee30292a08f6b20fc43c85548e3705ec2dc85190b611b262868c0c8b87187430d842d9b0a4e5c6cd44299cd23a3475e8ea509de37ea0eac5bb0b7a54b41ed4155837a4f620a6c087033a06940ea814d1af235bc0c0844b1b0200c43bd87891aee1cfc38f871b0d9105360ea842d0852170c0a6844b1dce1dec3c485b90e7e05543da87bb0ab2138466647bb9d6213dc65747b58d9203dc38dc58b15fd1b262dc8cb682ab112c2dc8ea50ab232da0a6c42d03aa10a42e1844b1dce00c42dc86c90f6a1eec38f871b1d4a15640a687df02aa173a3efc5b90b7a328422e84891cfa1f7c63a4155912220dc2dc814d05e603dc57d8d1302aa0ddc627831516da08946d3414d829a03dc57d47df8b72103c6898e9f01762a0a3ddcebd1d6215642dd85b90a9232ca3dac5bb0b721eec75e8eb109c21ed23ddc0310f061c7c75284eb26cd1b2636487210e3e38ba364cebd0e4a38da2e1c0311d321b242e1871f1d191b263bd87890e7d170e74c8ee71d1613ac0188e8d1dce3a2c2e085c30d92102c68346c98b72324c644858b01ee2bca2e1c5bb0b72103c73a852919a2161c65a45c19d1a16fc744455d90d611922adc60308060894324452d8b7616f430e861b08bf37149cb8e5e87330e3432180d1073110a621681d5085239840188e731cd21c7c66f87890ef61cfc2dd85b90b7a3404014840b0d9237149cb8e5f083a31fc6498c8f08c2117c2e185c10aba156c297852d11291b26734840b1ce61c7c300861d10191766023935e88531e240ea877b0e7e10b401885bd0c0600d43648a9b107620f4962889b0fbe10a438f85d90c3a344c10c80470f762b8c72e80bb09563a7a3ddc0310c060f8c3dd84208bb300c42dd85bd1ba24e5c20e88471d1a344c995845d1d3e16f425544298bb210a2423c5bb0b7a37449cb8e7c8fbf00c43ef861d0c3612ea3efc0311d7a0ffc01a86030d922a6c41d8e99107a226c42187cd0f121dec39f84290fbe1d842f688471b66347c112954e908f4af401884bb1d0a4c840228d1f043223123efcebd0b7616e428e8eb10f6b15642a48cc88d93140427a8ebc8bb300d430185b90bb2187430d84bb0d92140428e8a9b199a20fc2c48cc08d9316ec2dc85bd072e4c6c36493971c160ac46cd46c99b720ac46c244bb8b7616f46ee93971d0910a622980350c060e242dd85b909763a6475e84f5153620ec96386c90f6a0e5c98d8c0d1c3e07342ef8cb70b7a10a42c580f716091ed62dc851d1d62156466647618b7616e43ef46c98b7616e42ed86c3108e1f7c75844bb806a180c2dc8501153620ec41f88a1097614746668589199d12ee2808603071216ec2dc83972636036c26e86c30dda1d8425d81c70562177c7068e030cf6095c6ef44bb8c060e246ce8d8d1b2607342ef867b04ae3622216c1d50b7616e4762842d1d520e5c98d8e17056236aa216ce9103aa10b425d86c90f691eee2de86470d5e12ba364c0311d8a18043bd87891dce3aa439f8eb50e3e1b242058d168d931b242dd85bd0f7614a473f93971baa345c406c04704324d7a3ddc5bb0b7216f46688cc7084a32d2216c42d097700a468b442d9d8a303475486c500621804748806f0f761f7473584ef089216ec2dc85bd195232ac64e83a7097610a4216883a8fbb01049cd47bb838e36aa364c5bb0b7a187430d84b99baa4e5c73f41d583aa1b2442a880d0fba12e4735442da58e0e343dd842c8973112401a80310c061354754806f071a16ec2dc85bd10a632a46558c9d13820e9c25c84bb085220ec3ddc7b30bbe01141dd87ba90a7135475484e31d691f76406878310a632143ee84d509ea3a923eec44b0fb93216274936690a7112c26a87830b72399c2ac93670b3232e2406c4d51d163a44730845309d21f762dc87b99956162465846c989aa021c0ce81a50b7235e46b781811ae615643648b0909c235da364cd6f1af213546b987830b364d9a0eac03109be07546bc8d6f0d92143c6b58603006a2a6c42187fd11023572364cd79010e06740d28181089616e46b985591aba18143648d6702aa2bea364c03304ae55446b146438ab23582235c89b0c85075601884df0a36144c23587b900da072c0ea8eb51d523a44735838f0cf6180c01a8449074e20ec421880710da1f746618e1701a21b2426080070bbe14a402287bb8c324c8473f41d58062137c28d851308d61ee403681cb010e06940d780850ef61e243dd8e8b1d1a3984301803508a60e9c41d884310da1ff440685db10a6383436893331b3a1d1c0ea82f3041a3212429c5131d160e3c74684df01a213040038529008a39d499083930be25262406c86d100e0e3c03681cb0fba330c70680d10d92130400385df0a52011430c93211ce91eee33d8cdd1cce1564423885710a620343dd8d611c0e1f746614cdd8cf6112c3018035074e20ec42192c70ffa211c4408da299871b44589c0d905391f7618f934c8f7316ec2de8de71bd637bc6f98df70c0600d42ac83ff1bf620ec41e92c710da226c4238d610bae176c6ef84bd0da214a46f49333272e362438c8db5041a4d4a235c5130a36137c018846b1b2e36ac6d18d9d0c0600d42298a9b0ab201bc41d884310da1f5c6b08d8d0da2036414e832b1b26055404c446b8062095c26f851b0a26021c3c1877b033a06942dc81850f72) (q (ReplayFast.packedGroup 6 0x14d2774c3ff1f1d3b960df85531d713b2640388a89d834e3c97e88389d731ea4a098838913b22740314eab8d5612ba752c0df09b93a8e3bc87870e7d3a660a885ce9d2f079c0ed472d8e021cb274ac02f00c64c6445848a3a6f6173a359c7010d661cb445788a29d171b8c18191a2826b04d40734cc9839e4b4a1ccc02d199107360e683989d0b53b4a2f4e83a69e5392663c0c5198d348e10e8d22877b1e5c1de4e818b1252ea3f1c34b0fc538ce27d8e329adf18946b74cc181c23302642c58b190939d601992a09bf700d46fd4e6f814e508a72ec35b280d04ce09993f48a17142c61b4e578f5e4c0a69cc1131a711f7e01687de9b7f08646df41db8216076a1dfc69f077d353e01d8d4e9ca70d34a6c48bb8372502a1c4c389117522a60e588a890731ea441c4e43894e510a435c60310d508a6a61821b04523c5a71bc49116cd38ce3038401074938be2b3843c9c4f05ec07e4e2581aa03f270dc71528ed383631286270f2537fe30892d49bd716849a84de38386534a1dec54f077936e62d58db89bbf1c0416b4ddd86b6376612484be9b9701dc03992c89b7b173443384669b73131c6dbc13b0af936d60e0935c9b5f1e1c3c086dd26fd36262f785e70cd135f66be83fd07e2485a6becf6f07ca3d8a6b7c67d0c1a17f26b5c62d07b9358e02781b09aab1254250848914f934ee250849f092a2a1269cc1ed05dd337611394c288c70294248846299ab335406080bd1db933567bf80b92005334669c8cd119ba0fdc66a4cd19a7233447b083ef1ecd34e669d8cdd1a72335269dccd11eb934e666e84092429335666a922899bb0ff466e4d2b9a560abc163918a9a5741ec158903e9a37346c15882af20dd346e81e82c72305337e66f9195058e411266fc2b1055e422266ec40307d6492266ac40907e24862668ccd11f060fa47b54cd187f60f947b94ccd854208341048e329993082ca8d805e998f34ec69b4cc1834a068c65bd41f053930362a48c0c996b3c4c79d82a91ea932ce14882ca994341e487d82c724dd327635185fc99270294249869508cd15be040856f087911de3d68476990b04bc0ae4c7f8372056a0aec1b902b930363d080e2884f4b142ef84272655270616382b31b19022604489c096f715245bd49c1835606749e3839f138218e40e44b9b8da21bd25c2c32b259121ce24794de873f0e7c216c5bb0b7a10b21cfc52d073e102c423439f90e612ec31c82b1058e0af43e381e1073d21ce31c8dfd0a5a211c20581c88c374c8c99b445f8b7616f422f442981b203f2139c61d0c3614b40d5819d024a06ac0ce93c70852102c31c82728f8f16ec2de87c68fe305e42d747c79c164e5c6dc452d8b7616f4682939719e10e7e2dd85bd1c4a4e5c6de427383c20724018861d0c360e7c25d8273056236e2139c0310b7616f49cb861b0562382a0f0c099006216ec2de82730c3a186c439803104e618740e4861b097607846b8825904b61e0c0d2833d28f60b7429645c3805a1f1a139c03103c235c40e4809904e635642e18ddd041a181468f802d0f87011ca9845d98fee4a822e1c5b92a1a3a645818eb1071e00c430281c703ae0b7412c84bb256237fc361867b0bbe347c3e28225005a553a139c1e104e635c416e947b0b7a16ec9cb8783034a176419e825b013200c467285c31a7917666b882dd28f616f42dd9397013200c419582591a7a17642e1c225005a54646a6427383c2072404c80310ef61e2439f82730b8517661618cfc84e7096413945c38c0a34ac6a68ce5041a1c7c2ec4273835e1e34139803104b6087c11a852d0586378c72782610e3e2c92296c2c31b8107866b88b03039202640188d271b66368c30086c503c10e7e2dd85bd0b8507862dc950d1b3a2c0c6d1838f0f06069412d8259067a3624a3d81cb0cf60b3c16e8d850c3a084c13087f10f8607820e4cd71013200c43c181a50b722e6c2968da31a4e543442a81c91b3a365c6d58603088e13a41cf883b10da190c6c68cc304b65252296cd71006214b442a81c91cd600ec5cd8ea90c0a3ad42718e968a5b00c43028d71013216e404480392a1a2e142968e61007613a474b4b858b7254342c180310c0a2e6c7338c0d00760e8c42187fd173600c43ef8d0e8a5b02242ac8c7f006216ec2dc85bd083a4e5c11a821f16da2e142238e690a9218142968d011b8a087c2ecc02d0bb131fe2dc8c750b3a325260bc4e9088e545a606cea9088e3a2a5cdc513181900e601c8d38960b087c0184ae38c2a4b5254dc605043e3a0a4e0c3f307d239a2465c29b067d19162c38cd4813321bc04c44d58a161352214c61d0c36211a0a6c047119502660a68d710132202c76180330062181436484df0a322704357821f11021fec3fb8841113610a454d852d1ce61c7c32249c19d8600cc30286c913822a6c42187fd110300cc4404a9b874a0ffc21449c1806618142de852d1ce639a410f871f25421fdc44d864907c610142548e62813305346b88099006a00a47618d00918b12bc74444b788ba12da1d3cc1704fe2e6a04cc14d1ae202641d384491b390e9e7618d96813305346b88ec31b2e36740a68031074e18040378098874f35c40a680311d86072474c8e7300de180c22480998b7216b42d984df02920e9ca28809888d711ac41e486b880622c2429c61d008e08640f1480d8b7a) (ReplayFast.packedGroup 6 0x3002ae7c7a30f4e325a60bd255244a498c60b9266a6974d2c316841c937727a42a389baab9b154c2a48c3eab972fd462895cb18b54f460dc93d0ab331834acc543f891212144d74e8b86a23a2a0abc1b7069e56b4a1f8156a88306dc1a794412b59572e3808240ab830d3c1a88acc8a6b1e3c3c0878d0ef214d29fdc78f0f021e343bc95c090cf1a1421d486598ae31845fa93fb188514d611d8235061e57020c6c6ff0319119e0df8866831b0edc233886510c221dc442818d0a6954f603a80730361285ea9e8a17090a2852ae4c489142d0cb6070832d052d571e02783dcab8b0a44a3355c38a8e2e1aae0d369040555060dc9540ab7f04241f0841e8483153c12055bd8d3e12aaaddcbdd002e2f5aab3c7810d26154c24495672aee556c53155b98a3e149436786f4ab6f2674242899eab6b100c76e55b3a99e0c8aad1c74f0b2a04bcad145c98dc61e842e4509b825a1b9c0758cb32136055a9a8c1b9025a4d4498e832282b3167c0ac45338b5614caad8c7871a724ba408b8d6b28b6150a848c7790f0e5442790cf21043a424277ac62d1de9219e24483b70b9e219c9f840178d3a1a7c3c3872f021a563c2a0937f002e0f72ab3c0a709124fea3b6c76d0456559aad7c0d92a1156b60db834f06ed56ae0e78230ab53134436e55a7843a3c8aa4ac303292956962f685f30d59568e0ad87e98fd24d5a089c2ed05d6044c0ff556f899214fa2d3c5a72add56863cb81b90b95567e0e781d305d5172e1aa85caab3b4c5c96e45cb8b421b8c2e4c5c90b95566e312866aa917394c1a6812d291556663128668908b00b442287de993b1a9c64e55978dbe148a071c5490b9e038c4444533899636da071c8af0a661b7c071559583d2015a9a4c2f52691564eac785fcab234e5c20f41158a7e14ec08a83dcab1f0e5c1c9853aab1b045c17892dd28b7074c1cb86db0bf9223e184945b03ce223a78ccf1902c114ce38181050f021e1c43b881d0a65562e1629104ab130acc8585561a1d60fac86f476daac2559a299c53328ce12d414786dc8e5f132499f472b8e5e1db43954cdd8bfa132496e422999ba08a2ac3c30f0405561618d823eab0703dc9d753c5837e1ea42ce93c52b030c04a7b557f816606c2abbc6e30f4255daabec1b913f509063d086e70b2e0902abdc59d06a24f1445a54d9837e0d3ca6c55798dce1b8c5c155778b8e17264448887115e229c394877126ad05760ae85c8aaeb326c3738c8aaae71b9c65f48638266218c73753fb820a4feaab8c74f025e55be3b3956d8fd2056aab5c42523e536f62428dbca89351249ce553b915e229c371953aa7f70edc38193faaad3207416b55679e26087c7c65565843e081c79355639e2a087c7c8555f8e4249a2120c2410b8d44e6aaf9138aac308748815139a1fa081c89c555f843e084c848555d8456084410e9098aab716842cc858913f629846dc8a64aab3297c2428a5c949f12145275557a9662a1aaaac7a10b9d554600d8015016555261308324aa8f045c178554186aa4f42a9ec49b1c6d531ea248672a7071e8437186b2a617120c21050b58b3e024c80246b38b4222ec1aa94c6893f127c2a986b2a05f4e0c2e64f198456087478c4cdf99be3c6681790b5221534ae69590ff20520acc856415da61605720b0c1611e3154ee3b287710e5154c645386728d6718ec35950b585660b1c85a48039006091aa96cf1705623cfaa90c79b0b32172a9fdd3fb08cd546e2d083531d81545e2a99268aa0b437c10e8f66a9cb5394115821f1e1d53f60cf82f0a9cb43f410e8f82a9b3167ca6c54e18f5253669e28838a6a31e942e7502f99be40ba68dcd1b26a1534e6b58cd0a6930d3c7805249a6924922a61c40307ee434aa5dcf0f21ae100c87e54a981c206c296cd2d91061339e0168ce6a92b0d3c760548da48a0fac9124801900222a2a3bc145027a136a3ecc7d92541517e01687df07ee01244225451822e0bba08ec11d0fe93b2601d95408fb33b243fa40c38fb2030a123c623048d510e09c829b0675176640785d8a84706dca09c3531169502e01995450bab34a4950418b825e518ca4641618baa3bf41578f4082bf057c0c58160a80f00dc95053f591721d929e8c5a111764c2c0b047e38f361f8a9dfc50d2a114c569cb931504d54e3e1ee80ad04d54dee99080550d5635aa991c2f914712dde9918b76a6cf0144100535fa6ba3d2c1098f1ca6bb08ac1089122841f089c1078efea6a70acc80e5351a1da409c15990aaa69b4d349a8840707f23c229a8d0d708023c3a9a6cf1321f20ff486d5337828a0cfa991c48516dd4c8602a81fea6373bfc1098f16a5fb4c640344f0380a23c0a84acf130422425297cc22b0fff187442987ff0c8d3c662ea8f18951b2a342428a849de33c3c77890d6a59f1b8c96752d38dce4b3e12085cea50f1c041de52499f1a4a9c7b152179eea3e541f48f68a137205c3f250798522377a822c7790f0e1d1a81fc7970dc61ca280dd2cf03613ca67d880b91e1d3c3684d901b0566422a704d4d1020a3822424c315063219c20f1c80103c5200e401884925c53c0e17182009de73bcc7818f0907ce3c2a781c3f50802434a780c1bf1d713bd6237805507b93bce78990db07d643a2778c3eb21c9213642685ce9ddf20ec776d2c507893bae060953c8d671e7c3594535876e))))) (q (q (q (ReplayFast.packedGroup 6 0x25a63c38ba712d20d0c9bf8f010a9e4c8a521cc150ee62fca16dc2db172e318c0828bf691471e8496748978ef24f845d98be70f361a7cb0687810d262b2c56488bb084622142c0948718dd1dce1a587729127290c1a88a5890d320e441a8869111a06fc3d1869f0d261e1c2e68541076a4f3c51b93f115210d963d085491146303216dcbe72c4e2e5c3cd8c191766318c5fb83650ea20a443818893112e2074412954905b5290e3d196170a922a845298a430ee71d443b94bb58a925862564d60d15962f9c547946f290222ea551cfd301723d32415c19f034e021495b48219b32316a3b9c3650e020be41488773104220ac54ecddf031e0c9a4fcc7810f1a1e1c0e0813906b652bc0bf833b049e03d407793fd256e27e4a584a658dc609ec14383031aae2b24ad0959917c12956b088287176928c60748122940b1de49f08a55251605b43c3887306961d445028a3111724d5c2c185990b122984532813b279928c63bc93e114aa28c43d086930f0e53d437f8701153a2914ace93e494631d441a587a10ef24f843c0869305e60c3c522870128e253d454e88b92ab64d5a502c1c10ef24f8452a875106961b8c3d086930f0e0c0c0df94f7172620cc41788312c3e22bca7a88a7181a1c049ab8a9d148a160c397830f27ca51fc14e49f9809a02bc0ed95a5053521ce94586e30f4255f44fc85a106aa531c9458a0514ce1b8c2a4854f2bfe2a74530810d28ba525c52f887314c928162d086e30606355ca4a85490a9e2a74b0f810d292e28c455149f993f228127e5c1bd1f954f3e2d0859d13fd2e4e370812b8a9e16640954a5597262952099c79d068e04cc9e7939cac530d2c60853c1914e4e7296cc8f1090a23ba94dc6e31aad3f2e049859f278122ce2d492d88e5722cc3954ed1916640fa653ced11f9602e47a24c5983a209725e9c35514d52a3e5478bd304f631625f3cbe715552fe63c3853e97bb126c2488ca683cb012c0f24b9997f209ec5cc4a3194ca09f451849f993f227ea5c9d29b149129165c98a44974b0d241a58ae8972f09ec0dd8be7172e2e94a788bdcac4f0d441a58c18ab470d54ad1548dabae523247cc8f911b15896160907aa64b4c9435656239b32316c13d8bd4ac3f587c5305621a37e1c7c8e0555fa37a557c935561f952a09f4516561d95221214544561b85f22fe25e2c49b09222f1413d8c48a49f0c3c34e924f0469319662f872f18c9583e2ce8ac4a6472f7c3978bd8947f06f413d95c11d7114d651f8485147905b6991960f038202743c7878d0a6a08d400c8109009a05b408f56199406298ca6c8a80ac2f1e84b0ac1bf0b9e224441b9614ac27296cb0b8a7a8b9755f43d0961314d6172c4fd5617837e0d4475c56159d7253dc52cc34314b1584eb038eb8ac232ed413d8be4a69309ec9a48ac8ab7756ec535560f820214d25d1c28704f63ae41a18ba2972b229c3b14b9397260a1c5ca557b8f422b042e58bb4a75b29a45558a872aae06fc3d4957a935326a447f524f8f1e1e3492793ad0405583624d84911949582e3d494d895cf314c13d8bce95972b9c13d8aca98df0da413d87f317ee1c0c63140c3818617325f3cbe704f631ba991d3230cca197cb00c67d0d213a663d086ff0a923a62accc5490a9e2ebc9fc8bd493f309f44fc549f81ca136a0c6ca6914b6289c52f8a63014e12243d0818c88cf29e451a8a8f153e1ea42334bf584f60bd45cb4b9397262fd2991c6b52b3131b6636932314d131b6181949e95cb528c6aa8a6c95832b9413f8ac0976b31b413f8bb4948b28e4b008a44972709fc5c956098dc61b9c54c560786a20d3c50449a9935209ec4b25605934e09ec4b1560392aa09ec4cd48f991f209f44724b9584f62e52b00c27d144557ee24d84a52be32f3413d8c50ab7728dc13e8aa8a6cb57ecaf84c6194b64d9453b4bdb975e2a7654e8a2e975f2ebc13f827b18c12ebe5d7828717b52a76531827d1539005e2a485530a9e29cc00b8a70978357fcb0095bb188a09ec5e055bb8a9a151cadd827b18ba005c63156018f0e29e447e88ff0a8e4dfc2a68a9f0e5e2a5aaffd28b2bfe58042a995f0ac030a1c13f8553175157feaff855314ed57fe2a98a5b26cb09f4514528babfe4a2c635827b17c54a2e9459364abff57fc553557d837e55f2affd28b14d157f678983f121d157ee143827f17510076007801d013d57e62578418abef0f2c02b55f59e8e02e47e655f386962b52177d303032e0bba080c009020157c65df827b188550fe55585a1140d26c6a1f89b1092a26faaf7c3e91cf557b6148948aabd746d48e583e9235557a622384531ffd51262d09448a9531e3c3c680dd2951213612780848f4f1e9c1bb440d909a1032af3c5f10bee1ab2af2c7a306ed1916a448cbf29121912af1d18b055243fa8b5d0c922d60ac490155e19fba47dcaefc44923b9577631683e0abb74af46df55d98b0215fc26685b6a4d30124715c02d1c55493e02893faa48b012402391309edf4914927840907de3dba927cf8d07e2493a922cf7f248a0fdc9345179a46e0ac48bc55d7abae0ffc2058f4eabaf47842008f58a91b482c8ee84031ea935f66be948d1efd57567bf9225080649a262bc62d07b1219662b8bb1014e21926b5c0551ad55306ac794c095b30d0c1a7835115b126ee4dd95d38aa615244da55d18606) (ReplayFast.packedGroup 6 0x31be5a98a1f050e2e32609c34b06a2304a634cd291b05319e623834318493196118862b0cd1318e2f695c6984f0f7c0278804983301041d64c15ab3a4ba2606c7750efe1cfa604c10b05e1022604480309803198c5fcc7ab0d812fde30685eb0cfe1cd43354bf5a4fa0fdc9284bf38c2a1a425f4cab316aa0d3459c4be78e1a55ba5f0c02f1c6514ce3aa85328e5f1c343974bdd8e2a51425dac63526412ebe3068c26853f16f414f4b5d89a24d2a567cbaf176a151464742fb959e0bec5ae8c5285f70bec1838c0896bb0bfc5f749a996ba2f7417f830717d918be317937a92d325a44d44bdd98020bec62246258d6a18925e2d2332022112492f4bc18492051a5dac54f175f32242a48c82974f2d8424c8b569747231c9c684fd09c642025ccc4471ff12dde7d884411f5d2b3693f9109041a44fa52ccb7709322b32527ca59149e0894105913c96cf18bc0fe4b5d968e2d8c17e8b2c95cf18146734ae188923b22567cb7116920bf45974acd891e2d9a356c62d08de1ab2565c1bf03722aca560c40307d6494a548c0712a552a3e27384f924ed299627f84f709ca41fa52ccf251e2a08347c84a4fa20e086484b4a49aaba559498d4a438c0e442a51cca4314723c5c77f82171e0928e651c822304123c9a51cca391e95290e9ae822d042a088484c4a3f8c5e07fa51cc20d1e39289e5138f591e0e083478f4a27944e433c10c908e944f082c11291268c4b1894502c60d0cd90e66023839893532d8c2a48b5c92d3154cae148f9a34e3d1420191be91672d8c2a78b5a912f225c7ac8f4f07f63d4a44bc8970812100c8ec4897a3c20ff49004893916200bc97e46db8db6527a439c58b195521a664b82fd17fd219683f84ef20c92086097858b18fd1a4e3058ec88b971c0416a45318dfe14c229ac535089a110c8eb4535a3f211048ef44d187260e4420e446787260e4420c442381ca148a16dc24902720d6c19e42418ea204b40c6d56d0ed105b645d931d065104aea4b85b281c704fcaec401782da1ad400b830f0475005e00b816d031a1de49f080e30606586c3cb869f037a2f1417c938317de2b3c2ce84670b9a2fa4443834b2781038e347869f0d3a19f43bc93e10d261e1c3d081bd178a090407186e327060d9416d81c108ce04acac18a4285b724445678ae1250e1dcc56f40e3837a1de49f08b99135a26ac9bf80e314b1090634f877927c22f140de87a10d1e09ec120854905b6119c21186e306a253dc41a8831111a229c2e687650b3a1d445cf442392ce25a216dc7a12b8220e441a888d0b9a0b6c9c1960e85b72b34a6c8bd0848309ec34f877927c22f147808a3f06a20d0c2338ba6831b05b400b869f0ef24f845738be72c1a06f42ce879b0b9a224441b818d17ea53da0c6c16d0d3e1de49f08a8f002e2b9ca3786932c1a2f9c3cd859d037a1734442886108ca109421196050d1e26a49bf878118d2063416d8467028a4f7c44b81db899616da0c6c10d09a1005e0b6868f0d6e1ad434f869d0cfa1e1c00b818d061e076c9f2945b25ba56420c6c18d002e05b43bc93e118da09021d3c351116656b2120c68f0d6e1ad434f869d0cfa1de49f08787074e239451c8a5d14d655643808241270629844fd8db50ee656fa1d3c7a10d6e1ad434f877927c21a4c0df83a708ce172cb0e853529ee1c0441794f5149e29322e5c1c1112604349d78db5093f1f7421043a78f421a7cb0388391062229c1d3961d0dc64f3c3b543a7ac0e2b2c0868868831b05b4347869f0ef24f843c389a911fa555c5438be7275a29a49bf81bf0b3a0d441798c6d27b24f943a8829514ad005e0b6868f0d6e1a7c34e867d0ef24f84349878715ca0e9c00b849f061e076c9f295b11ad62e6c0c6830329d246cc53d8aa1076e2a4224fc3a702da1de49f08c6d0d1e005c34f8ae50ef24f843d085cb2c26119cb0a8a27149228e45358a5f0696559a233c1c10d6a04e4927823a874f05b4347869f0d3a19f43bc93e10d264eb45348bc105e631b4ad8846682db1de49f0816d0f0e219424f830f02164f9443981bd051e4a2c3d08a550dc627e45518303074e1d441a58b930eca208445c8db5104623e24fcc613173523e67298ac0893f21943bc93e1251619f43c38a4510e657ec24f88f905f206f43d087871746173c1d38889052220746ef946701fe2ebc9b79324893f57ec522928b05f206f438083670f421a4c3c395ff26ca2e8c2e7849f074e222444295cb052220743f98ddf28ce1d4c07f8baf292e319a47cc54914ca2ebc316945d0d5921ce3bc93e110ca2814add48658ef24f84948878710ca0c3c9f282952b3e35bc11d48658ef24f8494592910cfa05b4522887313f223e4ad295e70d5a35bc31695fb095e107c17c878714ca1a4c9b2849f269250c44324a658a9250c45d748f982da1de49f0929113f2291494588730f0e299447c40e38f42038a532c2f914c927e63c089f906b60744a574a6594aa06f4532957b0a9251745d748f98ef24f84522928b10e60be40de87012bfe4d9425088a314a921ce3bc93e111f24a440b6878713f221ccadd4b9795ce2a1a565d57d0f422ed475c4ac9902e32ca268c4d117f11dce397959282571b8c3b98be917e20d2c3a8812a8ee71e849438773182529663d081bd0d3e1de49f0878717322f74b0d89ad0e024dfc632854f25a5)) (q (ReplayFast.packedGroup 6 0xa444448885103a208c1938325031e08f416981d704d93b1609683229d6b070ca6c4ea98a4a38bc2914ea189323a0243fc2a1042233aa2b2c587084a173443f85649d231dc41934e878f5e0dfa73fc491117539ae24d8fca9c7317842f686fa9c2f0d2c54e4e05a3f21bacab94df79bee4d848774df7888a113c86a4de58cae19742fe4cc7998e34926eac44f08923a1a6d5c77f0a853656812917b055e419a6bcc60b0c0a46ba521c6031485354627184fb201d19ae30686910bd6178c3354d378bde179c3354d178be217a43354cff8bee17a43484ce38bea179c3484cc58bd6178c3344cc1a5ba4ad2658c30306a21b8c1654c9f8cc61eac1888746960b1c2c1764b03a86605fa02fc02d00bd1a2e30e864689af365426b836d06e22c0c6f2868304aa006c345836d06de0a5a581cd95068208f412e8087018a1a2e1548e0489af0a8471c82571bca135c67f80470422096c69b8ce30bae365226bc2a104c237921d8c10b06de1e4c178833519810e2e3d7867081932bdc2d08cb0811f36ac1d880310c0a2c1406483e30d16023c3588ea0811f023c40640c981920e2c5718e6a897316ec2de841129cd0ec61c58e6b01924ee4750808f09ae3a440d5819d15c651342088e7f1d6a11741d885292a5e3aa21d8c5bb0b7a327c24c8cc4811f03241c58e6b0b760ec430486051d8a00c457186bd011e10443328d171d423aa475a8e7f043a03042948a1a87631abc064838b1cd62c0c1d8868b00624ee47508d17005a12e495087fb0f960304031468b84e6191c44f87fd0fbe345a1d8c0c9071639ac1f18ae2871703243058d172a761a2c6a883b107161af47504d518d161abc68b953b0c1600c458282730fa354d43ef468b819216f4345838b095e3a82345cd172a76182c1d8c21d1d910e2e2dc85bd08824c4474840c99a2e03244378e9083ab514c45840c983aa3b143048d51043a01bc1c684b90066071c95083b10fea1fec73587b30f9603246bc80990c2202e403183e325d507566a88033038e16f410e80b903aa39fc1c5945f0062183c4378e9100de0ec4735868b012e1114750841509551a2e25c87cf0fa21ecc3df80c900c635e41f18041288d075610e84b9006616ec2de93971baa0754748868b1bee2b8613085d683ab08740ea8e6b0763182ca9d8ae083ab01bc1c685bd0b764e5c6ea83930172087425c8033038e185c0478ea903aa025c3e787d1100e1ecc3df934b019203440318df71af2026470b83e30d06146c31486d10761075622281d5081e3a8225cc5bb0b7a011c02484b8aa0714a4a81553b87c616ec2de840307d600c4a738e7e9607087468b40c98196032470b8b031d51531e3ce8303116a20cca9d8830a3871e6ca63504f816e47348e184ef09e646ac9dd904eaa93552482384ef2081552628384f1231954ae30a8dbaa7eb182c2008ec88baf01b40f1c5d70ba617440f182428baf4a8408e87f50bae201c12148cd8c0a0894466411d823a4a8254ec2f905221d443cb86e327ea20644118a9c95930a4472980eb1592209aa8ac197260553d6384853a8de31bc437785fc9dc70dc435487929d9f3b3c77182b11d9953a69bf86c0a9cf18a41ec413f828604faa70c483083153661ae941aa98717cc37d54a5821a4e9aa51c13b03820602a31d4630ecd527e3b393ffa7fe57926f0c5e51bc1525636686cf1b6d521e0a2875d0675520618c837e8763185c1d8800f0bf951fe30b83aaa8e7426436786cb035214faa38c411075551be02083b2827f04fc01254618e5e17f2a00d40106ed514623f807d27e31a0421e53ed828a4fb23acc7550eb217f29f5c69f10094f7e02083b0a79f020421e53c18c4e1c342fe4cef807e33ba9d6c67f0d0215e29bdc50d26d54d96384933e9abf00f46af535d869628da1b0c60b06c14d4e0148062a69701b4a0582610ba6090a9a4c7a50b994c960df94e0a647184c6f0933295cb2b94a51849118e14c861b7870b0f254c7634693eaa6371a8460052fd81065452969c05525a54a3e32d864f0bf940ee9478202a04b409416382b120753f1e7db82b11f8d0fa61f494c32ac14b4e31a83dc87d33c5c78483e91e1542a63888540a04b409415990a8a59f507c14c529184020b943c94329825a0ca4a3094e6991355d437586e319113cd679d8f3707ce3cd293fd27f13c61b9c4fa527f8dd61b8c4f0501ba0364b4292fc0ad04011b4e36b86d30f25493e38687930dae150a8fcccb10dc632ba2ecc03b0bb146fe30a83aea367550c96180a92591449e28493d48513220410f87f910220a22885c4c50c52571c02a92d08bb31764144509d8c56080284cc6cd0d961e4a83fc25704d93fe611793809f631cec37b458d8e9e16343b14fa581e603ec9ca4f97a94a0c92793c79b0b321bac3a894730b8d3bfe30686689d731c1c38285fc9c6730a41428a4c9c53470c8e684ef2355388e18992809ad7198411f4d3188661202694cf9705663e92659d353213914e67148d31089e388a034c53900a60f7a033c7090a810006034800100cd2c8e30883b084fb09f45918a1d04f62d42655d6232c3d320e318879298cb31943384c67aaf2320a630d4f318cd2c6e99d818094174d94630427d96360a1c13e8a0a96372c6c13f8a1098af11b413886ab18ad323e07a80ef06e24e540d8813727f9320e5c086eb1721) (q (ReplayFast.packedGroup 6 0x1d3c26f8885110e1594430887d114e04c423184650ac21d8c30f86970d8a181c3f788410f7a0ee41d2476f90b22174430888b0ede11922ecc8e70d56267c4ce8ce304be007c1c88011072a42d4b16809f1342268c2c3842524421abc35e926121ea180c10f85d8ac5b1aac4cf84870d5e097c1ca86bd2c5a268c2c384251ffa498414490f4ac5b0e541cb93ed134251ac4c2891303424ef44d6823d02d942d6473899d090e007c008839529aa268c4d08913013e42d22d3c0eb0dd6169a642c9a306aa32129cec66709a124ae1a6939c8d571aac49549d3930a1d3c9f689a292570e4c1ca80b10901236e495828104ea236a495c8d704f624aa461c8c313a61534b16963707220e5cb1956378bf2179c37d558f8e12563ab1ac393072a1a7c2405633a4e648cc277927aac630e4c1cb8da0ac5f0e441cb9273246613c4841562d9342165c2c289caa4ff1a7c23c49d39186274c2cb891693a715341c892330736245a4d0c13b28d5230e461891a92b306fc1a38e809187230c09d89dd0272263c0d0812924fe268447987a9037e1d4c4ac89d3092215944e1495987260e5424086ab0d3e256413f89dea4ff507446181a1027627741c9839524fe11ec4e994d5138549fe4ef88c3034223cc1c98395095e09fc93f528d81624a32b15d2a3274549fe94689589187278c46183511342070ca0d8ce2918717e42f386fb13c651ac4ee8589242249fc3cd85890e9e1da486688c3057a20dc41c8d75134142c616190b0ac4f0c341bf5623861a1c2c17681970709587e18993c2ac3b4ad4a34561b838252c2b0cc49b1871585e62a82811511585653f82811895584e0e287af06164c0a459c8b30aa615345c05611868e2e4ab07d1c121fe0ad4901560d95b6311c0b68c0eac0b154c2a68c5c9f2f1d447cb5583ab062dbaaffd365262e4e42afdcd3b174d407e80f82c31c21407eafd9031055a407aafdc2ab058a42da095c12b0b6d57c6309956cabcf09e4514553588d2550a5d5d535175609dc52e55dd8da6136aaeccb4704f62c72aced59d1429572e25095c78aa60c0c78053a586b64e92ae1cb6104fe2c72ae0cab72a362dcaadfc30b26f921360a0884cab632ad43f18b3a95632ac455f8e17155d569659d8e1716c954c6912926b0a0e41daa61c1b90b1640ba206c5530c821032584c5870b3e165c58453e9a7d216caa09c5a103724f62747c45308923a3a812c59d0b2e2e0a6cad0251b2939962d0941306a654c44184dbd87260f3473294c28d3319f433f8792814f029c34c8dbcab3b2d2413d8b1eab332c9c13d8b54ab27546c4fb5591926a235413d8928aaff54f4abf4e018bc23802ac6c60b27ed560e3578c51050e2852abec3cd0e2a5632abdc34b1d0155e6842902d0562410aabac2bd056a4832ab9c777260555be1418a60aadb4d3c2fe86832591559e543854f14fd55963ba86dcaab711f46604867a8d2219caad556185060a045424c5194ba31445a442a58bc60a92072c0e525b955760cc87792591556e961826c886b02ac21a535586ba4d529fbc03b27ee0e92a25c4a50fc531be05e946296ff2dfc6374c5b8382323c0904b7f96fe0a141418a6896ff2a9c1408c6a952b2a5462d8b7ea0a7512caad905309f6417aaadc4fd09fe478a62dc28118b5556614282871695555e1b880a9010206c28d4cb2504fe287a5c3c54f0a8a2e1a832d1a909ca46c280ad06709ee4192805d5f1150935466a8900b09de4052aaac44f006a0e8aaa3c7ab29d154eea9d827704ea2982a9dcbad050228b2a12c5b70b66159c29140e381c616ca66ec06f012d299e2f9942494670e4c1e68cdc824f049c5338a32a8c30e4c1e6946098a30a146285535850209d4515552f8a9e312a5d8c5491899299e13b827514cd28ce51982811761548e88f8261228904461c983cd0222548a8e9c6070c06474aa91c53f09a617f2a6cd0c10e3e430a00bc6a1002d1f5e50882fd14191f3e3bb87870d8110d621a8804848700d403680970f9e1f5c40388430486174c1d154cf8d3e5772a61c7090a7d52060de9554a8bf1c54aa34d959b2a4382a29c1c52785511e3ad833ea84b0934467536186960a4497b94cf28cd4c460239310998333049cb534b861e3ada988c21500c947e6343856d087945c623492d2a073196c75c4fcb8bda17943344ebb84024d6c02692c88fdb1c7c46640d381a61fb26c3cd8708d20ebc004800b2a460f7243ac46907b90e3e1c780490a52001c43a84c09d6710549bb4e4d8ace136a711c2b105860b1c81c4e119c220abc16091709c23417c15490469be31c2c7114dc3862a53723b5c3550dc61daa0c5c5950315369634f83d508fd35d63d694809a97178ca614d11844a517a570ca21050e2d520a9cda502a63934150825b040e352c0198ae1008e3442634c1831b8605fa0a9ce111be235d41a08c6909ae0db40cd81a306d6054c6e18d4b02fe053c56941539be235d41a0836d0336068c1b58eb30306054c569cad9174a2b4a708cdf11aea0b1475d4df19b4a0db41b7947b05523842570c2a104ae2b846f84c69a3f231a412d8d4a98d347e412b8df11b4a3f2c708803b05420db41b582af06be35d40a4817b1d660d842298c68a3f336947e58e1105523932877c60d0d7a1a427e5cc331d760db41b7947b058e35d2764c08921310b4e2dd9424831f) (ReplayFast.packedGroup 6 0x49246be84670bce17bc3f7822f0d7a19b23f7c39107263bcc305876f072a1fbc1f5821d2482186e8da82bb057a0a8c15a906b24a245fc8f58cc306560c7c30d91528fdf0e441c98ef30c161dbc1ca8f791e8e086c15d82bd05460ad477b8f8f1e6a3d54661832b063e3cbc30dc61b25411fae1c98391249200642f782cf1de61fbc3f58201040608bc04582f51e8d1fae1c983910bf20b3c011829b1de61fbc79a92491afa119c2f787eb056220a47c747ef87260fac2fc82cf00460a6c8bf8391249235f423385ef0fde1fac158925110531cec71f47ef87260fac16780190bde0804101822f01160bd48da47eb87261fac1f5917f236a0b4489847eb87220e4c79a8f4705a23c8a3dec70b193d1dbe017803b1e251596187829a88cf1594102846701164e4c3b4d095040e569a233c46707260e4420e85650ed21af414188fa8ed315941c98391083a119c140828504ee022c35e89608ec70e541cb844709d2496a396d5df1fb915961c98391083a15943328ce28bb31dfc3ba87428acb0e4c1c8841d08ce15942ec8d3708ee04c439682f5125d1cb61c98391083a34dc2338df1095e1aac9c945d988ce0e4c1c8841d0aca19844a385d92c260c0c09845d9928e0be449745658c72120c1c983970aca198446b8947037a1e84a408e99111224f44578d8b0e5a24ba2b2cd37128611dc098828711ad079631181e487070e441cb938d246e064e84284f124e9063e2c38862826304c44d6415182f6148a098c131134a054424184652b6d05464ce859d026226943cd81511226063c0458953070626844d18565032622144438861114e39bc3b4899f0682129cb1a899b03420664a4788c28acb0e5423294d5133d11961c9839524fd0e0e1c185570b5a26740a88913032603dc23241938b3a1e6c0c985cc88cb16743cd818f07220e5c44388a72b2e1d8a1c1c99d0b3a063c1ca839713464fb44c2819306964f620c9c1bd11cd063e1ca83970ea2274a0a8c99d0b520e541cb879b0372239c049849b27ba17344c2888727da4c246424131a53e022e045813103260e0c232856502a2160c1ca83970bb250dc1ae93551bc60bcc3ba87790f5a524c0c78dc31295063e0c78e171b8624c20c7c9f1132a30d4993834b031d1d4e1ac962a8bb3006416785ef040a08046f187ad0bb11a5e7118e108acb119416780190bde1594100890708ee176669b8a488acb0c540a8846512421aac48c84930b06249c1cb81c5260653141be8777124a0d0417c95770a924cfc48e4465859e119475a93ef120d119675a80190bde081410092d102a21aac48c84910332506c1a08e5705e6069c2c18477124a1194abb892688cb0e4c1cb85490a7a24721c1c193011604c40a8858308ca4d541ae83828ac30b941004383838650dc1c187ad1d6a1584185897a8ac34c9c44388a7061626044b5897f0ea20d2c9ab44658bf2008c4869437053a15820c9c08b026250dc0a886ab032602944ec898d08ee119470b89d6832750dc0a88583032611960da85830bf2008c23b829d08ca15844bf898112d61e5c3718751069a518c04989728ac30714185810b2ae60bb2232c023072a0e5c094812f025a264c4b585810616042ca414193a86e00642f78395072e0b3c0c98129025e04b44c985810eea1e049f093a1040241fa0c9d437036a1aac232889108ee064c07f81050aca158423b834d153a39fc4eb456587260e5c29e8990832717e42f386f506ce1f040c987e1103e20a42b2899706aa4cbc0ad898f01d24dca2b2c56513ea0be483c45658522394a232c367286e06d43f580ff020a158423b84651322385c4f44561ac6227aa232c393072e14f2231c395072e261c9f689b682a3160c0a888d3286e238c2318465037252f448144658d564b62231c7511205054635588f10b0617e4011815111be0d9c22a88ff0f421c0423288fb0d2a123c23188850fe61d2c2b088e306b2510a231c7a10b8e15242314561872a0e5c3a58753292623da232c7af25664e8c232890288ab1eb46f14151838605441c288fe82a30e4c1cb8d8b11ea1bfc2a487a1111e235c35588f1060a584c47d848f0c7a05442e34131811604c422a961308aa1ebc9d0890308ee23fca1b84658682237c54e88e288ab11543558391072657e2231d63111e91156355845511fe362447d88eb0c7623c424584b12a2d115647d86ab11e223ac24583932b1e23d41db845511a612c492385a11205115635585e7072217bc1c981c3298a12c43368cd08263022c0988eb519c504c6045801f0022027c09843b99f8e4062098c3b908aa338ca1b849b08ca0d0412b8463277a249c0d0946b026111963d786a1286e0dc42fc80190bea17bca0d8e87032a06640ce946b25a21d7c9484463836a1aac24d8463132e2634740815d132604a4a3544638d56118c4ec87512825118e096815d812606d41c88393072a0e5c2cf8e6b1ffa40347f68ff302ba1e843cd84250a52138c4fa89ef13d6278c38494b688ab1aac4df891713a250dc4c58751069a1244a0943b9a7de338a098c90f123e06f4abd4091a03202e47c9408b8bb2160c47386ab133e267424381bd135a1e6c2e68887114e0e5c1ca808b13464fb44c2875106961da2045c5d90b06239c0de86ab133e267424380a511a20e1c2ab84250ede115c22a808b012226b42d6879b29ae)))) (q (q (ReplayFast.packedGroup 6 0xe541cb814b0a5243c483882c30a3249720a5c393072a438c83482c30a32490a069c14f0a8e17e40118393072a0e5c06985290296146442e9027069e0ad414d829d0262130c825414b8a52137c1c883930296434c161921a829701bc2fc8023072600d422483a1107620fc96388a1085e174c2ed814b0f6a43b415a834f23720a6c185813082970d5437640d389be0e4c1cb852b0a32034c92582c321cd034e0a7814b0a8e06e4297835507220e5c06990d9058648c2069c06f070e0e5c01a8449074220ec41f92c7114210bc21585d30bb617741dd84610dda1ecc75680d28a57053c2fc8023072a0e5c42e902b069e0ad414d829d02624134261d3ed061a27b2065c5470372137c2c18393072e13c403787e5006a11241d0883b107e4b1c43688a1085e10ac2e985db0cee19e406591e908ba4f644e840cb8372137c2c185290a56130c71e80cb019e056c82a87e10a321fcc8f8879b0dd91f961c88393072e476c29491d48d5723d4355827b12b91ba61c983971fae14a47ed45d786a61ea40dc812f205e1734074888726e6229c36f88d28a97155c58344f187260e541cb91e50a5247d2090d63110ae17e401185e70a9613c44ed85d713c21bec374829b06260482374c85d10c60b1c3da45d790ae152c2a489da8a9717e42f385d70e32152c372c6f526e5152e2eb817b0a96152448e454b804614642eb88570bf200642f786e906e6022c97d820305361f9418a854b0f6a42dc88a82071279152e2fc8023053600642f783730116080c2eb885707261b9437189eb0a962164431803b074a210c3e6887d040e252a43ecf1b2222207e10e954e8fcb17e4011829b07220e4c1ca83970fca1c8c886915d1f8645848af9165214a012c31183e710fa14a477747e58bf2008c14d91670f6a0be44bb46e981d20d042c1813106061e8c0db8377106620d440b87e7196223c446189ee8baf0d042c18395072e1ba417985d701d205ec47181310fca0c4c492881f106a1f9c9c588f1132a4fb44f6481fa84627d23f2c17b11c604c407482f30682160c2fc80190bde4ac4473831b0402207c49e891d11be1f9440b88f30591237e1ca8397271623c44c893ed13c9207e00c85ef0402218c40f946711e624ba40fc0190bde080409883410b06207c3f388df11e2241c479c21d040e3c6a478c1b7025e056a473c9e9124a25fc0db9467103220bca7b89f491c717e400c85ef06e60c5418583190116251c10092b112fe27a44b2886303b2087478d45d78dd20bcc2fc85e726e61bd42eb939111c60c6446fc3410262230c4f288df12f1238e37493730dbe17e42f386f50bae4e441798341063204c44718d5713d6237e46f946691c7355c4c048df903220bc41c48d38e9e1e743b348c3872a0e5c9f685ab06bd175e9b985f90bce1bd401185d68dd317e40118395072e230c374829d11174fb42d9487d8c1637ea374c393072e1ba444588630a321ed415e887c8f6b0e4c1cb918d0a52460a374c8c313d2234c28c939112ee215c1c88393072a0e5c4f5847702620bd48b3915d1f8645848af91650dd237ec1f387b491a74e444bb891d26e61b7c4f589c90e7a1e7417a83a691870d042c185f90bce05ec0ba85ab26e61bd436f88c3111627ac4f2879b2c3e1d3c4bb87671172208c97b899106b204c4468c2f51aad230e2fc80232c3e0a6a445c393072e217443182bb10fb457c294916490c70e4c1cb90af0a5242aa42ec393072e4104294903c90b30e441c9839722ee14a48b9412187260e541cb8d8b0216276c0908195038a070447981310b62151c14385490b0226cc4ef89e10cc24d0242bc4df00460e44008839710ae389c5d1485789be58da414c1a50f25190e01d860b088e350c32147ef8e160baa218c139066d001e003885708611fae3058af88edf03dc28f476385860b04842473d88ee04c2396cbc50ede487c2258fea8baf0c4c14d44f18046004471344678066175a1c1c01f0022027a0f2c391072607946be92490d7a0e4c1c881e51afa119c25941e588ce23ac1c881e51ec6119c00f8011018202e49128feb013e12ac35589552c0609fc75a89b883cb119c0f28383011604c44aa88eb0fd609fc49b93ef13710e0e0f28467135e0e0c3f7820503ca119c4de873d0e5a118c4db83471342160c278472d83ca119c4de873d07061fbc102859106a213c61c88395072e432c8fb92052412182c396817927ee13c482d473d87060794233801f072200441ca891506a647dc04f872c8707079423389af03ca119c39e891507220e543b1876f178a0e0c87984491f691dbe22384531ff50e0e30581e508ce1cf448a87ef040a4fdc0bd85f90bce137c37d83828ec70e441cb817702fa147c4d987632c5d1cf600f8011072a0524414873d013e1dba414c1490fde08140f284670bf2179c00f8011072e23ac04f80b91f6a182c9fb84df0df635423f7c1e508ce24dc14088ea8fd70a0413b808b12a91dbe7bc84491db91cf623381e5135d186e3d6837e83cb1fac1c983911de61dbc3f787690c360fac79181e5257a1fd41b0461b8fde1da41c883931de6182c3b78395248220a439e861a90530e4c1c892491afa119c2f78e3e8e7b0e441c98ef31cfa49246be84670bf2008c2f385ef0e761cf492882b1058645fc8f5829b053a0c44197866d0d724c823f7c3910726) (ReplayFast.packedGroup 6 0xe441cb814b046e147428f86df01d20a9c4de814b01960e5c1c882370a3a1b7c28f80e9054e162c0978c7f2612221c00c801f00220e4c19389f30cc2105c4818483094e027c4e8815d13b10c9e9938902854f162c0dc879b2ae108de0a581b902fa151c2a289b3070e0eec4ef8ea11385052e0dc823702961ea439e423782fa15140658391072a0e5c28e89dd27da15e44c783870bb20c64189813129e225d20a5c6df02fa151c06585f90bce0e441ca83970df6147c0a593ed28d615e411b8cc302521d2c2d09391137a265c4c0939d05220414381894b064e0bdcab48826829705f42a389b713de052c359423781d21b7c1ca839727da51ac2bc8cc302521d2c9c88c7f0fc21f9c41188c10ece265ca3e898082fb00640658391072a0e5c48e82a713b6147428f86df01d206e40be89eb0b421e6c1aa957113ca4fb44c88cc329164e44148897682fb0a9c4ed839701960e4428e85f90bce1bd20a5c3910726538200cc01902fa052c0658237091e4e742f789a113ca276c2c28383040225dc49e82f707420c640988a4f0cc20a0c4f343a181960e441cb91c509c646b21c1c313255108de2a2814b0a8e26cc1dd8ce282fb052c23084c30297032c1c883970edd04ce18d8663046d032e0999631019626ec0a5854708ee04c41c1817d090611944d8438389e20c043de893682fb160c09887a9037e1734448883729ee26f2099d6310196574c0a58547137210ac47540cb819658c40a58549026627c49ce894311f6273424d8477084a27ca099d63102961524215817d273a11dc09988d682fb58c4244814a8197032c00f8011013e0e0c0be817902d205cca0d83a1026112262a488fe874336d426894fb024606ac0d386652036236a1c1d63102960e441c983a10985052e0a583830195052e065817d029604c42a58d750911152e6ba84608297032c0438583029611844f48489123a152c4f544898bf2179c0bc86e48297032c2c185f900460e541cb89eb06a21aac4ea85db12ee4e4414e93ed13ca177448e85b10296175c24489b48bbb05e40b9961e8bb71aac4ea814b05ea26d424493248a970d4437183030f460e541cb81b72882527c094812f0e9616044f2452fa0ca13ec27191c68a5707049b6817e89e30bd44b844c38a8a15244f0448f93b615344da446388023d42099c2830261048618d81228197048429380cb0a8a151c09989bb1366123c147939112e216cc2ab829108c5123e147939112e2070407b93a50522261a099c5e70bea1a441c8839302661072212d3c5026104ce09085490a8a10942c186610d7a1aec4f0846511fe52cc4eb848f012624942d580f70382378c4fa89ed274a04c40998994891f0e4c1cb90010a523fc2215c28704fe022c098847712c9109609085490a8e273c4d784d10cc2199c4e6893b050a23ba090d6310242276c153c54f0a9a27a44da873d02971344330866713ce0a0c49e41218bf2179c0908341029627a4153891d02f61b92153c9eb0f2e0e541cb8b0727da26444e4812d1cd623d20a5c0cb024211dc09881bf13d60d041478391072e230c4f2814b0dbe0a9c159852329ee05ec41a891d0fce20820a5c9e513d6355c9c882f512ed04864f5814b02422474065828f139227a42fc85e707220e5437a83550dc63f148f18345889247ea0a5c121123a032c2c18d75026227ac147814b272225da0a5c79d06a60e541cb829105ea2644a1193ed106a20c44f287e7114e1d3c47882b30ecd048606585830b5627ac4e489e50242130c1ca83510d5627542428425264a0a8c86341218bf2179c21540cb8bf2179c09096310196052c48e834508560d141c88397091e03dc291448f891e27aa261c1310f5a4e8a247c5190dbe16ac4f281c11aea587c09888d112ed0d161a2846101a627aa230c9db0a9e27a21a2c9db13d617e42f38391072e0d144f486f30dc210be90384e323c50d166ba8131139227ac2c18395072e16b40df86ab292627543a5848527b1052e1a289d1019604841a284610296034c2a48924829704840658345085e11842a4814b139d118621789170b0607042d580f713964dcc0bf879b0e9e1b7c09c8767131651e445c442f8a8a270a1c3c54513c50d162a28121068a15241c389e301a627821c3c12101960d141c385f90bce10ac09080cb068a0e1c0a5c5f90046052c14d80f70382587a0a5c86302960b0c28c87b4885703dc37243bb87220e4c1d0c66108390e1e2a48925124e034e6ba83510261032e065854901a50d1627886e908921f92069c0cb2c62153c3d089db037205242c18395072e27ac2d993ed1322522c1a68e530ea2034a0a5c85d0582218a065c1492c6204840118011072e032c1c3834509e21ba43f284491386052c27180fd20b10d160a48395072e15144f08d7502620d141d0898e870f05242c18395072e276c4f4854d136a35d40988387068a26441d0d3ed0b5d0e1e6ba81310f520e441c986ab13aa052c1c389e5025e530c241848f082e19844f3438783720e541cb93ed132204b481784851391052e1c8839709ce13f48ed40cbac62160c1ca83970a96032c4f281b927da26444f587511ca61e6c1a6948b01a7208c07488b926e61b7c3b340cb8a9604841c9839701961ba406985291f5a0b0c1608ff70a323e62069cfb305860b0480785191f39032e065814f01a6)) (q (ReplayFast.packedGroup 6 0x2bc012490b837a2e4a1c9c5ab072524265da847d25a5227610f8605005a0124060889d1d39241e34086150c5210441d7800900160f7c21e88e30eb24b84a9546f98c1e144c367873b0df1240e89a8f2307fa44ba47fc50d09b1193631581cf0c1e1cdc39890990d1217f2325c6b1018200043e6889f0c9a1744325402b80560192316c62d190523ee1818ed129ed0046008954691ef004462d48f5802255b2479c0112be123c6008946c91df004481c48eb8022299a473c0111bc91bc600886f08eb300443ac48e380224f0209fc011027d237e0088b0291b70044a7448d980223e9246bc0112865234e0088eb891a3004464748cf80224fca464c011251d231e008931c91870044a22482b802220aa45cc011193922860088dae90ff00446b7487d80223a12431c0111d05217600893fc90b30044a4c485780224d3a422c01128c920e600888c8905b00449bf48298022233a413c01119912086008930e831300440c447ef80224ae23f2c011256d1f8600892ba804b004401245fd802217f216bc833105e207441182d68f7b34a47dd47b58dae15a426e47678dd616643b34217854236b410b8d8e8f671e0436047a9834620a2324c1b90c91152e1a9854a874313dc1d0476f8682407a3b2c2a11d911cf62dd947286c300ec1b047039aaa2b92379c0ad2b2913c609e84f08ddb1eb4b1346e9aa6e21fa372c0af1b491b863058a428d670c2ca2946a38c2251c221ac6a308691aae2078d868cf3004412f80cb272919de17c909a84830d3412043a78f3a0e9a324c79b289117e611288448beb1e6c35945ef89fe2a3a2f4c343174916c605795f685d7198cac2427da7564c520c5c30f0b61007600e818b039e08c413e80cb04f6240213ec35104fa032c2fa82eb052209ec18788dc85d70bac065827b11c109f617983510bd217d40e880cb039e09f4158909f04c2423a13ed4231062229c3ce83a704fa1d922f4c3510636032c2fd85e9039e074437a85f9124509f60e981d10e961d4419c8988803b062c00e85ef063609f22f7c5ef04f9190e18887ee84fb09f44d580cb0bf617a40e781d1134e1bd42fcc6e3225209848a545f58196074c0e781d12282098488745ef8bd217dc11986630d21007613e89ab003a0d2c4c1401d98b20bac00e418b84fa062c2f789ab13060d2c13e8935039e17d4847821d1e3d17d606581d104c2081c84f45ef819609d413e80cb04be56422f3c13b0b564f321c9c13b0382523a0c5c18b1292032c13e82751355062e0e981d1066e04e413e818b07260d4448845db806a360a1c9c27d03a6074419b813903160e4c1a980cb04ee23921c9c93506a624120c5c27d0196176c1c981d90315176e2ed80cb12da09d44964393839e423c0e9910f0bb609f40c582f70562445c894831d0e76289a0c5c1d303a20cdc09c8393126a24fc482879d036e062a2edc1d3039e074419c83370efe53f213ecdc30bb609f40e78d751a2e29222eec1c3285d176e13e80cb11aa09fc4a045d783a6073cadf427d8f5e378c13e45b183a6073c9be4381821a019a0adc54f2a41032e06581cf03a24c7c67f40cb819625440e88381121206dc0ad89670f3a0d4c12e818b010e257c4ab8393299a253a0c5c1d104ba021c0c5415b8702259c48480cb06be056c1c9895e87030e044ab859d12cd0e06175894f12ce236406589510f3a06ec1c08831114e50a22b1d211219a0ac48b7415b819625440db83811062229c41a882d0fce20cc40e85b106a6073c09785950e9e152c9ab815b0ac6258c15984b51be24d944a6946712b516c60658951039e0c0c17a89631be225322a5c59511a50e06065895106a2074c0e788b505e60bd49be894c85d7074c0e8835b08610ba617582e90eee5452065c1d3039e032cadf894c819711dc4b180cb129e385c4b342d79d220b5a065c1d303a2032c1ab8337067206543ba838112ce152c48483550bf617a40e78d75062a1bd4494912921a2082c7ad454b8dc60c644b14393828a0e4a278c293067d138650f85491435134603c85fe89871adc35f9098891f153c5bd44898c3a18141068648884b1c1c31b4193a71a231c5d18192877735f421283bb07f20f9c7b544659872128452e446186a22c021c7c0110eae1d6c94740d181a20e3a215c42b07ea101c923442b9f020fb47b8442587763d741f68f6087770fd4203840124290e8627d84e5245d0e5e27b84f509c248c21cac69f17f10e4e0e981d10eba0cfa061c1b90b3e126c04980c284fb007462c4127824e09f21c8c351069e2c321c3ca952ab255bc50c438398a25584ac143598c1a1a42193c7ab2a210a9e1489350846f1eb41ab837e83cb00bca9f418fa4723fbc225922282fb1d440df961082bb1e1c2a1414b890a063a098c3e30965034e80e9035056240da065c3590861022e1a883031071008e183951a803f0d349c440118022079200ccb95110d0046b18817d019617e42f38391072e15142a4801113c21bd428e401182fa151c2a28019019617e40118391072a0e5c008891512364e7428e851f120e1b7c0748927003e034c045813112164e4c18c8df1121a0a6c17b81d92242443488d911d2232190c84640d3872a0e5c0df9581060220cc6ab8817123e0b2c9f6828f121e4e44148890c803f0d04069401180220d046ba834f026100460be85470196) (q (ReplayFast.packedGroup 6 0x1004112958c84e712a472782ab09ca12a41398d93058e359c01c808f0b7633f42ad8e3b0a2e12e4a268eb31c8234d4723852901762a4a2adc4a919fa10045f088430f9a364c01685bb0b7a13546e09397103e390226ac02d008e082c0324273848a380c6c982c71ace036401c808f006202641398d352a12145c7278e3b19fa1c7c5f0944f0ab500d601a83a483bb08bc0ee44a985860aac26a8d9701da12a46768be1107e21e442187cd107621b49628401005e13bc3bd86c999b21b1401c842d0dfe01242aa84c10782018438e80cd019e029424881bd2652173226ac2c3058a357401c808f0a2e5134693878301310aae0768da31d620b0c72540ed8072023c25a84d50d9203b2122c1ab033a091415682ab055236cc09287610e7600e40478d5d0f13146437b47618072023c2dc8d71013214643f88d26848b37f414782450ec235c23c1c039250a023a3bdc1d7008e060e0c180648ec300e4047817b0072338404742458ec209146c947619ace1b1c7108039011e14647d88d670072023c28c85b901321fc469a46ff9b4614a421646c785e62712323c5bb0b7a191a33dc2111dd5191e31483e08bef17dc68983eb1cd109161228e5b0552387a300cd1f056233da2fbc3f507ce34022efc62b0cd917062dd85bd29cd162e734840b1a0116166898cf11a1e156629492e2848b0ac41618e0283ab02ec0ea4183830633b41038cf08307084410e8d8481db16e42dd80ed178e060c6b941e1837e152437f88fa834b383c2948e0a8073078401c8583033a06942dc81c9291e09120f0c1e1048a160c0d294908953393c6d382c31d79109e544858915050c7e5b9858916d9091601c85b90f7216642c28cb883c300e42dc81c983922c042c48afa8393162c2d08cb883073ac41638da281db03b46c08d5d05623592076c9c11c3e0abc6d9407180e2166c439407195f6161457b40398b7a00e4437807103c201c4076886f030610542e0418380e203b443780390b7a12a46ff81c91d1101c601c85bd0886112c2238183095201c20c1c447088600e42de831f01da10542218e9f097239e4221844b1a8a160c0ce81a50b72096c2ac8e9b1dce060ca5c40ed90de00e42de80ed0886111c122831f895e398a122c86f01da112c2218031007209141cf880d1a8a00c468582591bda09844008852848b0ed430a80390b7a35c497584af083d03b601c85bd01da0786730844d118903b601c85bd01da12a47448ae3039311446a040ed81da00e46838e89006216ec2de841f076a4e5c1cf8219046a2962076c80d007303b43c6877b0d8203b401c85bd0b7217dc21b86af0956341c1f18031045609cc2de85b9086e367430287d0838f011c024839e81db00e42de85b90bee10dc07681c71cc2113435e8e88838f16ec6838dff277219943308e891d1a03046ce821d09c103b66a086bd08a23a22038c0711cc500e601c84470896110c2de80710956398a038c5bd15c612ac6a24039888e112c35789010d7a0724018803900e2087c1158cec80e300c41f1878d0f1201c41cf81d70c6e103c12c8d011b2e379c30282610ffd01c62f6803104e60e343c8878d0f061dec3c483b50c6e244c47686471132201c0768ced1a3e071c12c8cf30cf601c42ef82450d8e0c7c6b88b1319ed03b6018827311da191c44f87fd11324b1401880ed0fbe369a076c0312a0635c43b08eb10fda368a01cc03104e60f8c3c8878d0f061dec3c4803919ca103c1158d4d0c6e34f44898d590c02191c44c92c52a0603b46a441c992021af4018827302660f8c22585f70d5e072401c8615081e17f46728d3d0d8608ac693838d038e181432384271131072648086bd006204cc22388fd073e075c1f185f70356067452481e1278e07220f0c03104e60f8c35781ab033a23b4323889f0ffa047c09280e903c2241468087df1b2d24163c187890c2a062c36e85fc91fb240435e81330bee0ed420e86150bfa096436183b5006209cc1c680ed11fa24740e5867b0ab2369c4828d12923b09cc1c688fd1a1e368c0e5867b120b1814a6587de9203111c22584430f1a06ac3bd819d1cc63514360944d097239e474f811f0a22156474d45f78bd617cc2fb88c68ab316ec2dc855891fb16ec2dc8df31bd237bc2acc5590a52167466948ed8c0218146d948e98e0e1c1446348e58d1e236c32988c6842f333410b48e1868e3b0246ec59d264923561b587af0da5175e5da8e1a846702ac0578858831714443ee4133846604cc00e80cb03160d741ab85d711ba09dc4a288d512924e0c48248dd91ba240449088e0846704cc23b818b8196097c48e413399fe073c0998cff039e062c3328234831733fc9f780cb0316269c13d88fc831733fc9f7801d0682062c47288e92b8e1254476418b8316249c3808cff27de08cc00e8341037a24a425085531dca228c4d54929819609ec4cc492799fe23749f7897d039e25b411a801d06821994ae5896e846733fc0e981cf05e608cc33193ef26fa24a4493830312d924a616782f9124f25f417a89a68b87170c3ef492583824f3407b936c91ab235424d893892471cec6e449219c2e11dc47e491f898e14f248ec91d2b2209d4472491d8196097c13b959092370f9c7fa49198fca047a48bc60f0df524560298d629227075c9b4862b011124461728716921f434415990a6921b) (ReplayFast.packedGroup 6 0x30476748f7834a0cfc1e0871691db0f1c25748d197da0be462240b380f602ca390c8d10e42484c391920a8e431c84392920c87df23b47ac83ef1ea523b647691ef07e24802476c8ed07df0fbc2048f5091db0fdc8f348d7a02656d47f548d5a32e4664220919a91a3468c8d0871f233920863ba833a8ac318cc2b0417382e62082462c1d705420f0417385b90bf9211e8cb9199088e467a29ac535108e4762456d3ab0959227ea5d889f1e12102486f489f87f60ff478b489996a615245a6489582e605a40ce487ba75612ba232ca5b0936119243cc1c110e121ce8d182c7209121be21092d2908f14d4423486581b21e323c9c7932405211e8ff844723e5210e24084ae907f0304769483d85ba3ada41dc85508410afe15f90d0904f1eac82286c0903f0aac101480d847e1d1430988d29017235c0ce480181b200923ffc6170a1e541a3fec7e525e91fc609f857c8fdb021401247d18eb215e23e3c35f1c9117563c2857e8ba717542e987c68f9b29cc13d8c3e8bab02f401985d50f851f1e05e806f1ce21f0e0198cdc81331bc404c47b988ee049a2a3ca130a8e286a13aca2914b609d45094793858e415a3c8c2c724191e361e0829a8aeb15d43d44783942612445ac477b8eb215fa3b0c36d071e069239ad579058e0abc8c8413d828204f401247318942572238ecf5507d647aa087c60d1b75039e08780e68e370dbc085819c881b0c44a2c405d8f4206f402e840c8d2f1a5c48790228dff238ca60425384a60504a0246d38c2a23d2028c051009a06720eac02f089e0752364cdb1012d1b1e22f816303391b1628c95088d331a6436290810a024182362c4e909d6419a34cc865210d19365da8eb706224ba2323c0b1077d18b603f819c8c43144c61b40318062235230fc03112291806018864c8bef00c431645c38062241a261c0310985170601892ce8b7b00c4aab45bb806255fa2dcc0310d3116be01895dc8b1700c4b0d4585806223da2afc0311dc50ec601883b08abb00c49274555806232da296c03111a11356018953c897b00c436944bb8062426225cc031207512a60188bf6891300c4990445f80623892216c0311c190f160188bae878300c4a0f439f806252c206fc03101bd0cae0189420855700c49b442738062209a122c0310e6907260188730838f00c497041b180624bc20d7c031259906ae01892ca81ab00c406a41a580621e4a0cec0310361060e5c38b8081db04b43a89462819f09d413b8a62819b3dec7af84531db1029601886d31d4902664698742811f52e40e44089a96632942488a8680cb17b42f2866c80c3151c66540398fee226c73d402b8f9a00aa018c2ab01da026401c808f0356067408f84a909be145c03285f700c200c46d98da31b2e33b4303802f074a20ec421883f258a21b43e688790ab21b22018c1ab033a047c01c808f0a2e17dc26f80cd1a02399c01680310aaa029443d4031809200b401880a5109500c604c8e730e3e00c42948089138a1e340d78559078a371430c82dd045e07f45c2947a819b06ac0ce811f0072023c28b85f709be03a404c808906820914363803b0c160e9441d883f258a21e40668eb10596347c29495030aaa205402487a1115a0f143108726819b137c305803b0356067408f8039011e145c2fb83a5107e21e441d92c5011227143c681af019a343c2c2855505ba1c7ca3d92b100620cac2f6822f259207f2066c4df0c1600ec1d28843014b1f3440f40618356067408f8039011e12a428b80650bee0ed426f82ab01da02641228e1f1b1a336c70786011c0e0694362802d00922f8441d8843107e4b1443687cd10f20f141e084c1097a01842aa861f0c42029406680cf037a124438e855d0abe2252032c1ab033a047c01c808f0952145c26f82ab013209140c18273073e01943008e07038e1f1a1cfce731a3e071c25d427387c609cc01885c11a0a100472f40658c1206ac0ce811f0072023c28b80651a02117c0eec02d04161f0a032c60909be271401d83a5107a226c032842d038e0e7c018864703ba371a216c52d1a0a191c018871f0911019626f803b074a210c3fe87cd008a00ec216821d00c910b61b0852c830706ac0ce811f0072023c2548517055602642dd85bd1b66365c6cd8ced085a00bc9cb8be10802011c42187cd030512a601c880b011d0aae0448039011e16e46d382ab1aee05ec2d78d130072023c26f85171cd212a44238e7d038e0f8c20185c10061071e01681c7299112a601c808f0a2e39a426f8d13005a09147098089138a16e42de85f7299220ec42188070f9a553c26a8205044a374401882dd03ba51ec958935b00260cac2f9825f1be610fc4548e8c8557026475e82c71b4d09ce1ff858a838f4c6426a4099811200e4047871b1ae1022613989c5048a00e4047808919fa33b467b82c10da233a428c80d92a1233944918098811309cc01c808f0556022425482450072023c6d381c7013235c470995af1a99071e1608e4e81130aac13980891bfa1d82044c2ab006209cc044840b0432071c2e144a98a3235c2155c1ab033a047c13989c50e7600e43c4808e84e700e404782ab04e636cc72d82c11b023af42548d1f0972156c9428e728ab7138c200958c897309cc10e8db289530b0475e82451c3e360406c8039011e00c404c8d592a12137c28b8e731a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bce099882884a702a4129438d82121bca155c1d70555001e1c6800680cf36f403345a786aa169a564c34d159119de1a48676987f06e47324c35aafa386a3b5c7970ed5306e1a58f2686530d341944b1b83822c6a254c67d09511dc63b88a5c97f744b489584451f792fde8d591bb088246f231bc68f0266231c416863697572eacace4be9a5d207d4a2d4be185820b0c828497989ea25e227ecbe109fa40525f0d233246e14148314bc783c22daa5d8cbb118a525e627d8978943354ec50c4b4b8a4614942d584dc94332d2c50c827b164109d613a827705022ea25e2c28118712ebe5b886e316e52e963ac81c6972b0b0c15690b2970b2b645c24b9398aa168456e47ef85da567c3f74b87803a2174a1d4b85a9e6311a5bec5810afe14242db445188a211347ea4b7ba192087c90049638886495c8028449244d110e221896296ef2ddc181830116e12dde5a4830518a52dd64ab8c4115b6537c623493b89da24ec91849938f56074c35a899296b31ad435d862b13412d3685d958d234d2cfe7c5822b24f12c3e62f835515bd23fe2c088ff0ef5233eacf88ce91a3234417a95d0961337fc11d4b07897a14fa581cf0116912bee070819c938327049928b4695f3314c3718c5482972cfc5be8b7502962c8257bc08f26492bce55a8b6506a62d1a465c01b0282232a572c7ab0e812b56346880c95a30d445b94aaf821a50b254ec10d28621e2c2ae42fd96722ca417e8b42952b31e460e8c7b1c2e2fea521ca4315e52a4e18b835e819b112c0664a8f8f3a500245ac79d161e22d2393c7970dc61c9a546c7590db9299eb028c450a9e30f22b8c5710b6517a62f48c1a93db27b47ab4a5995b23b02528c4bd0fa1293e93c9101249a34447c5456b8ad64fa42924a4395aa2bd470b8ad0948331ec60e87e315d528a657f8cbf0fc630aa50dcc9b15e61f8c611411180fe0952010c0210221141e9ba8507270e1a62064d4b5019127d6199825c93e70dac18e40618a9a154c03047b58f6a14924f8cad917d127be2db85690a4527b690790cd119a47b206fc0df0b5d032606485990b362c024f5c21d220d27162ce859f15d100663cd80190b99258e4e2934512c506460c881a48e571b8c2a9872b011527a60df855313cd19261a6864893cf0d44a6349e5a9520a5a4f1c9df1e0a084484649e18d422d9a4efc207043a086c78e49dd810210e24edcf8b043a44024c0c9811e4a081c78a47938f2643224ecc32f0aa9257e09d895e93af3d1c10e90bc93ab1c6c48a83b092bf068c3d4813912bd274e7ac83f31ea108561508cfb04163642104c2a113a608541048cea93a70a8467c820b1b1d274685e821f23950aae15082aa939f17dc24749cd8de251fa2ebc5d728bd272e20f8053023d272607b87dc938b489c9a28fec9387023c4df49c196ca168455a45d5834617524dfd0cd1eae089490749bd998e53ea4d9cdf713663eaa4ddc4411ffd26e62d08aec80231eac3e780110c261d02221c451088611347f3456b8a4a148c0b5856b0b6526de086861525d6047a038cb0900e115762ae90a90bf926d6388863682a316cc0a885ac936737dc5bb49b1ab822d224d7c8d30ec126b61b6819c93572af455782fd1565014e029810d07c123e647c89ab08120ff48d749ab9e860fec7a540d581aa037c29149a7810204fc21f43ed87da439487c83f51e1d26964d283fd080e453a4d2cf2b07f23cba4bfc97f28e90fb6afe840707da3c2a1f2c3e507da0fe486949a38c0e224a4d0c36f0bfa24541e08112933f2d1c17a8b2c933b004c0fd499ba8be4b4c70d422da20608b4789467583fa19d40fd4999966e2d5417e8b908f6b1ed429149978c4e1c5a4cac7351b2a10040b04993878223224c8c1c51cad263e48a93e4931b24b4968498b834e4ef24c4c0a91089261e3718aa0930b4bac09149838a6e06924c0c21d0422425a0edc1db0b6525fe973896092fb246c19f497b8c1e12ec37a497989fa421a4bbc079090125d631584b892e712ec25e852292e31e1c3bc874292df1d5c3ad88e681cb0394974496d8c5242a2169c36d034a06c4169496b8f1606a42a049678eae0cfa1f2d0db07ca43a24b2c8d30e7d258e2208ffc92c31d7499b495f8b721d7a193c8d3064d1bee30984c30df5257625d93328d371a6c378909092b74ebc38b4957988e25563718c448f671dd43d94953982a4e5a4a8c36b08be060c18a8122891f187c1ef4183891e060a4a7c05103f50bc63bf832f05e1253615584b8929724540d24949809a08024a3c0ad10b2047a49ed469095d242e49e890b2491250e95a841c9283038c012493f8d42097c06583710f56234c0d2493d9fca3fbc1fb8ed49277140c34c45078d32141c9ba491b8cfe0b4e3ab85fc83230b4c38885fc8187064406148a38e020be44514735aaf21cd4ac4910492170ffc48d4771892231221dec1bd12161dc41de493995322a5c5208e1714a124de05c95190f7a3f241578fa2926b107421084a7272d24c62cc93d8925f4b24496c1a703320492494c7592b51249e296811e9247037c9b149219f9a1c7c7e8491d8a0e141491944fd89fa13fc27c923a922b1c4c38785fc921f4c34487491384be032c35486a50de23a8a343c6870349243e24d8a8c920f1ccc39c81a4920b4b9c6d049019b2a05842018cde91fb1a0c2fe48fb817a) (ReplayFast.packedGroup 6 0x360268bc1df2505094619582511a2d23563b88a1e907f04046eb45398d7a14e2404c61f033a01ec0124627a87a02f441f45399322083c1188627255e20246538539142a287c35a86bb12f628843718d888c4f04cc940870f0c4e231a404c231041e26440998123007a1ad430686bb0d1a096c12c931f1756235404d80ef01ee202437b8c67253238d43c648d5932204cc2ff84d100ea23544f88d170ca218a46c24d95922a4a026c9ca2114223a2c50f4d8f89421e0a316c07b0c59345e1958d169b1b03642aa48d791ae363477083ff1da93636200840b1fdd36268e08fd3089e46c26c3d4e707be004c05793f1100936161dd82748a73329c10485391429360e05c8f64966329b461c827b176d2ca65988b2918362cda4e8c70713a11a2619986888ec31eac09987610aa925de03989769b03096c12c8e87263e09d26becf4b218235f47e880b91af238aa433c9f71442192450740838106219a6b8cd71224209848a34bd39422564c5104783ac0e2f4c4fd47318e621e0a568cad1169135f67a58047224535de03e819c92370f3448d81909ae719245934d71a35a473c7a491210c064be2266c4cd1b6d35be0d080569acb359497691ca9acf4c945084d659aca46bc2058f429acb0ffc2008f4a9aab135404f427584ea3552297c52f1c512c1e4b685fd11c62c1a2a2c5452559358e350863e9abb48348ee84ef2409094612885fc9ab32cf455b87e316e53556aec8a128e3b1c748ee477196a609ec592444388861dc26a8c9610b65353635088ea899313242914305860a2d1c1818b62984f309ca7345458a9e151454f4d49a3561a4c85e4d458c2a4baa6a1c8550245051e00a81468e6f146439b4d4194262d1c1438b609a7b010441546898d121d7a69acb5d1a690296052851c99f733ec67c4d3788163d7269ac5f7083931e60868e1b2152080250ecb6b0a8a2da24f1ca1d18f1277e20988428faf1f5c50f448f8c52123a4ebcf0b0a523c42182c301060a3112113d09d041d086e4eb821b044e275a107c9e313be083a694cb571a4f126c5094d0b922a0b4a4e8c70907bd08b6aea822d1f1a0fec7b1422d88120ff491a40bb8176284a111c9d1045a088c6854d1f9e260fdc8744d17a82217f2689c62b1d7517de0d285f70e2d051e009814700a1343e596841e924324847e942c38586466a685c2211f19245e9a386728e6f1cdc25d89169a0f05940284d058c2e14541d54d01a5ba4ad429d853d0c664d9a10dc21b1e2533f6314866c99f755d486582b9220921ce43990b899f342f48ce82c3239933de49d829c99b71e3497380d90a4122e645c847899a74e7c66d4b51ac523152587c34306a230b21c8c391161d241e6698c4706aa2b6a069c0d316a20abc16391428e731ce425d8906996351d4658497992f213f231ecc450c7a310a679c3471675334e1a8834f15e9297e62385891881258e61f8aec890b0b0cb1244438936121452f417f8886258c0bf8cd299e316e41ac4ceda2f2436a4eec13f13b933a61589174920f1d7c4834ce585861dbe154917a89cb13ec27291da8d2f1dbc34b446188c231541aa8adc88c30d3c23049bb889e26ea671d1d723b211147ea4ce1a5822e663d885b882ff114c5cc4175833e05fa0b5c17502d6067266ec13f0b012cb6aad8bb495f717849d8493b81ba2bea34ccb2d2b4a2d8a283c5070d32141449d4cb38e161cfa109ccdf043e084c7864b519966428a198ce490662097231dc63b16a1336e1ae818699b3294c50187e3154126b610f958c8aeb38bc2f98e4c81bf15d406f40e181c203744d682988d0b1a1421e4cb19b6e0d7a343ccb121f11a16342868699a73fa4225921c999b48ac34990fe99974c3454284911945287624d84991439332615682c32159331e3029512993b48a464e92589973352c9604cb7a9c60972658c6932449108e06c842285df1eb438582ee994b0dbc38585b88e271ce4389455da792157264fd00324aa112c9334c85abd632148d783e7236d32161f983ff234931ae2cf8af497cb32141ac463b8c8218ec6354b518c762d424a5c36f1295219e4338be4993b11248034941a90e1d4c2d9457f827e15fc0428940991f5874a564bfb97f63efc224913298b7093462d4c858bd6178c3364c838b36166457a4be5a5fa521ca9c44e989d249d20e6c06d03992f8e12e868306b12a9e5538c82962f09fc58b4aa9955209e41428a3695532aa413b8be495772aec5c7864916812a9e5538279050a28d2553cbe304ee2a9a641d1a91719137626e851c98ff22e423f4c7996de129450a4bcd84ee0a145e6463fa93621f231dc63f0c762d4a62dc1f50bf9202648a88ce874b2ed431a827c85830e9440484491f723f841608fa098b30b741e08636874b180c1d24809a1ee4614157907288d722a44048dcc874b11ac1d24c5198a2316486e844b1f55316622384491f6d31467d790d508a643d2389c7330b721bc2186c70f0e26231a177c30d05dd05fe0cb817e8ba711142e946d382661b4a3b0c7ab0ec107561fe81d495930fd4aa7467b808e19ea325c22b0c951d9e3cd876691eb04cc47a48f3826623ca48ec6eb1591237e00e88de8a5b070429644438906110a27fc4ff12391a6e34e869a80bb128402e48f18cfe0d6244ec409113923aea7688f090c7178c47543298b520ca2414c13310c5)) (q (ReplayFast.packedGroup 6 0xa141408c42959f4eac96986f318c609aa487c90f1995141e37985ed04f90ce61c885e90672141a4b1c1e70469251e0eb82a0880b1084238841c814b0294179825d19c2251c187831b046a101437b93db275607a49648963294a2d742578c89252a2b3c93549638f021e1c37b933b06be0cfc973933f03262d74644896299c30294021825d19fe251c187831b046a33846838a0b27b64cec9d592c90f020cfc1af81c1163616ac4288da49a0f27e4973852299c3108420e887b1d6d0cd619a8420934f4b2409340a5928e0c3c11a8405128e08d412e8cff014a0c6c187811903d214b44d3835e848702448ac9019048648ea4d3c6f71bc221ec2db92b1084225846449295011e49ba4a3c947024d13760eb81fb054213724a3d3ab122621ec21049139a8212c494a94e48aff30d40c144dd9a0e4bca052c0f101f203dc052825d06be11bc5058421083a12bc11983cb08d2213442c446f922607ce33c92c8814b02941878141080a08d20a0c0f101f203dc08d8371275602a433c81e9259206ac12e88590cfa269c426835e814b1ec407880f70232046c18e836f04ba0d7c0a081f314920bc407c80f71bc2364c9998421083a12bc234846f1b8e08cc1e383cb0afe02920f9c31d06de0b7417289610bae378467085b309b9050607880f9015219e40f9871b02822162356d33f0f1635f203ec07d2a8502a61358199034e02a44a344059d6e107450543358d5a1072116c22d080a0cd41ff840b1ec10cd6202922908023e0a16fc2df05c20cd43d4819c9a8f351c42c4d4f8e264cca690cd212be62bd2690c35506923092488c36b06da17a210ac2151b211b866808910806b369c37090cf211e43147838dbf1a4200d2370cd4f0dc236ba56ccf69081248f2569c407077517a65698ad90bd137965da81fb16ce01342404a2785fa241c513451fa5564b9c28f4de386aa2d52519d2b514664e5a6e8c0431b49373648684809b8f0f2c07880f710b203e43f681430b65371642c81430355335e3d0879b0f4a335a486c0ab12191ab62dc86ad034915c66da85b30ae227bc08d819c9b83013423f4dbd95ba0d246084db3ab1a489269dcd3b252e31da6d8d2712456100c7c2445188a20e826d7d2a12b1a1fd48f091252bb63d3a672c48516262bca4dfd58d137e56346724da79f5256347ea4963987a258c6454da59056047a61ccc3918ee0a1c5364c0998120c726d1d58d18a126d61e989b49b3b135c0a9840107fe34622add22b1f0a43fc2ad92649b37461c2248fc8868b0d147f14af395e645aa203c60d19f9101620383f9080a3d9a6cbd20b21963d5446691ea82e305c40b3819c9b27570c5094983a6f615a44c184d89b23135cac68d9099c726ccac68ce29b1313ec72c47ed879611c423487ec9b0b13ec2718eae9af3488c2228fee99ef187408e4c4b8ade067227bca3909ee158a609c72d189528e66c28d78937f43148b482b123c52666a3d92b10db252ba19ac19d066a33da370c6e10c12181491e484781920e82228c84708a2114c8ec44d9897a13623b7cf5723be100c90743a1937e4334ac691de872f0e5c1d044e99826317c1a18c30872f0e5c2748501133113a61cb84e9246d13de51c84f509ee1dbc8704d859b0a13d427b91e29b0b483428091dc9b034d9496e831c9afb043429f8d718eee35c236dc1d7256a0a842a087770ab90ce625f86db06710e86b1983a12476138c93b4d79a412484427d91de86730ce419b86d728ed32b691c901708924982625ccad18960a1c53f4d718efe1e1c0c84d65a73207ea664c185026e2172560d2b10536041c08f406180c22b3a2b1cac10ac500d63708034895312a41ac4b958a462d3e973869695e73324af14ac1972a44241549192947328e415690b094734644154910493f71dfc3c3878b0321270634093ce81c3038414d49ab9f6a436c22490f2933313ac91644858f26121487f82c52051248607b92f491ab042c2c2416b82d616da29cc5e10bd617b4589898e80ef14e403b813315a91d0e90b8ac124360fdc91e453980ee1eac099864f0d6a1a3446388ef0a721d0a1cdc39b175514e6a7f84ba86eb1d642c040778a7208e44c8837500ee264429c8239024603bc07a80f711aa1bdc51c8d4d175628646338fd323623d3486191d30736348a46ac077024603dc4c8853904721abc0bc817726be096498f86f7175635c450c85a32b32364a423cfd51fb211347ef47d7837a27ea186cab30126284203bc5390472264418692af00ee14e46b2430d82660c34940407780ee264429c823906eb04cc1ba4077908e1adc35f87d70a7208e44c8807729fe24b496888d512ba24844cc95f517a526666be94d90e3e35e46918f4c908f1f5c29c8239132201dc3e79281108e10844d448478472329c2108a128faf14e411c899102664d7c1bac68d0d1e365495742fd95e627020acc4a1142901de29c8a3900ee021c099899104721a3434788471b2a26644d5812305f603a426885a90fae06d43cd849b27ba05649e882fd025e0dd45a7484784b24c7c12d85390472264451c80770d5e2eac6b8812309a2211c4f893cb011d35c68e791ad1e92100c6b84b4fa7962d3a03bc1231b021adc35f825b0bfe01dc0ef94ff0b6e16cc28c84bf0aaa4a626c0c539024608e44c88a3904b617fc03b80750f660cf44f888970842) (q (ReplayFast.packedGroup 6 0x288a4eac22f0bbd051e0a381fe932f2aa45938b8f04fe2882424d28b0dc624422adca0d141e385c510401d803a156c42489970636156c00e860d07c63314348499787c62b4a4a1cdb115b20fec1fe8f94923b275418e491194aa56ea3bdd3ab0ef522b612488ac91c7315c05680b107b521ee2f4948c909304c400e477b959e4b4c2f0938e85130a247c6455b803a0f8c259822c89330dac09342438ba23bb43e240d799d2156a052c371024d01c64719430803b029400e884917ca08bc121401d81ae01c412d801d013602743f28db504b202941ac867f295e378465c8a27003a12642578717921e339206bc0a501ae0dac38b40d780e2096c05280d70e760c6c254821589ae24440a98d890429035e052807104b2096c1ac8de103be19ac152830f0536035c2f48b7b0d2d1c5e18a84a880e301c41b580a50e2e12a23afccd90a922ca2394c76910cd1c5e18a80708cef030405e8ecd0d263b522b5cf85042244ea26dc211040e3c3a1e7cde1132e33c2038c0a500e20f2e0938371095101c605280710e764c8a038c0a5045e01c4333824382660d644318a0a80e304cc33b8257014a08bc30683591c0237846dd886300e207046e8816501de05ec3bd80f709b60e5c655407186b2331433f860d1b7637843d88133045e0d7c1b68cf1061e232c4cb810d00e215ac9588859067e0f3c6b740718b6e0f2c9e58e0500e245641218261227d0f2e2db83cb0e5919de5f180a489df3e3c2778f868b63135cac68320893336443f285b0880b095c43d43cba516153c655437994920b7478c415f878e319c1bc81b5079619cc46087e7003e057c0498b3c879706d45b98b3717222d145c180930ced0f1e5588abc86f3288449c8a0d13ee247450740a9aa96170413489e4814b02949859294814b029418a831909320d7405484d509665392054c0a5062a0c2c0548943149102a6052831506160c6424c8cff06ba0de41bd835704ae0dac179841d256a02a4210841d1c02378447684af078e10141e581830e2e34d406a85b90ebe37143da40a999ae2aec4338729015209fc5564c13ab622d92594ca0715561f8c52b47298e522e445c08c1b16851ca60de85cf111222bc63387290e022ca25d3cb910a9e15245c1946117112e564fb9383143d2d7633c826a85670acc7b286931e2928e60f4802492832e442d08abc89ab2d945b193831569126600e80a506d613541858de111da1264259894125622bca4a0c4990966121224ccd3b09324a4a491cacf1769135600e80a506d6378447684d5038a0c2c560875312811356052830b1bc20a649d087750eee00741b588ed038a107421084af08d211c41e5945d09aa248c07b8a389247378400e8923292616b45ae809b10ba1a5a5aec01d19922c6a26ac0a527421dd400e836b11da07141858b5d174e2e5408c84d510b12e9e052836b061607149d0877516ba00744768b95003a21640d5807f04b92d766f08299003a23b449185b70af201c42b14b33a58609724a0d487128213da556cb191ae62ab258bcb1716650ace05c8fb7202e26b47f642ad855a0b14159916c855b410c156905a96970acc8b74a3981aa2d2a4d5d00501723e024c1c09d1231139655e8093143d10be272842e927b12f44c1491383ae0a8408c803d144e3552459c9ab2b1a45e2228c22b043e3c221a2cef901723e7a19ac34523c506160c2935902210a0e6a08b5d14ee0a0c52d40e3a7564bf494640a581c6282c07180a5066a12cc4898313191d0cd618d80a484cf30f4643828714e1029619a80a5049609241b880e30d06095c0e88e012582353c781826704ca114418e949b05ca3142228cc61191248347ad9213045622ca19ac0a5046a079c0f4820504960924071868304b2095c25992c1066a137c125824903a22a5463088591d52338a19ac4b318262a546308a3908a1038e07187870ef21e043c7833508423aac071c0e308410b8e11a83111d6d038e05280e31ba61072071c0e305c6049a2bfc57f06390b8e49e841d01c64ad417182e5014a09949cc8ba704960dc434181d125820c4c628c7b1034a21642b88524974f24f4052824b083a038c9899399014a1a0c12c82572582304c5d344f7811e158a071c235083a4d2c0528235273213dc0eb82a104b2095c0e8824b04ca0c6c3d8895d10b2010c292933b28761f9443e857101c513de18d80a5046a10749cc934b0f62075c150820504b2095c124824b03ce170437b84af078e13dc609d4bf170e16da4dfd469024d13de27b8c13137e3144657854919512e9e27b83868fb3026c04e8d90814b02943ec809d0136096c00e8ba7046a29246a08421083a12bc1e58d918382217448c4ba7814a2e9c3ec4d4f949235025d3c25b003a289e0eb82a1013a026c0e0891901de09ca3ecc2f3014a096c3ec82351492353c5d38a269a9f1f646c848ed9bc238046a78cb88fb3029447689071c02096c08087d904060c3c0ff48ed9c02108420e939911da369e1d2827d2b0d364e12985fe9b2308d4210887b90f6049a683c46d25ba3ada670c2dd0d2d220e024888297274d2c11a4b7b83be4a0c2ff811b0232137c10a84d48fb3097c9d584af121e33d45bd90c922923d4c90091f3005a18143ec49c5938a2e4a665c235061e207a631c91518111f5e0df87d6947f11ec23c80af147d141e1d2850696bb) (ReplayFast.packedGroup 6 0x26be036806f22a923369238f8121f62334936465b8cb626ba3b9c2c30ee526d6a5382be90031dd44ec464b8812192a1e6c71107991a9e35389b4899b16ac26641d383a6200247ec1d111f923de1b688f691ff1d6447f49af8f5626ba462c1d311891b1e01e86c68e570c0c39543e587ca3bc25f1cbe917b927663c089d897c30ccc98b441b8cb2106c31a823486ff0dfcaae837c97b7360c7f640fb81f603cc0124b99818202f476f49df826621fc4ef4acf845e10824fdc9c11aee4fc242bc30f2785159634b8565057d12be0ba93a6822717b438781128387215c964405780ae12bc00e8045079e070c9b8813313f60274a268a518fca36d24fdc1c302ea36d4669490f8cf2049a257c0571bc212ba139c1d7054209ca257c1c102664a6415f8b1301b24ac407a81390e362434257890f053921ce861869323610b1686682bd24210afe1628b9910e60afc811487385720adc81842c590e62f8486182c520411c5e12588c285871ddc4fd429d8586583c15c82bd2191015e6f0829d003a1854a9586912c0219fc341825d03be00fc04f805700ea01cc402833d0e2d0a76a6e829c89e7557c2799620853b011414e81228e4708a49bc820e8587583c16190ba89e71c8c3929270853b13cc09384f3008a4a6406c8de114a2364c14e46ffa17e467a279c6ff008a0dbc94c823b04620b9c32f84f28dff2b3c022812301f224b4099823b0462197c32c8be31d6e080c009810104ba1a0c37f928b148a2f6c17c854919f12f8e32f8bc19bc220a25ccc2bb056a0af482f4acf808a048c68b8045159d181e91990111f1649ec88086071a4528e61258a38959f2f8c11d4a519bc2294412e8b130492049a528c0452531288e7f990171f6e233476f493d8a1a24f24d3cdbb105522ae9dd8122907b079c1184763a0ea11147d146e192760a5a29dcc351c3620f42eb42cd859a1d8cac5902c88df105411a43cf803a1854a3780f7003a1854a3780451d86062c020836b11560dec1ab952b2c021a447008de1079e4eb42dc831501e219ac37080571492278c047846e879b0f3429d48ab803a0114020836b1156027c03a8073035d1e4654489ff0b2a2a0a2eac5ed0baa29421e7c29906de0b842dc42cda0b61e448654045879e288c4d38257003a011430a960105992ae65448c55050e32f2171c66705c5222e445835e934f007430a86910d06269c022825d289a14841e78045159e0c445a749a7803a185434886830cfe3784700952b079e011412e944d007e142455c94af134e2b3e00e86150d221a0c6f080450266049c4318ce10de5269e18889a6957304cc0808acf0b65218e3488e011bc2218c92f88f48faf47f4900871f2405121616e82950de50f3e1e7831d02160dbc2428257008a007430a933b023e0704348835f09e60b84a23448595720f3c022801d0c2a1214acd93db04e2049a242c3cf0fae2ae40228a4913c612123ebcab9079e1f5a55cc3cf008a338418e4a3fa4de1c7c93649bf957a152455c47dba56a4a346f247b19b1e241a1e7c7db003a185434883cf198a08d21e7c7db137e095c00e8615008a1a4418794ab046a53ec51f87b1079d28fe99d94a51b420d7c9739446937f007430a86910d0637841878045267650444d3c2990d2d22ae00e88438c2a32da40cd3b904691f6e00e87db0c2a0ebc004830f008a38046f0820327b620a223dc22f061e11f45c9847a8fb708bc3ed481588fa2ed451f447b88f211ec02693fa8fb701149ed801d0c2a54acb008e011bc223d45c98843083d0ab6156920c8a0f097404f81df254a0a72279cb990d2111be9379189056243ea166d3db259107e6841927b09e649ca022c2cd01ee011202bc133081e3734257404580ae01141e54057859a0114aa9801d0a22360407881190236010476181330c2a35540fc8313181a54ac3488e011bc215e4341829b08de09740fe835f288e232c0d088590a0e015a0fcc01d00820b3402280f1063a07e416e87da8a0f04cc093850704962f0440447db8c2a580447581268faf26fc25741f9803a010430a83af02320b3408d8511008a04cc0fc85bd1836218c09345bd883e01546878bb50b7a21620fcc01d008218541d782cd008a04cc20781f91812306c3c38681095e08cc24041f9803a010430a8045059a03c4b0086911c021a0c41c89a6827f1f442bd81f9027d0b363ee801c839b33545e94045808a08bc00e8041257e185417983af0766062c333841101ee36840e642cb846611fa0e6c63902660d6445c886325162f6c74c81b90fad05065fa8f8e817f07a443e40b5a5a611f46834045803a010430a83b309be0ebc1f1818b01d204cc1798c570682096c12b811b01e20c6c187823503ae0a84a958e011bc258040a0829b18c624445c984b92516212452280451b4204a41b3870117b60414a68881b1032207440a88a711560b2c16686730e4e02d47678f7d1f123cc401981cc816b17e405a80bf0fb5318e43e820298af007430a86910d0608d4489c11b0266244c12e48b9826637846dd88b9121d084e39a821312d1314618e93330e1e302260dcc6306392e0e1b794f896f7378414d4b3785c20cbc0d24ad981060972569c36d052d2b3e09f83749577092c5ae4ab19b6643e2556c37b0f612aa61a78de294ab1dec75b4a37998a0d62511c31b024d279651b8a251c2e)))) (q (q (ReplayFast.packedGroup 6 0x40412c807b00421a343478265026617fc03a8073277a037c32886bb0d6a4f5c128813f0236247209fc9a11369037e06f8b83035d037ea7f82150a22145c6be80de80ff015c053807b00421a343478265026601fc09194fb063a245409f86510d761ad446383c1097a076c29041478d7e252a09fc07b04ca01fc091831d05e64cec02b80a700421a34347813304ba04fc20f842128c20ea40738a49039a26fc2708aa90c4d039e5198bb526261a7c073413f80f6099403f8123063a042c09980570d1e1a34027c91529f6008435f86b71296013c09f40e78c7e039c62d413fa7b653ec09185712b7101fe053807b0042015c346868f04ca04cc07c80f104ba07c418e811b02320dbc48a8d6300fe04fc32886bb0d6a071c46382d30eb20f040a38c1a827f04fc20f407f863a0dbc12e8809176a01fc1988c1a827f015c346807b04ca0c74347802101f203c46b1853b026624541b781190236029c35f86b7094e4b0c15685110a2e103c62c8c1b027e13da156c36f083a24d41d8880883e301ec02b80a700421a343478265026653fc10a85110a2e35f406f86510d761ad446383c12531037e11482b519f626fc4a08aa90e41029e053809b013a00840998a50814f50ac010407b8042015c09984cf00f6029c12c80df0752199411a809f00e64ef40ef81012512080c2f6856481bf199445c40a780f6133c02b86650042099406f9289267607c43d980a70a124b9c19d85e90c4e13cc15685bf20ba2d2c90840a780ae19940f8841f00f6048c06f80210a4216cc0538dd91725029e010807b0a42160c02b868f02661a3433281f1083e518409182f327b653ec94480df04ca17a43138339014e0a5c49d81b3079213642a48a0314c62a845408987074d13662f48a590b9229aa1e4ca47153e29a455594f114ad029e1da80570cca1ecc3e7868f04ca04cc45086dd055a1b0446388290f2a0f24221808913ca15240df8a8b014e2a0219cc7d7165107c603d81f125122d3a139c59f138a152446e8b1083e3037c02b802100f614842d984a70d6e1afca7d928904ba4b0c9f685c10d2d037e03d802102ea36d203dc021099e0ea402b866500f607c412c8273013e01cc20f80df047507c626780210a2e015c03d86650f6614441d48265026607c4078841f06721e0c30d84d889e747fc3eb943e89b34cd4279857d0c8a47fc7ab864b241d07c607b802080f7133c02b866500f6096440c8913047501ee02b80210cca133c25380f70d6e1afc28b85110d1e04cc03d836d28ea21440f8830f19b613da0f8d335125a08e4128884d03e2216203dc02101e2015c33284cf07521a34099807a80fb10ec00989dd00fa10dc0d587850af911bea44859f162901ee237825d0476075c51c82a11c92044403d81ae899f015c332842100ae1994010868d0d1e04cc253841d28c24e5c11a44858ade01f40d74273846a03ce079827286730ccc31385e928ea023a0edc5b303b62a32073c4cf01cd0cce5cc89aa806b16742c38aa48043015c346868f04ca04cc010940d006a51343ee83b30dfe002c18e8b2b122a0ccc19c8651038e231c36c86968673107c34b82cd262629242bf43338266015c347868d0042503413280350dfe0c7448a83b3289a002c59587dd0d7e1adc35e804f881e316434b40358042015c1328133009e53ec01a84210ca21aec35a88c707821a5a01ac26500ae008402793db267604cc347868d042a0f8c35f86b70d7a129c9d0841d063a0b3c38d894b038216dc01a82590672414c42340358b6e097434b8be10069013e099868f0d1a085408d811928360c741b78915009e108420c86510d761ad458381c7118e1d6426c83c113f62cb460d404f82661a3c34682150236506c18e891506de046435f86b70d7a129c4a5841d0dae3304604891d076236340278333090a16ec12e46d789b21b5c9b788c6806b33041cb8a49072200d210ad4ff00ee085421084190ca21aec35a92b5057f23144c7421580ee1afc35b86bd094e107449a92b51236254a059c0ef04e5008602b868f0cca0084210841f0fba0ecc37f928927b62e4c00686a127c60a5c34b402180ae1a3c35f86b7057e0c3c01087dd076653ec006878d0d2d00860998057057e199420e80b327b6008412c80dfa77a2e4a010c68d0d1e199420e8235008624d430d82c3004102ce02b86b7094e0afc35f868d0d1e046c3db8d1725e619941f18133046a097410a893501660b0c99f80df10e11ede02b866502661edc45cca2704691ede07a80ef0266015c15f8665083a186e11a825d14722e4a15fc6650475015e02b826582660c9c3db86670c36276430686551bc223f4b008265057e104445c8c348c370dac254861a986b011414e42bf84ba007430d82bf007a30d407981de986b07cc09349d98f6e105400e860d108737846dd892d13bd1ede3a28d75008909960998265064f1a3c346832684cb099400e944d1085176636b88c684cb048c13281331376186c4ec87450bb2183432a8de10fba36ec47e825d1a2e4f4c9b58397070d099609989bb0f6d02ce13280b293771a3c346866111a62b923dbc1230e8a18346f08e0111fa1edc12e46ff8fba048a162c9bb1af10ae646987470caa026215ac6ff058a0ae415a910889e71c842798783093611825fac3c918fd2fa682e90cd055e45ba4ecc6670e89) (ReplayFast.packedGroup 6 0x714185831906d600745f98de11c020f3c4ad85b880f7008412b81330d1e1a3403d807f1076047a095c5491501047e05387ab0632236c99d933d06bd029e37b8afb1736107ca3083a518a20714a0180898d3e272a03fc02100f61a3434782f304b6095c1a081330d7e1adc25381f106320c4c399835f25de0db416988510df6137c9b7808f0b661c6424180a700fe022442a80cfa7b64ef2053c48307c61094524840f04a2359a044c08f0b662ed46b28a23009e1ffc5d580a715ee0c3203dc133064e033c18e810b0042096c03d87b30f9e0bcc210812b0112046c0c587dd267e32c42de808f14920ccc27081cc811304ac0998327019e0c74010835f04ae096c347868d00f61ecc179834126764f6c19f93bd05ba0a5429d8a49118e2fd40e68a17023e0222095c133064e01ec010825704b61a3c210841f019e0c74085835f0f9e0bcc1a085831d8616cc09593db12c20e9414a8a49118e2fd40e68a1700e9047e08f8baa819f04cc193807b0d1e00841ab830b2806033c210947b03162282067c133064e01eca01869d0d3e07144e54089819e022465040cf947e285c566871f220e081c89e407b8d6e1afc241868d0d1e0bcc010825b04ae0d04099807b06be0c74085891512960b4c97782f1065e4dbc99685b3011e0e940af807f009e062c03a80a7814e033c15a89eb1f21057e179808f0b66120c78c8161077202e46b3411f84e611ba03dc6b70d7e120c346868f0d5e008412d825702660dac1ab830b0b82047c0af840f0fba01047618a9d01e207cc03d8d59078e167c1dc84e50126156a03dc07b0ebe029c13b82b3179e15245e442b388de16742a48bde80f72cfc03d82b30b42167c544415f823e03a401086bf0d6e0dac1ab830b0b82129c241868d0d1e0bcc12d834107c604cc20e92b5149235641e3859f02be137ca30833d0c0e1214459433d826613845d380932a81047e01086bf0d6e0dac1ab830b0b820714346868f04b6095c099833d081e3b2c9ed811f153a4ef408481fb1492337c39a81611a3624dc270433d8616008435f86b706d60d5c2e081c504b6095c099804327b610746d293af256a5094524852512a21cd219cc73b27650cc6022836b09510b0642a83ce856b087c11589d6856727fc2ce8a08855b28445478a2084cb3e1405c9008829723ec695407b84ee01ea02bc2ab0405008601080570296099499182898cce08ea132c26500ae00841568cb901ee03e414442ad8296048a144c6130266378470086912646218c47e8ca50a0e4e42132c0570296537409341b3882a08ea0a5c057004204cc00e8cb90ffe54ac30985150a36380447687d106d6068c0cd836d18d2052a02bc1b30042015c6a141b380ae0084099807703ae0a8403f88c70d961b3426181c7084101fe32886350839015e03f831b00ad062633289350469015e010805710aa01fc332813308424ccc36686cb0dee146457d86130d7e1adc26182d30f520dac97f80f7029717a40478e5080af01fc18d80570dee008202bc07f0266052c02b869b1801015e03f866502961f3c01093330d9e4cfc099868d00fe19940a587b300424ccc0c485150d9e0ea402b823515f6107c02a93971b4e4bf423d41898cca10820a5c07f00421afc35b831b29f6257209fc27b179501fe34680210c2604cc03f862110aa053c0d986f71ab638e40c487ab0d9a108449f86b70df6129c3b2873d05a61ea40a984d7027e075c1ba85ad149228740a5859709c63a9a0d9c13300421a3403f814f10aa188421081f10de203dc1e688550842120c28c84df07c604cca068313126a107452492ab07a2351c0d942518566368c5ed41f184a24cca03fc68d004204cc0a7807f03e21bdc71c87ab01ce1b0434f81c1139507c609980210d1a053c03f941d03e21ccc3d586ef0d36257c0e0943b26e2260a0f8c61315f62e6c60d8f031b69053e309873b276e1aec35a86cd03e225ea03fc07f00421bdc3d5868d0266184c0c48c3701ce1b0420f84210766002499f94ce81cf53ec37d407f89be0bcc34686af0042184c1f1813301ce1c6439987ab0de21bbc34d861911b6120c253813f06320c4c99d93db29f64dbc0d2814f0c6e2924207807f0a3e06cca438337011e09641d08ecb08c21e0c1608bda836717a46ac81df074101fe3a585830b661d742f4807e829f1eac099869b0e6606943a587190dbe4ad449a850f0a2a15ec39c808f27c627b40fd894f0f0604040d98019014e0d14511814f157d039e34680210c2604cc9998afb17361b3c3658251083e10841d4940d26764cfc60d831d00aa039c6d342518d9a184c35f86b7098607c64a589f283bf16742cf8abe80ff2b2c9ec932516a901ee03d807f05020a2478940df89c22f4a027c04f01bd04fe9828b32819f033c51740df806a293a053d56300ff087411580b91f7101ee8098edd044a3ed203ad3251131015e2be87f10af20204721843a806b00d4213402180ae5034010404f9f1602e48084021814e01ec02b868d0d1e0994099807f04b204040ef802102464ceca7d93db277a013c32886bb0d6a4f5c12885551835013e02b868d00fe096401093db277a01ec347812304ca0c7429d933b014e013c3d9841f08420cf41d28cef0bd229249f58a170f25013e02b868d004201ec347812304ca0c740858133009d0086053805700fe)) (q (ReplayFast.packedGroup 6 0x10ea042d3bd129209b2029d0171dbe08947db40318d024b0c21b95430eba232a010c03100420a2402940218062014c18b81330042021406880d3008a096c65c809510aa066c1b680891525034e333931b05c6107a068c053010a00c418d81b2812b04cc4768044810b014c04280310cce007411d408580a600c409988e9063635aa03fc2c51939014e02980952645014e010803100fe014c04a952b04b6095c0998123266a24b406b8231047601040428659118605bc020861506be25f406c81d303da2dea029c07f01a2025401882050042096c12b83e3026624b411d84190836183402980d30cee035c06f887318da20f4a9240df8266212470292c904fa1a943b940d781be08c2069c687199a034c15e90d71e52268c78740538462106402a823b0c1a106ca7f892d266a048cb008dbb02fe2014042805310b205aa069c873169a13ec8d340d1812a034406980d681bf075c1509335125a4f840e292fb04761de4964897481af3784018892d0476043c4ef40d385820072068c12300ff025400e8bf3054a01fa04ac0310cca025411d40cf9aa20d7a04ac0310cca008412b8095046a034420f8acf17261f7406740d18062199411a81d705421a3434781330d7e1adc068936f1afa17640c840d18d6e1afc25380310cca008411a81d705420c3c04a86f70d1e081412d83e3272e06243ee83b3001a1e3439a8ecb0a8a337c68d81612a9e02e43df87bd0fee1eea04ac0310cca1a34347802104ae04cc11a8095083e2e4c31a946104f90256099802100621a3c34680d30cca08d40eb82a1061e0bcc357825b04ae0f8c24184a70d7e1adc4ae80d106b6103c54e80d70b66023c21b8cdb046a075c150895d040a037c1dc89af0129037e1dc80b901bd02561dc80df0052000404a86c881bf3c547c982b11e79025601480010f921f4c40880952c160a3206bc75d028a0aac47b40d38cca1074a30818881a3199411a81d705420c3c18a835f01ee36d458d93db021216ac9de8ccb01874cc4101404f857e3652018c04f01861954330860d0062378423b892d11ea049a061c03129fe24b499a81230186013c306802104b6095c1a081330cd61a3432886bb0d6a26449de85fd042a26841e080d30dfe3b0c9578967124a0342069c6b50d761834104820f0782344c5ac891513160bb2061c04f0d7a18340188842814b030c735404f81a6013c018802104b6095c09980a502464cd44968745208a1884964936501ae107c210952b0082146c04288051c72230c1f0816f25e5035e091874526824cd442a841d176a37c4955833f06be070407780f501ee04943f68e3900a502960698031004208a4027825b04ae04cc06b812308420104761952b105604940b7835f2796278c04783330149035e0278021080a034e0188021009e096c12b8133038a034c0918125084254ac69e40d3806208a4010835d00620d041ab848308ee0714983807d26061e5409192fb01d20f1c6ac8e6b012604b49e88b4481a3329c4fb8a21141e285450881b70b521d4415640a784ee2eca027c04f0d1a1a3c01881330246272410a407589e2358a027c031004208a402787cf1ad61ecc4c8868d0d1e096c12b813302464cd44968215083e1f74761818b0afa4ef45da9461011e365419992af01bd013e010803113220d7c1b6868d0d1e04cc03a804e814b2e5451040758d6e1afc37d82b912b9013e01880210452120c4c8835f06da1a34347825b04ae0d0409989bb024624b410a8ec303164ef420794751afa023c02784e1113201d4181877080fb13844334067a91211bc65f40318042019c018835d07960084018835d00ce183412b81330d1a194435e86610d761ad4463831d06de042c48a83c1097a4cfc60483a5274e03dc3ee84188063019c018807b86720cc2018c06702661a340a7813300ce194446386b50d76198435e868d0c1a008412d8257014a03441b58357061600c41e08d7d1a2601ec03e85b7030603244c0407d81d2198435e802104b60f8c06980f90236008407481330ca2231c35a86bb0cc21af4346860d04b6104476182cb00fa17540478333014d034e26f851d0b06029c47d8f2901a6563406b40d389b615ac1589112814f1d7c0538a071556291c52b81b92bd9029e3d085490b8a294c50182411541029633086510266029c06883570616344c05240d186be342c18e40a789be1b0c32881331d9653ec99d93db078225cc25e897d08220ea41af83bf06160714689891900f601ac69580d302c2346c50b81cb0422087484980d1211502962db813329f64cec03d84bd1afa060c4c0808f0eaa15f203dccd50e51019e010825b026601ec1ae8067003a011442a81c11972022628a88ed03460602033c02100f6096c099868f0d1a0294044817b1076215408c80f7094e07c403386fb1ab6054c26b89bd0dd2525450e88511d1d0226052868d0d1e008403d81c104ae04cc07380a71c721bdc3d580890d81029e05387ab0dde236a073c0a50d1a008403d835b04b604cc35f86b703e2039c39986ef12be4f342d594fb0e71029603d811f014a03dc24f411f82661a3c346802100f60d74193831d122a0dbc1ad86bf0d6e069405280f71b1a1b5c3ee86ad126a306a052c133004201ec1ae8327063a042c9d3407b80f6047c099932311da0c64052411f80f601fe010804506f6) (q (ReplayFast.packedGroup 6 0x19c2000d0b70002445402f918b00564654106861d1e8200b42048037998e2a6a015c02b006e460a015c001222a3d0402390b7041600b4015805f23160fc4025917b2322079403187c5258a15640c5918c83cb3d0402f80c12315012e7a0805f2316000488a8047216e082c305811c806f000488a8f41008e42dc105802b00be462c025917b0c160ff401b80c11d2900de02f918b089a1104227841e80573d0401b84df208e00ac8c381e522f618441d9800b001a464427c84e7232615d48c641e58002445402390b70416411c02f918b07fa552428181e52326113c2b3950d1f9100ae0009115008e42dc105805f231600ac8bd83fd0882079630581e48057000488a8047216e082c01b84df208e017c8c593770d460f8c8c184b70056212a01bc05f2316000488a90b7006e45ec305867b1e8100de01b804b8096461c20886110002445485b820700be462c96a83af1f9200242e9845b0989012e70e81330b8500de85b9047006e017c8c58001222a460c311804b040e3d0406083f10746018a08ec0c1084d017e000911500be0474130825922850476000911507ee1af485b811d22f60d843fa92bd040e091c8c18413080e007411843f7a16e000488a811d22f646547a0828d8c3a0d843fb889b0fea4af430582070806214c3a4814c823b017c0009115216e081c9dc8ae3232a3d041f1840f0c0a187401680472306053408e817384fe00e202fc001222a42dc7e4817322f63d0405c805e82e746440b98fc9216e182c6cd828d232a0ffc6918f40851b1a048774173a3223f240b98001222a42dc146917b1e82017e023805f2a1635148ca83e30bf1017e00091151e82011c85b82070732017c2e883a38d2e1f1495e8d2f04ae450a146c001222a42dc10393f51e8105ce05c8f40800300048ca81730d62462c3578243804212ca0b9c243216e00048ca821f0c0a0a348bd803b1a7e1fec4208173231602f41fd8fc9135a0e8c22684412326461c6af86811b9e55220b9c001232a42dc302821f051a45ec69f87f7113657bc8c180550c6a1fec4208243039e38747a080b9071221ac7e484df00424b4c1ef917108e2461c22391930b6e027404d817287372ed415dc2590ef50a361218001232a42dc1468f41017200e47e49183081e2b8a146c243231603047a042439e8200048ca8421216e00048ca821f15cd00060108f4100023f2485b821d051a204c121917b0c2202e413992eb0012411c15d9167045e27549eb86af04be0a2a146c0011f923d0405c90b7043a1f2c146918300924d4c1fa9190851b1f54121917b00023f247a090b7043a073c70e841125a6116c146918b0ba6170c8c3428d80aa18ac121917b08220f7c96980011f923d0405c90b71c3a1aac77a8471230e1f0c22586bd1c7e23c48c987090c9a449c0d2828d0da5090e0008fc91e8202e485b821d0c1634fc3fd87cb0faa210412183f7231610f48c18055073510f602483eb26a50fde1fe955484873f2485b91871b361f0a000c25b0d2e3d04121917b0002462c35e90b7043a45ec69f87fb0f9600b41fb841323062b248c843f78c1a275494c4001a16e087469f87fb0f9603041fe8000848742dc10e802d27722b8c0c5918b07c610448c8918d0182460c29480491c56090c03142258042281201cc605044a1f7c1fb8038886f181401c9406884f0fc471544218816464220fcfc92326357c8c3441ba5ca4caa202c4051f2a3ba47b44405880a1004201927c880b48f4205923687c30d541a88ab2826b03bc09a43d3894229fa1d2d2eb07490f469c08076879f00cc6ed8e74879b251c11a42df85be03821e5cb85264a58321e4d4690e0607b21dfc06110b24f6a1dcc061021a25b49c243b1a8d2442a1d4c11902e90e9696a8b1a87430084236439b8c52104c43a407984b201e4a8684bf196a0364a868d5f09a2058ca42407980f200f40bb809e868b11e423f81a713f50cf6332866300c10ce675b8dc104050cc663b8a6d092631c2162c2c504e90ca656289ff04f62b72193c3d30a810ab6953840105590bc62d5933085c71f345dd42c587362862161cb5716762ad4509832916c90b0657a827d15d50afe9468481034206640d38dab12990ae6071899d08790ad6353875885670f4c3b942ad87ce3dca152c2e503f903360668f64851b1ddcab24289834a0b9440f427d8b52164457742738c220eba128d5311561090630a801c842b358496b90428423483c904840b1ead08261e08689034906ae0b281aa83e321749ed41ed89b63c820ecc0db0d8907367e58dc883372ddc581418f995a57a40c74081890202040cd87a883972ed466841b3839e015401241a38c2e4f7a0cdc577087906261618542830708b46eb83ba83033cbc4548f7882d7135c0a984012a3d057e64283e9057a1d0a0a0c141030206241fa8182828305040af816b2205057e0af82b11e760fdc8bf4189aa5a3e520c1d0eb24a60ac48c0418187e6102c0af8f3705623dd20b5c2b1231d058631d863c82bf347c20583f31e150016002815f07ea3e5477d82c71e2d00161f9840b1eda001476b415fa4a641b416390ea829f274c20583f523dd04965a08b1904fe283a08fc5811ade3372087c5ab030d039e5878b5081bf291c51a81d9143d035e228950481a7386c48240d183ce51a204acad30f1902268d986812a1e) (ReplayFast.packedGroup 6 0x50c33186650c1a026401792eb075e01ac004800b087611fc1df8734805f026435a86bb00d21af4009813311ca12ec25e868d0286013c33186650c1a047c3818151005e018404481190466046c625402f82a2026435a86bd00261994329814300f2047c381843301061aec034813311ca12ec1e084bd009e08bc306802f02f2022429992db02222b620bcc14b072e4b6c2db817b15b1054608f86b50d7601a435e80130266239425d84bd028619940c98973067a00bc0a5ca71093631ca08fc0830d6a01a435d86bd002604cc47283c10cca194c0a1809900f212ec25e804f045e0814306814b023e25cc19e802f04a1052e32981330eb219940448db7067a0324933411f9abe2b640bd8111862a033a04cc013009e08bc04186b50d7601a435e813311ca12f40a186530cca1834613927f0e060264088875906ea52740cf811f01f24cea088c70309760f0408892eb1a5504462d985ad097612f44b9815102f2097204cc6b50d7601a435e80130266239425d84bd0286199430680890329020e35a86bb00d21af4009813311ca12ec1e084bd0d1a050c027822f0ca61994306825704b2020c613927f0e06044404c8089030104461ba81a104e24fb408840998b5a50ac2d9404f8026199403486bd0d761ad430681330d1a239425e84bb013202246be804e811314749758520809f1aec35e80130266239435a80990c1a013c329814b00d212f43328703046202240cac5d503034f5419e8c1682971ad435e8013009e194c332814a81331ad435e8013009e194c33281430132052e0a582308133004c32986b50132013c0448230829711b4a56833882871a3435a86bb00d21af4009813311ca12f43068d7c813318340098665130a1af400986530d6a183403486bb0266239425e84bb0782026412d9298813304cc04c875906ea52740ca8143108902662d985ad02a203dc29540799b0e5144428407185ce08c2027c0710026194c35d86b50c1a04cc346804e80e30c3c009c02100d21af435d86b50c1a04cc34680790efe004c31488c70eb212f499f8d868027004c35e86b50c1a04cc0c0807108ee50340a5938104b61c0c04c82cb077101c60c086bd002601a435d86b50c1a09d4a56870300e203bc07a863f11d607cc04a93810c02095c5794071802609d435e80690d1a01e403886b50c1a071c3278993035a4e4412b8084838f09d49c0802b07920bcc17e41ad8efe1af435d86b50c1a04cc327838f1192264c3ac8b850976076c04791fe8303183435a868d0d7a004c03493db08fe1c0c0a5827525a24b249c0860104ae264c34b414b8d7a183475a8477270207b426a401380e21af400983ba822b29e42a48a72813333543b48a1280f31aec3068133038e10b4477866e80e31af4571807119aa183400992eb075e4f5400480791a0a02643b48a13142a0fb424a9077058e49aa04cc68d0d761834099862b27024274189809880f301a435e860d026601e43b4821b13b618ac2b08ba5006901e65098a15144212542ce926680e3183400981330d1a01c4346860d075e002400992eb15c601a435e86b502664f6c091847f0e0601e40f689690a8e193c4e68993029501e63159301213a4e447fc40698c1a00840c0802100d21af40a981ad06e20dac35a84d700f211fc3818e7707ce09d203cc021002601a63298665040a1af415086b50266231c03c8d09008e04540f284d700d2367a0f2c60d03034baca7d411582a61004736806b09ad01e60998653118e198c33282050d7a1aec0d686b50e0611fc035815309ae0fe4150837106d62cc422785b10642137c27d839d00c21cf40ee8d1c80d3182ca9940138c52183435e86bb0d6a04cc463868d00d22ed40358077002601e41ec8d870eb2045414f40798c1a19bc03c811586d609d203cc73b0e0a18340998245097a0f045838759022a069c402950d15b205441cb851d191629c4639859d066501ae314860d075e4f5400484c507be2f9c0d381a90b862012009c6b50d7604cc31488c700d22ed4009807680d30dc41d888e3097a3402009c6290c1a19bc39d86bd005e04cc35a868d0cb6231c35d807900d201ac3b983df1b0e004c29985ff0f8d01ae314860d0cde04cc16284d7048a12f43ac93651b0d01a6035806880f311dc337406b8c52148c26484cb1b0d01a61628a1909ae12f45d1402f82a61af41dd86290d761ad4306813307c601a434188fd097a12ec1e0802f0762238c05a8d7112522292017d34d07760f8c12c8d070ed2240c0178ced07fa3b74277844f0fd501a635e934d00d6054c1dd86290d761ad409986af07c601a43b48903005e269413080790516203c46387f709760f0469f917880f333540608f631a7e1fd44038079030101ae35e8153045a1aec35a83bb0c5201aa034c77b0d761ad430686291246341c2368a55045e01a429b88c505d901ae09981e5118d00be0a98133045a1aec35a86af269a18341dd8629244a34fc3fa87f9100e21b4408802f00d63354145826122ae23f40f2c4bb07822652035c15304b2455c13088a924aa543434085570bfa12f425d83c124c649aca988214805f34fc3fa88071efe011c01781530266079466a803d04b2455c13088a903c649540358d5f2a1a027c463813b0eb212f42be41e58c160e620c5c6530475017e10e8e2a80970874673402b87a2))))) (q (q (q (ReplayFast.packedGroup 6 0x7f62ce8b30817757341098a6680330dbc9a18a0b04ea005c09981fd14b6255c0de80bb041a0d04630813906562394241836505c61c5497781a514be1d2c00c40bb83fa296c0de895726861e5c179810b124230f437b8a670b32056c44388a70b1a31048e181c105e60d0463082b7097e02ec001420d94b606f49a18275077a30f41068a5f0b925734109c1c1061e2aba106ca5b037a4d0c13a8a0b026614cc472848306ca515c17141fda68606fc0fe83030dc653dc0f08d57106a0b8c53a888d02b6515c53841fd84f60c0c371835103c2355c1de82e3177a515c5dc407d81ee1ff2034c01300d24fbc23b940d2c2601f401083570d3101f623b807d06d61ebc0fe86bd12ba50349f7961306ae3ad410682130b820f1c4808a1f166a2d0c5b88b91036a03a42d495ec842711dc03e836b0f5e07f435e895d281a4fbcb0983571d6a096c2ad83c7041a101446b8093175d08363d7807d2c260daca0683570b821af410f868f07c611dc4ae93ef038a26dc9758675042507f6106807da81a4fbc23b81c50d6a1adc0fe83571d6a008412d8221136e25a466a807c8443584c23b93ef0d6a07f4a06835700421a6435b822c83fb584c9f789e10d6e44e4040c69f00421c0a034c7af2c264fbc52489e10d824ad44c881c506d608840fd81fd129e01a402685eb0042020425542218f5e584c9f78a4913c21b04a06821f8042095c9d584aa843b0f845aa834f157d08661208690842b4a742fe81ef053508360099402840f081ca068a6d040e31dc1069295042a086412c827f06fe2eda10cc58304322bac2ee8c7b0b1231d210cc5a118f508563d281bd2692221c453827f176e50dc9aa8c1d15d624ac63d420d803a09045718cb7040f0d041ae835718f630743a88aeb14da081c6f58c76840f11dcb098a9483db14fc29e863107b905a6571801c829b12946214097812e43f430190d6812f18143059228810f29dc5df827716c101be093801d06f9012ea348635295900de2f781f88007000c833806f211205340018037004201bc844804b003a414484287450e4a08ec5b1406f8006419c818860b006e3bf40f6907b040e086201bd031043a3bf2001c021000500ce548884f0065000e0258003252a41ea001c1ed1dfa000c0ca8fa28007422401480b9000605a483a806f012e1f543fd87df2061000e84486150172021c0b490750ec6112c83d9087210a102c106906f081e4f54893903109be420444085f9006e1fd4001863525a611b4683886d08e2149c47a86c30981083605c820c82d3422405c81690d5641bc106cd11206105a6025907b08121ac40108a768097012c77e822b0429012e1068fa31dfa004c844802120622b8c833804b080605a434942198182339a10bc01304690856009908882d305a483d420d9dfa02e43578013211240c401c87df0c0a41bc3fd87d51a46100c204906720f61aac0b487c320e907660ec8a88807700ec302821f0f76505caf74169a112087c35780390fbe00dc83787fb0ff221044088169081e1aac57190751f46112c05c90870516449c12f8d0682d342246bf90670712137c010917125a611b483a84710892111c7d190870b6e05a443c420b844254ca025c2072062182c77e80c10095081e1fe8efc829b0ffc8424037a06600dc302814d210900de016907b081240cc10c861d006d04860908cc483db1af40918207003905361058047029a419c2009532829b00b410592a10fee226c3fd87cb008e075c0f69311029a414410390890d1609fc67b42079afe10541e241ed9afe0f8c20583f5211241bc35e8407078a08c20f2c59d18d502d615a8190800b004c116868f00262b8c89385171a0a0ebc00680b5000a3dba0eecea317f102d600982350f9e1ecc0998635016a341c96988c708e611d44b186dd27c60a5a0edc013045907665e8827b18a907363868928835b3b6c7b084491eed062e9de826f0316080a0c9cb17141905aea9295292015037e0a98087032a0c84150820701be031426b8193035236140b5958c8353036c9df40df84b6064c06f8195010e03142b140df832a135c1b5837101be06a404381ad0641071e27a8152835b24442cc859d0fd506a610280df06e212620cac02115c5037e15081d7002608d400981932aa6085c3be82a106de1e2c1b8836b0e7e38b43b880de832706540c9837106d621540108d9d04e906560ca873b29fd06560c994ff06de4aac15081d70f160dac6044193840a021c0ca81a3035a064c6ce81950346135c0438205035a054c0c9840107ce06a43c585130a7e340c6da883e835b06543c5950102a60f3439d86f9039a4cfc19e41a38a36068a0cac855010e08141f182a109ae0c842d8860b02a613d427181dd1a1a076468a419389be146c2d8418182661f620bcc1c102664dc44c184ae82a3161c18f414382864e9c08481c102661f649d241438286044408c80f501de04e42c5867901ee0d6c0a8833b0eae356c606415186260c6418d81c115824aac36a873f0f56049a0a1c11106321cec0098044823f09649ac411182224aa41ad80888223070405dc0f5049e026609988c2811304e44cc833681073d341588f3280f30f0416f403380665512035c409017501a63bf877705560a92027d435116d00be6de834f06862b5a009c6b50d7601a435e80130266239425d83c10d1a) (ReplayFast.packedGroup 6 0x4f3209fca15037a2dcc5a4877513620b6c59e834702fa238458195e516d2160c18f84a11c6e20cc6db8db916ae191c43b84b516d60ed429840e5817602846b180e5178d043e00991ca81f7086c050855300420b12073c2631821028605080e700260e0a073c47716e22a1c1428281197601a462940a1817602845b88cbf150e0a141408cbb18a61a84a0194371d6a120c61587e315fd028605d8133014228545b9813f0d422fe4241868f00421a3449f874b02d62d240dd80e709564eaca348257049609641248b3d068e25644988b6d16d2043c3ac81f701f5039e0508b73027e02ec3508bf9090605ac5a4868d0d1e24fc3a580e7156d05ae05d8455286e3562050c13f01422a2405d868d0d1e24fc3a586a117f2120c23b8a5d01ce27fc0a18a4d068e0c040df868d01761a3c49f874b116a1b7c15a40e786a6504a050c0bb0d1a1a3c49f874b00420b1c09988d30f561a8452481d7050211dc0b58add036a039c12493e305a64bbc3bd80a103ea313c1c08bef025e31341b382f71c1105ae05d8021058e11dc140868d0d1e24fc3a5813311a629240a180e798aa1eac05d86a101ce1d1c0178c110176097c179831317de170495a829107023134ae2936110362094192823d08d64eac8d98c49076e45f209fc477070502ee05d8069017605ac5428bcd16de32f40c6813f15f906360c68477197506362d0879b06aa06d43718dc306ae30a43a8812d18de1f8a0b5c16b17a205ac5158285163e02ec0c6813f15890636a258b9f06ae370a0b5c0bb04fe09e450a816b13fe07641a08357149a2a240c6831706122a1c70b8a3c831b1e64096875103721684518818c83b309fc13c8a151b8602ea0b5c0bb027f0d746e140bb82d6076417180bb06060a2c371820d0652355c09f8393027616aca48420d85c61b8c05d8303187d02ee52e820d094202ea106c1d914ba0a2c16f8329037a03dc0e082e3041a2eaca5288571762228c5f742df85c60764010801914ba12849c1413f827e2a0a145c0bb041a38140ec82df05d60b8c0998bab0b321a3434789e914ba06f425088a323862fbc073830f122a4f949408d3905150bae171855101750b8e1068b9685bf549c53f420d82d604cc1068baa85b3198c56a42b58d1e1a343d58013026625920e7c02f039e252c15a81a485a31c6c0e142c9895603142404087840a021a163c207058b2f145364087810e0a14af342b78382237a15ac8d3055f01a418e42ab805e183c00992c100425804700867f03923bfa154c71d05520fd41f38f4e8553118c8ea42a58a02000a150c3eb24d10a7e3088629082219b214dc6bd09650a4e22d85d280671174019428b85260852027c249066e06840274261a64601120e3ccd10031037e07281b2818b56f4259402f805e00846a294fa8177008400c402f805e18e41b8836b0042367400c402f89ae0a841b68371005e037c05d828b1aa6112474995391bf2098468c80b926ba289205dc0c5051600bc05d84d706da0dc412e95390042004c2598dd4818b0a2c06f80c51a4a0aa469640df851602ec72a802f09ae34cc2278e450d7a0074a7f402f8176037c0e38df90516354c1b8836d2a723a4c72a836b0dd236b471883cf029200ba06fd4fb047a02ec06f825c838f0dc41b5801302d5054e009801c817753ec14f80130176037ca8e84d706de0dc41b58a45038e114c00e8152838f0dac1b8816a82a70a846b48d2c8177004c05d82a106de0dc41b58a4502a60b440e382b11ada36a20e3c01d1c69054ea8e8d6d1c2902ee26b82a10f1e02ec14d81531b520d843fd87d5038e0db41b582571bea0d7c0a485da838f183c74780131b75054e26b829b0dd20a8422981c70fd6054c675840129b5071e0e384d6853f135c14f82a51ada3afc2298dad0dd2071c3f542a59b5a35ec1528ec718660abc70c42a59b5a0b1c6bd429f8516354a14dc9bd0517037ca7d4277811e0f2a13acc3d16b60a045384037806e17bc28284ed24e909be27e84ff12f2140c93d426385022932128c01317f1093e1fe88b0848f0bd414882c8848b004c406424181be1b1a117d51d10c903fe2fd80fe817735b405d413586e60062083c107026908863888326815702ac698421f8f0a20020fec68f0481070e10085ed039e17840e181fa83c30b8462c41cd840a1c8a0adc1cf0db504a64b5855c8153553405441058be214e207fc5ed039902ee39b87888147074462d4031893a121c63e4019803200c2045c0130d8100c610f846504ea296c5988c47006202ec56d80932a8203a494440318032296cb0c8019043e234452d81bd26862fb49438c3d01160414171872f01fe385c60787010f36282c598859d0b9a222445787270c7200c46da8b748063131c48f949727da1f3c23480308117006410f934317da385c60788d114b606f4380879b17520da40518465166216742e68889110a20743e08ddf05b204a414782630fe61d2c19d8257067d00660df821f26860c0c0fe8a7b06a21b8c04581e11aae20d441882e314ea2234453815b14e219cc26393430b061684a3a89fd149636e470b8775003228ea0fec27b17860d44371808b1062229c0fe8672843f09d450582138266083647482ea83df0bd451d40bb84ea282c099895501760d0400c8c6125460a5400988c703de08d205dc275268602ec52d81bd2386)) (q (ReplayFast.packedGroup 6 0x1cc04e80f305b101ce08081c300e617fc9ed432994921bcc2128181043a523400c432798c210c4483432582660afe346824483bb004c0ee413f99fe380443f860f1dfe04fc2fe41a38346048a0c8c0132a5504fe33f813e805f0644017856d0eb215a431a82be864711a425542bf9b160afa08ec04902390c861ef847502c10c7e37b8c8918c20cd218cc2fb02fd0b660e0813326e224620c7c1330cf2092c16c40cd8e5a063c1ff840b019906060e081330302026c04e81f102c62462156c2ad24910b663f280e2855b0ab416c83f507e63d9a16ccd37243107e69d493a68197098c4b240b5816a032c18c81f8819702d423b8a19016a032c18f82d917a90c7e51680b508ee36620fcc31b143102d60108a2d016a2f5465581f917720c5451684a129ba0d5c9aa8bd917421f8c56340b597722f5c0348bad016a28b4ae58bac83f30a1459040b586a22f6201bc0b5006e299400140b5806e07e400184eb20f900be01780b4831700bc0c54309805e18b2183c02f068901e60178078857f00bc15f4289805e0a220d5c02f035508260178208860300bc37042fd805e2cda17dc02f13f50bde0178d5485d700bc49e4171805e05c2171c02f0ec10b7e0178d8c858f00bc44a42c5805e17da152c02f0e710a2e017848e84f300bc34240d5805e0352139c02f1325078601781e084cb00bc3894263805e1bea0c8c02f0321095601789ce849b00bc4b94211805e2572106c02f129d0146017805083e300bc30f41e9805e170a0ecc02f0985073601785c0839300bc2dc41af805e16ba0d2c02f0aa9067601784bc82fb00bc25d416d805e12e20b5c02f08bd05860178870827f00bc0e44107805e06ba072c02f0349038e017819c8177140c15240a9805e18b412a408b82c218ec5a3403591b24e9a011c16d006a02ec0be813f004604cc07292d1015a07c2011c02f017604fc350817d004604cc0f581c102d6022c010818d118e02a425e8107014203d404e8043136e4f54471853301c612aa0b5c0bb026605f401181e90dfa217409f93a703024f6c1d482572779039600580e4827f00d409f816a83370d6c027417d827e03ec01a816b80460c6c13040fb83361afc0b680fb017609240cd87750d424f8c0d0833f25ce4eaca04817d002604fc3478b9b004246cc3bd870327da222c047926f119a1b8c0b540fb82fa05b40cd8013027e11841af80fb047a097401086bf15c6225c54a40fb804200d409f835f08c20bcc0b6817d152a07342418a291dca03ea0e6c0bb0046066c09f84610026073447187770d1e225c96a83ab0c4e00149fc87910421073635f83ee8337004c017802301761a840b6817d027e1184010895d031a2a541af85c10d2e3514a46418d8d1a1a3c350813304924f8c98f81a103d617f416986d512f905f601180bb063600bc09988e90cc61eac35087410976231c0f5823882d72c0409f817d031a05ac2308c55185a32fc0db95e51066207455c80bb0492008c099931f277a075c0f381eb0342302c2e5828f0d1e25f20c6c2f3006905f601a831b004505ae09f802302d632fc18d803482d731540db8349025a1e8c1818377106620bc40e882302d6302c0b6c023061e00d20b5c0bb052253ac19181d7047a4c7c55c413f80460c5401a412b83ce516412588ce806b008c01a8117802608ea07dcc1115ba05b462a40e7805e070440540e580362aea01ac0e5024600d401180bb0266039c0108c39095a08c40f492d310b230641dd40e781ca039c01084ac81cf00d401080bb0496002c0118c390ef60eec139823a81cb008409180bb006a4eac1258133004651a40f48859183212cc61c80bb049a0d6411640bf8946122c53e40a1817e23aa01ac0bb286e11dc9aa8035294228a201ac0bb00464f8437e81c508ee04cc0508035108a3812050c231004500d601180bb03d2048c05d802304764f8437e9355038a11dc4478205026651ec42c85ff0dee000401a83e30cbe4c1ca37887305f20a8c6028549220900d637b85b7252a12cc132926f13fe166c49c40238176008c01a838326aa50dc05089e31ab1028601a8023070607149818777017650dc05087191c66039c70b80e527ca1acc58985e5039900d60118383006a008c05080bb061650dc07280e71c2e38ca073ca89050a32f2072cc07050a28f201ac023014202ec1c1830b286e2dcc5978e171679008e03480a10e32008c18e80e48047008c01080bb006a12ac02ec013276900d605d94690d42526c050803500420b1432080e505e6585c0738a5d037a01742508e99076a31e462640e78c821caa072c0fb006b00840508719142a2d5c2a984a115a2066a011c0bb01421c643bb8023006a0bec09f854916d650c495a831d131900d605d86a12936008c5b98b49142a028438c8133006a039446a800b156e048c2d080f90bfe16dc5bb8fce806b2dcc5a4871905e604fc5d7854f0a92355c5b48b6b28ae2db2011c0a10e3200d418382811512039c011812b2ace515c94d8a8281cf028407d8719063900d6050871901f60c743bb8c5501421c6401a8553176254bc1629457022e517462784431b6a2be4a6f8adc806b315401a80a101ce568456e40e781761a84a4d813302160704493403585e603ea011c77501760c1c1408a89004627fc16d80e702fa2384b0a8583006a133409d8d63013a) (q (ReplayFast.packedGroup 6 0x6434f94d2806b0744010868f008200f40048077213a080495a81fb045217b495882ad006a284c4cf86f501050746010804100120a0c0e8909d256a0ab20e8c283024e01040e8877b04da189415641d1824e010400e820f050603d4124825713e20aa4203948c839300749aa41a98082007412b82b9047606a463241ab824e08ec118862b040506a6004823b046218ac101865d2c0224ba01cc62b007106463d686ed2c46122419782de827b074409e806925f64ac42f98218827b1d4c9798429027a20849d0417d84de34aa0b9c3571485037e5ee80df298102fe19880bf19461234542415d89064a5493f870282631a8434f9550823f0674356410f826603e442c80f102f903063f08025121a0f540ae8480803f1d443f4801e8103072410c40498092082a031c0630026046c08c802105e61ecc0348081040a0c6c187810f026203dc60c8c890dee05cc0608c61023e52ba060d20324263d6c8f192110c060304226889282e703bc07a811b035619e400c4131920e047409083330c4e023c1af825712fd048601e82f6823b29ec4fe8a5b14f21b8c61f410f802602da040c0630026008404080b79a8a08b2040c06300d204cc01082f301021b7c30980b7168e2d940368d57187e09445af8ab5292a20b205bc06300d202043108d810026046c08c802114921db44e380b704a24e440428b66816f188403487b30dee090408a80f9120e02dc12d8cb104fa0cca05bc2f70c4d020603180690026046c01081dd063a01b452494e505ba02041a087b118c2047c193408180c601a40ee831d002600840368a4905ba1db4a7287cf0266046c08c8081016e15044cd86e51b02175c4848635275614b4190857304ae270a05bc13300c211b4165870280db0b845b28a13037a2d1c179831d16c60ef44f386e316b625a461f8d5701ee515c5774063804200740fe92ea808f3e04205926c807318340f94033894a325a016ca79192e0a1c62240299e8e00e48e580130052008409f40298072472c0098033237a04c48e68029005a46ac85e821b2b1a1404297812303524722019c0392396004c01691ab217a086c69f87fb1082182c014848307fa093cac6844d17ee472434092c11b9e413a016c021005200e48e58b09005900a601c91cb217a3f34afa821b00c645140108029237a04848d5860b0542502c02391b4805300e48e580290026008450282312b56018c8a2821b217a3f340ea91ab006646d40f492d3052646ea019c063228a42f47e681d5235600e48e595f500660642035c02103e500a67e68063228a01b410d90bd005200e48e586290c56491488f952303c5018e01c91cb016e017e00994e2808f46ac7e68449064646ea01cc039237a011c88f8639016e008402f8fcd04b242f411d889d124646d202fc039237a18e4010822b047601aa01cc639016e00e401092d51f9a08ec0314039a356100c31c8223217a011c88f80210fbe35243fa92c500be46ec8b891b5083600e202fd0bd0fbe1fd440386390042011c88f84491f9a096411d839b228a46d445481731a21011e0eb86390472043c85e80470c0a017c14695f5032a46aa031d1cb021e3d1c05b8021075e018c00590bd237654d4aa187df236a116c4414063816e008c22588ab239100b61588f4700260a7c8da8049021e42f4016821b0182047403185d10f8a4b141e1845d032306448dd42b1824246f2087c10f07c63514091410f87c63d1c8d58403021e02dc1f58403236a33f48e5408381062a8c05c8fc305623e9a041c0831e090cd631586a104490cae086940e865318444c24121882a184435e92eb17ca04845f9410188e204020a8c15116da16745c542c181ca0cbc0d2427d84fa0b042ca859318f509f663a827d19290bc624a8d268573183411d41f3802619a20bec30903e5053e4968270810b004c01ac7ab0d42021401a86a102661eac0a7874502fa23cc152c1991311053e01a86a10f5604cc347826519660c6c15c4035854a01a401a86a117f2120c38c8021095651a405893ab0c6a4f8c12b85e913da053c0f28a40854b1eac09985eb048a0c6c03485e112ca1c1c2af86a117f2142c28c80211b02238c17882a527b64f8a178c56d251a12aa01ac7ab00e61a840998329006a1a3c4b2893f11a605f4378895f02860bc49e64035865204cc2f585e30be623d40d3803486531eac3508085819617ac3418ca5010a0c6c35080cb1a961d12065c13317f21eac34780ca864b4c0c1c2838a827f378409f4033888a00ca0eac06d0c16075217ece6b00450ae63d580850d061bc44b2414f829e365a089c2b90fb500463858ae502661ecc008893f0da2044a0c9c0b9073104960c98aa7132e385c09242e196ca0d445a3427981ca1d6413c400199122ff460f829100010b6604e804284df025417e81a4814f1dc414080a680e30b84038424181ee0182109d44d0fba061a0e9c1d30fdd081e156841d003107b607a80e683b305fc011416f82de06aa05dc97909fa09bc05d90828297052c24a83d28387320c4dc8c8a820307b41ed40f38232046c1204073802603cc039882681e701cc15a86130f5604cc39d81950042096412d93b511b64ce41ca86ef19ea08b400c8eb5040e16dc690853480e7065410986bd0d6e0ad40ec86130f5604cc19280210e6607242fe826304b2096c03483130652) (ReplayFast.packedGroup 6 0x3d400980f716460074496405380ea0a6c02980ef01ea041c0e080990136537407b8b2300ca00640c7825c80eb014c07b80f5002603bc0e0813306820d740bb860d04ae01d44d380e280eb19e494a891119560064375879b0b32153448b85c680cb058414583ba80a704dc07b80f51646004c0e08133003a230a01bc397183200da01ec5e5007900c624b8030809b179407f404986f208a201ec5f30da2263a01ccd2905e20562001c039157a000c5a1812d17220d343cd803d143d000e0018b25143e09fc5c68069014d000e01c94370006287a01ece6b16e100e601c8b7f154e00f45c8943716861d441a58a1f037a2dc4020c59d27b100e601e8b91128a00e475a8a1f16a62dc405386a100822374957949b11a901065a98351172100f650f849b16e100e675a8a1f037a2e443cd8b71093616742e68891106e0bcca7b8b5280072dfc3508b9116a62af41a98249263e4ef402693ab16f22504248932511760bcc9578887114e00e45c08c670dee1d9c07580030e96003c03a4039834e066408793e6806b0ca40d1874480570acc23640178d1a500c00b83170489009e0f78a5a802300442d485a518bd004657485a315bd003e0108011004e00f4007800d006a00ac02481fd0d6e1a3435f891501ca00e410b80411812087c96f80908083009c1898010807300d402486bd00560044013804100720c440298019176a0ab2029c039010a012201cc03500921adc007868d004e00440fe89150d7e039402080230d7a00ac01e800b007207d413c82d30eb203d407c835f0bd216d439695d7063d00e6008802700560c3c020800900710126092801080734f5c5da8206806b0044013830b006a0104008801d0d1a07f401380130f6608b400c8963127e01b201ac0410022008c00e868d007a009c004802b002608b452480d729ca00640fa844d0e06113c23e94ad00a6046c2b7832080570744008c035004200440158229009200e4afd94390e6100e605c8011004200d40138065009200ac114801126aa008401a804119a200e411b84d481730124015822900224d540108035004e010403b82e905de57ec4fc84d511f2227c15e8942809301240208077048501260088021006a009c0248065976a11b4a1b8c148093120c015822900224d54010803500720d5c74384b2807301041568c12805700440108035004e07141924011804200d40138041001a0024024806500ee0b9c00893d7066a0b8c01540118082019403b8039004200d4008808b83960062008c0410092019403b80390d1a1a3c01a8027002227e401182290042003c0fa88c705e20a5414e80f506bd01960248039004200d40208283024e019466888f9113e1dec15e82491986250a032c021006a0194589860d0492177c37940498072008401a802700820024974804903060a0a024c00f057e009c9748021008201dc236803d007200d4024822919a2284c1828ca6809300840208035005500e60108035004e010401e800f021600e402492e926fa0bb423686330e1e231c338828316fe08a464283e912160a8c181808b142202e479f4049807203e40108035004e010402486710506049c1c38b7f0dce047c6618404823f0a54124877b2666057a024c027008200f4006807705ce012435b86bf05824bbc048c20904b901260208077006a009c0078009020a2c4c0ff85f30bca1b6435081468073009c385939100721eac0248cc305be1ae457240498f56009c38581b104e608fa01cc027004200d41418127115a4e440208cc32bfe2c4c471806502bd00ae306802a806b08c411d862b006a199c01c4035807a0024005800d001e009c118823b057218ac0098eff0092097407a80350be619f4340819106be02442d985b7028a515c47f4091806a00f411d801300461a0402084b302fd00d601e8009001600340078027046208ec15c862b00263bfc024825d01ea239c01a835f2c02064202fcc9914f609fc5e1403583ce003c0068009042a00d44b3404983ce095c3418e4912de085419d8035833e2c12013c035008200f400780270092017c11a813f002e0c5407a80f900d607ac0fe868d118e16dc010806301221afc08f4091812211b415640918386322437b82f3023a16dc048413f804e0496020801c80d73adc103405f8082054c0134049804e0c6c01a4039857201aa013c021006a08ec01380390461009e01a823b00260024118862b040600f433380270352509a013c0350476199c0099295001a0a5c01a823b0026199c00482310c56080c12f8205008200f4013800b00be08f49d5877b096204946538f29027e02e47f48ff10c160fac024413f9ec234fc3fa88071152550c7bb41258962053c0928f3905463d12092c1251fd23fc430582a0824b0494304860b027e48aa092d2a1024a1fd4aa18807115248720a7c3e5215a292c1488a3a824b502c15084492a8648fa02fc0350476199c0098009046218ac1018205008200f402f93ab0ef612c4850914d1f823cb48a8860b01720a8202fc0350476197402f403583aa00d40208009024a3a1c72b807704ae06640c541258012010401a81d5029e11dc9aa866b01f2537401095fb0dee0d5c12b84d5024a1dec0af41d5806a074602080690039053e1138228810725c40a74035808200240e8868d004200d418e80f9056a021400980cb04c6)))) (q (q (ReplayFast.packedGroup 6 0x84062868d03fa011c09988d301ca01fc179804700d2008c15a868d00b6013401080c5019614642558085007e04cc37880730086023c103800707ae0d0415b821c80b700e4026c01300f5011e010929500264a542418038807f04cc34f804d008e25dc01f87e500ea027a023c04d0d3e01a401c80470cea0c4c16e86bf042201660a08018808f00e40998a4900b21a343478d45237e234c006804680b3013434f8069007204cc346868f0d7e0abc0f08c1a809b1a3430a8bb5149200e409992d525d60eac1d782b3001200341ef8631008f1a7c179806909061afc072874b00fe011c0488d050d2d00e609980210d1a1a3c03480590076008c01c93d5009a006424a94e5012e001a026d4ad0566238a01cc059004200ec1ca80690d1e1a3409980391492205404594ad2756238c647931301460acc97e86f7009900e602c802100761a7c01182f300d200e4116808e80b31a3c010898500d2008402c8123125a08b401b801925924f8c11e82290585016603b86a10c5e071a003c45b00d60bcc9928a1116aa06f49ec87511672001c1ad8052800f1e6c0358a11037a1734443885b26124f643a68e8112662acc1868e6b014a02349e88457018e016c02c8006812f0d04029821c811f00645b28b4701624f8c67988dc80ff008c03482f300fe2d945a382e111b901fe01d869f0e96008c035800100d20bcc0478ae3237e0034023809100fe2fa2048c02300d60d049928a1102aa2d52047c01300461ecc047825b016d023e03480010026008c035876f043a07e4039818680ff061c10e40478eea087c4fa81a48077004c2558703007618541d7800b2a8601fc9ea861515c6000499d93db0f66008c034804703820e9438d8d05000a077418e404796fa16cc0478047193d01fe9ea8ae300024cec9ed87b300d20bcc00c86a1259208f412b824928562df413b403b800201a425587030d5e08b400c86a1276a00648d9825f0046539404b803b136606b4691807f1f3500ee00c82bb0032096ca048c6124024764864803b23cd01fe04b807f13664be421b8d2317f64b4c7f840798d3e1a3c3468133062601cc4698085176a044c05592ef1c9101b60e0847d0d0247440f8832080c7085c16c81b280a30684a0a4001826601a4028868f0d6e018c00c800f010a01b435f8d45006e046408d89070422000415782e503ea526c31f82d3021e036c1af809104e900060348019010a084401b8907001e0c3c050818d045e03c406d835f01220002036cd4d04da036434182171835018e08d8119006e01446a28013055a003c03186b702421afc034802300da01e405b82eb064616cc445948710f502de15688d7095611a4066406d826608cc2554063a5e605ac07e80db0201014600980b7006e01a4179806d0636241c08e8217061e018c08d803702320484034862704ae003c06792b1065a03642f6810700a2318c134816c80db018c05c803700d2004c2db8519056a292403640b9806e01a4031801302661a3c2db85190a1a0ad46c0831d00da11b416e88a105961c0ca7240b3976a4ad42368be325b900ce0198a78813302640e640a98f460c0ca2040a7814e0a949f140a78d4a25c435486f081330a5c0988300812310bc6ae407d806e5062035d0250b3a077c2c1815100ca288424d8ae1171e2d5451081330bce0e4c1a0827b164e1a840358f0105e6372c04e807c80d701ac5c485e70a9201cc00140898bca17cc2f6936702b501d601b93a680df00dc58d406b82760caa032c35d00a705e401bc1c101ea03dc01b835d283600841d681c8806f00840e080f501de00dc029806f00ea01ac03280910d1a02640448257031e358c09d89c128f6044c0ae84ab22c502660e080f501de00dc029806f00ea02640d08679107204141064091806e03bc07a890f01ea01d40e0813301221c5c03780998166097401b81c102ca0144168409180de02cc035803701ee0704044825d02ca1c6c26e408984ae022203ac02101ee30640378065023202cc03581c100ea038c09d82fb05920c64011407580d603bc07a813300e901be03580ef01ee03d4099802100de02441d6807702de01d603a8062812300dc07a809101de2d74093406f8042024401b80ef01ee03d40e08099075a2d7403740998122008407a8013006e03dc1d6825d149201dc0398181055a01b2048c06b01de03dc07a81c10122063c1258163027600846a6946908720eb425881d88123095c03581c101130964341818480d7014c07780f701ea0704a84816702f64e6c03580890d06063c05481090752042c03b81aa811303dc0bd80ef2a120972035c1c1006e03d40b380f702f603bca84813300a2217412e818f0612042c1064053811204cc07780f502720444083890d00a6050c07b86f7008a004c035408981ea04441ad80f7061604f4044405386b604e407780f5038219e416d88bd0e361d5c0704037806e03d40778091023203dc029831502e219e4099890d00d74e6c01084ab045a006201bc06b01220c5408c831b01de03dc07a81c10266084c01082610dee018c35f86b70956243408380f3073e04dc09d89c1035e030401b802300c213a4af0406b81de03d4048816f0cf20c54187805301ee08d43ee806a80cb11b408680648123014c11d4075921a12aa032c0ef01ea04cc02a92d3121a07b2029c02100a6) (ReplayFast.packedGroup 6 0xde007837314ee0a0c09a803701b219e40508787008e51ec0188e5d069e002a023c311025500de1b98283026a00dc0f38642806f0dcc53b8135008a00c40158bff052200da022c3410686013c610403786e60a0c18d8bff05ea456c022803715e101161b98a77006205241af4043852204b41a782f506e60a0c102813504be00b4ae787012bca055c419882f05ae2074411810305aa119c762402f851e0a1c4348bff2b9e0dcc016813502664b9c1a795ad006220cc0158299052e207409695c50bda17cc2f2801501ba00bc64683dd031100fe0f3830f00773a5c038937c80630dcc1418287037604d4124877b0062002c01d840d17fe00fc648800925ce0a3c64c82f50f3a0ddc419881d28ce53d4646403f86e600c4005803b05060a1c0dd8135026604bc64c879d0e9e169c133831b014d00c6143813528aa31f41ad82db1bba094c3ad843f1922008c25680312ad500eeae78373005a04d4124877b05060a1c18195ad106620c440e88a7000251645ff8c9906061b8c2a58c9100120a3c0699467191900ce185830f050500bea3493ab03ae08f4ad985ca8057303c1438c20804b000408b401d97da385c622401780c200a2008d3ef002e4f843ca8dc306820c540e2847702664d541ab801d01a21bf49d58173047a007c0128c991936300c61284a500220a9a012c01f037204cc0128c2118462fac25280111145009609987e30c920044019401f947629e45258e1714f5007623b805f003a00943f181b90b4200cc00f86e31c2e03a407680bd0d6628ea00bd3e1062a370c23b929526aa0d5c00b805f003a1f8c012c9fd15e209fc561401d9842292c13f8b9c802f4a5418a935506ae286c3ca81c50266081412f888f0dfa05cc0dc80110b9e2224442881d10c2005c53d8c99180632046128c9305f253acae28802802f06e44518bff17d6512c51d40118a9e21145fe8c1f1c2e322a006c00f0245002e57889fd050e2b6a004c24912c1001e0008122800b310c2498a5a8003000400e80428003000401b800b008600840008133000e00340048469000a065412c809d01364eac0178025042e341c31a846d09a6231a002c00d001600242388001026600140ba8011004200ac9ea400b8042096c00b4009800204cc004803b032e4dc43f2400980861a34000869f00a20024005809d170d00ee021868d00021a7c028943b03fa008402183af0d1a04cc00686bf0252000434f805100e6084403e8133058e243401d84230d2d00ee03082cc801b0084006825b00a60002017c0af002a1a7c0318480802f00340008043002e098c00386bf03fa1a3401b835b00261a7c09982b5061e070403780990b5a00bc0308734802f095c9d5800106b6010c00686bf0d3e0014003821705120c3c2f380c2801b001c1878043000e000400680171d6e085a00bc001008600340e0869f0026500c18385e727aa071a008c03705b2039a006c04b00da52b2002c001021201d2000c04300420004008804303fa00840038013001a1ecc01d83af042e0024002931b0f560c4402b4005800e010c009802105e6005c002802b1ede10ac2a980668057010c00382170d1a07f4010813300564b4a01dc00d000e010c009822d00420bcc00bc133002603ec00b89070032017498d8795023a079401d81b9007e3114623849b270500fe1bb8835111a126c2e6403b95b6126c992400d801a0c6c003400d802207f401d95b9002200ec02186bf000e0c3c35b8021237e003404a8217062a08440fe8133002614849ed819d118e20a431a80588077001c187831500861afc35b82110d1a07f40108133007e46fc01d912727b6085c004800b001a1ab41d08095090247e4144818d06be1a5a01fc0430d7e1adc1088011049a00fc003831503fa0084021801327b64cec9d7882901aa1ed412a8206807f010c09988c7000e0c3c18a86b70d7e07f40108013032e066441484ab0b66081c11089ef05890046021804504c600442db802127aa02ea008c043008a1adc34680130196008c01082f3007e011c0088c8b15da30f464483a6808f2a645008a61152e58241d34011808a010c35f803f0722008c01093d5000e004c023801104f602d40c6835f2919011e022848300861afc01f83910046001c179804d009201e4049806b00b602a405a83a7008d01e65868adf0ce606ec9ff406b812609ec02dc2f318be0c3c3b58bf1117e230438088af10be40fc39383ff08b101360218023000e2c2c62e8ccf036a024c3ce93dd04f630bc0c680b48093010c01180070dc6317c586809304f602a405a8047825a0634618404580424f54003831b0dee16dc05d80c90b6e00840a58ca08087001c18d803f04c100c601880be807f0c54003401d804200ea003c021007e001c00e816903fa04cc9ea83af001215840218045196e0dec040404383fa3804a71808104ca2ab412e403f800e090c01f8047000e013489c8023004205a400e806b1a0a43ec9369137200a3e043028192807f001c023801d0042086430a8ae3075e4bac022867d0d06003412e837b02f9001e026805b000e292401080010d7e12ac062803f03fa1a340e7877f00420004034807306264ad43ed811300f202ac8fc94a325de0d7a01fc21100920aba003c02100020bcc0238069007e008c02d8021018a12ac047800703f2087201fc05b0d7e)) (q (ReplayFast.packedGroup 5 0x264968007001212c400c904504e2005c00ec0050839005e9cb92b500aa048c3848016801300648228009125a0014437827080130064002800880371d1400cc2ab0106001c3158224802f003c43e801b03a500561568002801b0eec0064013826600f2008c13301bd003620c8002800f008400180210d1e00044c2800703b61af415640078026001c000823a800f0084346868f000202cc03b8d45000d002e30a800100422612004ccd1082e000a002c001004200d2001c00300d200040018019004a04cc00292d1263e069c056823d049200245248585058500260098002800b0064001802502660214002801b002a048c42c80db060a340400b40058032000c04280250266002400589a9005200144b482810229001695a80048017000c0068d628013004c01c84830d4202140998b47188a311c0048bed1ac6526c00788d527ce2b6c9f187e3181d002616782ff256a00a4ae6800598f202240fb88c68007002400180050022002c0048003000a00b4000801111a200a4ae6810d14ce296c0a68283003204cc124877b071a247c2c28b748017303c00e8c46800b000c0048005181e296c623814d037a1d4401194f300810016000800900060064a2a8c3b000a04cc0a180a70016099c62386eb0be900460018283007e0062001c0270022007c509827f163a00ac001879f04fe2c74a1b806516762ad4096834905f900aea1b84552bf6304a00fc02708ee021c142802b286e007a015c033004e0a14043935513fa29eca1b8a4b252a1f8a013c009188600445b08477010e50dc6108c99004e4d5494a87e315e1009e64b8e1706162ffa004c373050604d4099802b006e06fc01782490ef6103451d802714f60d44a7b8833106a20743f381430636029c1c0800b04ce29cc2c7946714ea0a3c004402f806e06fc53b802b06e60a0c09a8a4b068600bc3bd840d1476009c3d38833103a57141c08a72805f00dc525823d005e28ec0df8037006229ea01bc02b050e00dc003403185220bd41a18f9729ed00ae017802b000d00be1b98283026a079c019803a8057003c0748373050604d4468802b00620a1c3a587811476028406c804306e600b438082872b9e04d41b195ad106620bc40b87f3005e1a54525945514dd00c6ae78373005a003c074813511a200ac1438a3b00620a3c06c947b0cf2092416d826b0016075cad694ef0b9500c651d837311a204d4018804393fa066c00f4031ab9e0dcc0168135036e56b44198817005e292c0048a752b4629ea017c34f036e010c123402b86e600b409a8a7717fe00bc02280310056385c64c402f94ee003c09a802f01b251ec57886791cb9) (q (ReplayFast.packedGroup 2 0x415c8123047608c4006800f0cae01542368eb713a2004432640038042001c00a8671000e12cc0098002802b0084000823b000e28da009c00b045900460088021000e4b4c683945b096610d2004c0070485001600387b9000200240589469003600140fa801311e5001600c800928d24ad400e80050029) (ReplayFast.packedGroup 0 0x3001200140038001057224b45e040098016002400180050042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33919 : (runProg 6 (evenMask 217) (s33919,get4 s33919 0) p33919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h48 h68 h72 h76 h82 h86 h88 h90 h102 h108 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33919 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7016,(R u1 Z3 1)⟩,⟨Z967,(R Z4761 u72 72),Z7715,Z967⟩,⟨Z1833,Z5615,Z1833,Z1833⟩,⟨(R u49 Z2543 49),Z6402,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,Z7162,(R u65 Z238 65)⟩,⟨(R u24 Z1199 24),(R (R Z4870 u72 72) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2029,(R Z5767 u126 126),Z2029,Z2029⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6592,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4046 u72 72) u126 126),(R (R Z7283 u82 82) u108 108),(R u15 Z525 15)⟩,⟨(R u26 Z1405 26),(R (R Z5164 u102 102) u126 126),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2153,(R Z5992 u68 68),Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R (R Z6749 u68 68) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z719,(R Z4468 u126 126),Z7602,Z719⟩,⟨Z1655,Z5296,Z1655,Z1655⟩,⟨Z2347,Z6168,Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z6865 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R Z7041 u82 82),(R u65 Z31 65)⟩,⟨Z984,(R (R Z4783 u72 72) u126 126),Z7744,Z984⟩,⟨(R (R Z1870 u68 68) u108 108),Z5669,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2608 49),Z6452,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z300,Z3823,(R Z7195 u82 82),Z300⟩,⟨(R u26 Z1289 26),(R (R Z4893 u72 72) u126 126),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u48 Z2048 48),(R Z5791 u102 102),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z2841 127),Z6640,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4180,Z7339,(R (R u76 Z614 76) u108 108)⟩,⟨Z1452,Z5215,Z1452,Z1452⟩,⟨(R Z2185 u108 108),Z6030,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3086,(R Z6772 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z748 79),Z4528,Z7640,(R u79 Z748 79)⟩,⟨Z1734,Z5447,Z1734,Z1734⟩,⟨(R u48 Z2364 48),(R Z6210 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6898,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,Z7101,(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R Z4831 u72 72),(R Z7771 u108 108),(R Z1044 u22 22)⟩,⟨Z1925,Z5712,Z1925,Z1925⟩,⟨Z2667,Z6500,Z2667,Z2667⟩⟩,⟨⟨(R u24 Z372 24),Z3878,(R Z7235 u82 82),(R u24 Z372 24)⟩,⟨(R u26 Z1305 26),Z5091,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2107,Z5817,Z2107,Z2107⟩,⟨(R Z2910 u88 88),Z6692,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z658 79),Z4242,Z7412,(R u79 Z658 79)⟩,⟨Z1500,Z5255,Z1500,Z1500⟩,⟨(R Z2240 u108 108),Z6072,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3119,(R Z6817 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4593 u102 102),Z7672,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1787,Z5471,Z1787,Z1787⟩,⟨(R u48 Z2466 48),Z6252,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3327,Z6939,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3680,Z7131,(R Z163 u12 12)⟩,⟨(R u24 Z1130 24),(R Z4852 u72 72),Z7812,(R u24 Z1130 24)⟩,⟨Z1990,Z5740,Z1990,Z1990⟩,⟨Z2690,Z6540,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z449 65),(R Z4002 u72 72),(R Z7256 u82 82),(R u65 Z449 65)⟩,⟨Z1371,Z5142,Z1371,Z1371⟩,⟨Z2137,Z5942,Z2137,Z2137⟩,⟨Z2977,(R Z6728 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z697,Z4360,Z7570,Z697⟩,⟨Z1553,Z5274,Z1553,Z1553⟩,⟨(R Z2316 u47 47),Z6110,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3196,(R Z6841 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z939,Z4668,Z7694,Z939⟩,⟨Z1817,Z5500,Z1817,Z1817⟩,⟨(R u113 Z2525 113),Z6302,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,Z6989,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z7021,(R u65 Z19 65)⟩,⟨Z972,(R (R Z4767 u72 72) u126 126),(R Z7723 u108 108),Z972⟩,⟨Z1837,(R Z5623 u102 102),Z1837,Z1837⟩,⟨(R u49 Z2550 49),Z6414,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z249,Z3760,Z7171,Z249⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R (R Z4875 u72 72) u102 102) u126 126),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u48 Z2035 48),Z5772,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2744 113),Z6604,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4130,(R Z7289 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1425,Z5173,Z1425,Z1425⟩,⟨Z2167,(R Z6002 u68 68),Z2167,Z2167⟩,⟨(R u127 Z3050 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z723,(R Z4478 u102 102),Z7614,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5302 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2351 48),(R Z6176 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3258 127),(R Z6873 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R Z7046 u82 82),(R u1 Z36 1)⟩,⟨(R u24 Z988 24),(R Z4803 u72 72),Z7751,(R u24 Z988 24)⟩,⟨Z1885,(R Z5677 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2623 113),Z6466,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R Z7217 u82 82),(R u79 Z340 79)⟩,⟨(R u26 Z1293 26),(R (R Z4902 u72 72) u126 126),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5796 u102 102),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u127 Z2850 127),Z6660,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z618,Z4194,Z7352,Z618⟩,⟨Z1471,Z5235,Z1471,Z1471⟩,⟨Z2191,Z6038,Z2191,Z2191⟩,⟨Z3094,(R Z6778 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z752 79),Z4548,Z7646,(R u79 Z752 79)⟩,⟨Z1753,Z5454,Z1753,Z1753⟩,⟨Z2368,(R Z6218 u82 82),Z2368,Z2368⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6906 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z7107,(R u1 Z92 1)⟩,⟨(R u86 Z1051 86),(R Z4838 u72 72),Z7779,(R u86 Z1051 86)⟩,⟨Z1931,(R Z5717 u102 102),Z1931,Z1931⟩,⟨Z2671,Z6510,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R Z7241 u82 82),(R u1 Z414 1)⟩,⟨(R u26 Z1309 26),Z5099,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2112,Z5838,Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z6708,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z671,(R Z4250 u126 126),Z7437,Z671⟩,⟨(R u26 Z1506 26),(R Z5259 u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u48 Z2248 48),Z6080,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3123 u108 108),(R Z6825 u68 68),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4600 u102 102),(R Z7678 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1797,(R Z5475 u102 102),Z1797,Z1797⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6262,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3353,Z6970,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3686,Z7137,(R Z167 u12 12)⟩,⟨Z1174,(R Z4857 u72 72),(R Z7824 u108 108),Z1174⟩,⟨Z2004,Z5745,Z2004,Z2004⟩,⟨Z2694,(R Z6552 u108 108),Z2694,Z2694⟩⟩,⟨⟨Z459,(R Z4010 u72 72),(R (R Z7260 u82 82) u108 108),Z459⟩,⟨Z1388,(R Z5147 u126 126),Z1388,Z1388⟩,⟨Z2141,(R Z5960 u68 68),Z2141,Z2141⟩,⟨(R u26 Z2983 26),(R Z6733 u68 68),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z706,(R Z4368 u126 126),Z7578,Z706⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5278 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2327,Z6130,Z2327,Z2327⟩,⟨(R Z3201 u54 54),(R Z6847 u68 68),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z949,Z4688,Z7699,Z949⟩,⟨Z1821,Z5587,Z1821,Z1821⟩,⟨(R u113 Z2529 113),Z6316,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z6994,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R Z7027 u108 108),(R u65 Z23 65)⟩,⟨(R u24 Z976 24),(R Z4773 u72 72),Z7729,(R u24 Z976 24)⟩,⟨Z1847,(R Z5654 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2570 113),(R Z6430 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z260,Z3764,(R Z7181 u82 82),Z260⟩,⟨(R u26 Z1236 26),(R (R Z4882 u72 72) u126 126),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u48 Z2039 48),Z5780,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u126 126),Z6616,(R (R u118 (R Z2800 u102 102) 118) u126 126),(R (R u118 (R Z2800 u102 102) 118) u126 126)⟩⟩,⟨⟨(R u79 Z551 79),Z4146,Z7323,(R u79 Z551 79)⟩,⟨Z1429,(R Z5182 u126 126),Z1429,Z1429⟩,⟨Z2171,(R (R Z6010 u68 68) u108 108),Z2171,Z2171⟩,⟨(R u127 Z3061 127),(R (R Z6758 u68 68) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4492,(R Z7626 u108 108),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5312 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2356,(R Z6190 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3262 127),(R Z6878 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7052 u82 82),(R u1 Z40 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4808 u72 72),Z7758,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1897,(R Z5692 u126 126),Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z6478,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R (R Z7222 u82 82) u108 108),(R u79 Z346 79)⟩,⟨(R u26 Z1297 26),Z5061,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2081 u72 72) u112 112),(R (R Z5801 u102 102) u126 126),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u24 Z2878 24),Z6672,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z631 15),Z4208,(R Z7365 u108 108),(R u15 Z631 15)⟩,⟨Z1490,Z5240,Z1490,Z1490⟩,⟨(R Z2210 u47 47),Z6054,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3099,(R Z6792 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z757 79),Z4560,Z7651,(R u79 Z757 79)⟩,⟨Z1762,Z5461,Z1762,Z1762⟩,⟨(R (R Z2397 u112 112) u126 126),(R Z6230 u82 82),(R (R Z2397 u112 112) u126 126),(R (R Z2397 u112 112) u126 126)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z6910 u82 82),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,Z7117,(R u65 Z128 65)⟩,⟨(R u86 Z1058 86),(R Z4842 u72 72),(R Z7790 u108 108),(R u86 Z1058 86)⟩,⟨Z1939,(R Z5722 u102 102),Z1939,Z1939⟩,⟨Z2679,Z6518,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z426 1),Z3930,(R Z7247 u82 82),(R u1 Z426 1)⟩,⟨Z1343,Z5117,Z1343,Z1343⟩,⟨Z2121,Z5855,Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R Z6719 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z689,Z4326,Z7454,Z689⟩,⟨(R u26 Z1513 26),Z5265,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2256,Z6088,Z2256,Z2256⟩,⟨(R u63 Z3128 63),(R Z6830 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4620 u102 102) u126 126),Z7684,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1801,(R (R Z5480 u102 102) u126 126),Z1801,Z1801⟩,⟨(R u49 Z2509 49),(R Z6276 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3373,Z6979,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3703,Z7146,(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R Z4861 u72 72),Z7831,(R Z1180 u88 88)⟩,⟨Z2010,(R Z5753 u102 102),Z2010,Z2010⟩,⟨Z2698,Z6566,Z2698,Z2698⟩⟩,⟨⟨(R u76 Z489 76),(R Z4020 u72 72),(R Z7266 u82 82),(R u76 Z489 76)⟩,⟨Z1393,Z5154,Z1393,Z1393⟩,⟨Z2145,(R Z5968 u68 68),Z2145,Z2145⟩,⟨Z3005,(R Z6739 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z710,Z4432,Z7587,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5283 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2331,Z6146,Z2331,Z2331⟩,⟨(R u63 Z3237 63),(R Z6852 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z953,Z4724,Z7704,Z953⟩,⟨Z1825,Z5601,Z1825,Z1825⟩,⟨(R u113 Z2533 113),(R Z6330 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,Z7002,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7033,(R u65 Z27 65)⟩,⟨Z980,(R Z4777 u72 72),Z7738,Z980⟩,⟨(R (R Z1866 u68 68) u108 108),Z5661,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2594,Z6438,Z2594,Z2594⟩⟩,⟨⟨(R Z272 u22 22),Z3793,(R Z7185 u82 82),(R Z272 u22 22)⟩,⟨(R Z1283 u90 90),(R (R Z4888 u72 72) u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u48 Z2044 48),(R Z5787 u126 126),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u63 Z2826 63),Z6628,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4160,Z7333,(R u76 Z594 76)⟩,⟨(R u76 Z1439 76),Z5210,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2181,(R Z6018 u68 68),Z2181,Z2181⟩,⟨Z3071,(R (R Z6763 u68 68) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z744 79),Z4514,Z7635,(R u79 Z744 79)⟩,⟨Z1712,(R Z5442 u126 126),Z1712,Z1712⟩,⟨(R u48 Z2360 48),(R Z6198 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3266 63),Z6892,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7096,(R u1 Z44 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4827 u72 72),Z7763,(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1919 u102 102),(R Z5708 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2647,Z6494,Z2647,Z2647⟩⟩,⟨⟨(R u24 Z365 24),Z3873,(R Z7227 u82 82),(R u24 Z365 24)⟩,⟨(R u26 Z1301 26),Z5067,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2095,(R (R Z5810 u102 102) u126 126),Z2095,Z2095⟩,⟨Z2891,(R Z6680 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z647 79),(R Z4218 u102 102),Z7380,(R u79 Z647 79)⟩,⟨Z1495,Z5247,Z1495,Z1495⟩,⟨Z2230,Z6064,Z2230,Z2230⟩,⟨Z3110,(R Z6811 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4580,Z7659,(R u48 (R u15 Z762 15) 48)⟩,⟨Z1772,Z5466,Z1772,Z1772⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6244,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,(R Z6914 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z148,Z3671,Z7122,Z148⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z4848 u72 72) u126 126),Z7800,(R u118 (R u86 Z1112 86) 118)⟩,⟨(R Z1950 u54 54),Z5730,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2683,Z6530,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z440 65),(R Z3990 u72 72),(R Z7251 u82 82),(R u65 Z440 65)⟩,⟨Z1366,(R Z5137 u126 126),Z1366,Z1366⟩,⟨Z2133,(R Z5886 u82 82),Z2133,Z2133⟩,⟨(R u113 Z2956 113),(R Z6723 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z693,Z4344,Z7485,Z693⟩,⟨Z1529,Z5269,Z1529,Z1529⟩,⟨Z2300,Z6100,Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R Z6836 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z922,(R Z4648 u126 126),Z7690,Z922⟩,⟨Z1812,(R Z5493 u126 126),Z1812,Z1812⟩,⟨(R u49 Z2515 49),Z6284,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,Z6985,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3729,Z7154,(R u65 Z227 65)⟩,⟨(R u24 Z1189 24),(R Z4866 u72 72),(R Z7843 u108 108),(R u24 Z1189 24)⟩,⟨Z2024,(R Z5759 u102 102),Z2024,Z2024⟩,⟨(R u49 Z2717 49),Z6576,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4038 u72 72),(R (R Z7273 u82 82) u108 108),(R u76 Z500 76)⟩,⟨(R u26 Z1398 26),(R Z5159 u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2149,(R Z5982 u68 68),Z2149,Z2149⟩,⟨(R Z3015 u90 90),(R Z6744 u68 68),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z715,Z4452,(R Z7592 u108 108),Z715⟩,⟨Z1644,Z5290,Z1644,Z1644⟩,⟨Z2342,Z6156,Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R (R Z6858 u68 68) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z963,(R Z4753 u72 72),Z7708,Z963⟩,⟨Z1829,(R Z5607 u126 126),Z1829,Z1829⟩,⟨(R u113 Z2537 113),Z6338,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,Z7009,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R Z7017 u108 108),(R u1 Z9 1)⟩,⟨Z969,(R Z4762 u72 72),Z7717,Z969⟩,⟨Z1834,(R Z5616 u126 126),Z1834,Z1834⟩,⟨(R u49 Z2544 49),Z6408,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R Z7163 u108 108),(R u65 Z239 65)⟩,⟨(R u24 Z1200 24),(R (R Z4871 u72 72) u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2030,Z5768,Z2030,Z2030⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6598,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4048 u72 72) u126 126),(R (R Z7284 u82 82) u108 108),(R u15 Z529 15)⟩,⟨(R u26 Z1407 26),Z5166,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2154,(R Z5994 u68 68),Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R (R Z6751 u68 68) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z720,Z4470,Z7604,Z720⟩,⟨(R Z1656 u88 88),(R Z5297 u126 126),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2348,(R Z6170 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3255 127),(R Z6866 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7042 u82 82),(R u65 Z32 65)⟩,⟨Z985,(R Z4800 u72 72),Z7745,Z985⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z6454,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3828,(R Z7201 u82 82),(R u15 Z308 15)⟩,⟨(R u26 Z1290 26),(R Z4895 u72 72),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2049,(R Z5793 u102 102),Z2049,Z2049⟩,⟨(R u127 Z2846 127),Z6644,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4182,Z7340,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1468,Z5219,Z1468,Z1468⟩,⟨(R Z2186 u108 108),Z6032,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3087,(R (R Z6774 u68 68) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z749 79),Z4536,Z7642,(R u79 Z749 79)⟩,⟨Z1735,Z5451,Z1735,Z1735⟩,⟨Z2365,(R Z6212 u82 82),Z2365,Z2365⟩,⟨(R u63 Z3271 63),Z6900,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3641,(R Z7102 u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1046 u22 22),(R Z4832 u72 72),Z7775,(R Z1046 u22 22)⟩,⟨Z1926,Z5714,Z1926,Z1926⟩,⟨Z2668,Z6504,Z2668,Z2668⟩⟩,⟨⟨Z375,Z3879,(R Z7237 u82 82),Z375⟩,⟨(R u26 Z1306 26),Z5092,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2108,Z5823,Z2108,Z2108⟩,⟨Z2912,Z6698,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z659 79),Z4244,Z7422,(R u79 Z659 79)⟩,⟨(R u26 Z1501 26),Z5256,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2241,Z6074,Z2241,Z2241⟩,⟨(R Z3120 u108 108),(R Z6819 u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4596 u102 102),(R Z7673 u108 108),(R u79 Z787 79)⟩,⟨Z1788,(R Z5472 u126 126),Z1788,Z1788⟩,⟨(R u48 Z2467 48),Z6254,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3328,Z6959,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z164,Z3682,(R Z7132 u108 108),Z164⟩,⟨(R u24 Z1136 24),(R Z4853 u72 72),(R Z7818 u108 108),(R u24 Z1136 24)⟩,⟨(R Z1999 u47 47),Z5741,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2691,Z6544,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z450 65),(R Z4004 u72 72),(R Z7257 u82 82),(R u65 Z450 65)⟩,⟨Z1375,Z5143,Z1375,Z1375⟩,⟨Z2138,(R Z5954 u68 68),Z2138,Z2138⟩,⟨(R u26 Z2978 26),(R Z6730 u68 68),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z702,Z4362,Z7571,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5275,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2318 u47 47),Z6112,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3198 u54 54),(R (R Z6843 u68 68) u108 108),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z940,(R Z4672 u126 126),Z7696,Z940⟩,⟨Z1818,Z5506,Z1818,Z1818⟩,⟨(R u113 Z2526 113),Z6308,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z6991,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7022 u108 108),(R u65 Z20 65)⟩,⟨Z973,(R Z4769 u72 72),(R Z7724 u108 108),Z973⟩,⟨Z1838,(R (R Z5624 u102 102) u126 126),Z1838,Z1838⟩,⟨(R u49 Z2551 49),Z6416,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z251,Z3761,(R Z7175 u82 82),Z251⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4877 u72 72),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2036,(R Z5773 u126 126),Z2036,Z2036⟩,⟨(R u113 Z2745 113),Z6608,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4132,(R Z7291 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1426 76),Z5176,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2168,(R Z6004 u68 68),Z2168,Z2168⟩,⟨(R u127 Z3051 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4480 u102 102),Z7617,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5306 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2352 48),(R Z6182 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3259 127),(R (R Z6874 u68 68) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z7047 u82 82),(R u1 Z37 1)⟩,⟨(R u24 Z989 24),(R (R Z4804 u72 72) u102 102),Z7753,(R u24 Z989 24)⟩,⟨Z1893,(R Z5678 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2624 113),(R Z6473 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3858,(R Z7218 u82 82),(R u79 Z341 79)⟩,⟨(R u26 Z1294 26),(R (R Z4903 u72 72) u126 126),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R Z5797 u102 102),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z2852 127),Z6664,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4196,Z7354,(R u15 Z620 15)⟩,⟨Z1478,Z5236,Z1478,Z1478⟩,⟨Z2192,Z6040,Z2192,Z2192⟩,⟨Z3095,(R Z6783 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z753 79),(R Z4550 u126 126),(R Z7647 u108 108),(R u79 Z753 79)⟩,⟨(R Z1759 u102 102),(R Z5455 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2381,(R Z6220 u82 82),Z2381,Z2381⟩,⟨(R u127 Z3295 127),(R Z6907 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7109,(R u1 Z104 1)⟩,⟨(R u86 Z1052 86),(R Z4839 u72 72),Z7786,(R u86 Z1052 86)⟩,⟨Z1933,(R Z5718 u102 102),Z1933,Z1933⟩,⟨Z2672,Z6512,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z415 1),Z3883,(R (R Z7243 u82 82) u108 108),(R u1 Z415 1)⟩,⟨(R u26 Z1311 26),Z5100,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2115,Z5841,Z2115,Z2115⟩,⟨(R u113 Z2940 113),(R Z6713 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z679,(R Z4252 u126 126),Z7443,Z679⟩,⟨(R u26 Z1507 26),Z5261,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2250,(R Z6082 u108 108),Z2250,Z2250⟩,⟨Z3124,(R Z6826 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4604 u102 102),(R Z7679 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1798,(R Z5476 u102 102),Z1798,Z1798⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6264,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3357,Z6975,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z194,Z3688,(R Z7140 u108 108),Z194⟩,⟨(R Z1176 u88 88),(R (R Z4858 u72 72) u126 126),(R Z7826 u108 108),(R Z1176 u88 88)⟩,⟨Z2006,Z5750,Z2006,Z2006⟩,⟨Z2695,Z6556,Z2695,Z2695⟩⟩,⟨⟨(R u26 Z478 26),(R Z4012 u72 72),(R Z7262 u82 82),(R u26 Z478 26)⟩,⟨Z1389,(R Z5148 u102 102),Z1389,Z1389⟩,⟨Z2142,(R (R Z5962 u68 68) u82 82),Z2142,Z2142⟩,⟨(R u26 Z2984 26),(R Z6735 u68 68),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z707,Z4424,Z7581,Z707⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5279 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2328,Z6132,Z2328,Z2328⟩,⟨(R Z3203 u54 54),(R Z6849 u68 68),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z950,(R Z4692 u126 126),(R Z7700 u108 108),Z950⟩,⟨Z1822,Z5588,Z1822,Z1822⟩,⟨(R u113 Z2530 113),Z6320,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z6996 u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R Z7028 u108 108),(R u65 Z24 65)⟩,⟨(R u24 Z977 24),(R Z4774 u72 72),Z7731,(R u24 Z977 24)⟩,⟨Z1850,Z5656,Z1850,Z1850⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6432 u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z262,Z3765,(R Z7182 u82 82),Z262⟩,⟨Z1273,(R Z4883 u72 72),Z1273,Z1273⟩,⟨Z2040,Z5781,Z2040,Z2040⟩,⟨Z2806,Z6618,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z555 79),Z4148,Z7325,(R u79 Z555 79)⟩,⟨(R u76 Z1430 76),(R Z5186 u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2172,(R (R Z6012 u68 68) u108 108),Z2172,Z2172⟩,⟨(R u127 Z3062 127),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4496,Z7629,(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2357,(R Z6192 u82 82),Z2357,Z2357⟩,⟨(R u127 Z3263 127),(R Z6880 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7067,(R u1 Z41 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4810 u72 72),(R Z7759 u108 108),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1912,Z5696,Z1912,Z1912⟩,⟨(R u113 Z2635 113),Z6482,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3864,(R Z7223 u82 82),(R Z349 u72 72)⟩,⟨(R u26 Z1298 26),Z5062,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z5802 u102 102),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R Z2880 u54 54),(R Z6674 u108 108),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z634 15),Z4209,Z7370,(R u15 Z634 15)⟩,⟨Z1491,Z5244,Z1491,Z1491⟩,⟨(R Z2212 u47 47),Z6058,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3101,(R Z6806 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z758,Z4564,Z7653,Z758⟩,⟨(R Z1763 u102 102),Z5462,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2398 u102 102) u112 112) u126 126),(R Z6232 u82 82),(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R (R Z2398 u102 102) u112 112) u126 126)⟩,⟨Z3317,(R Z6911 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,Z7118,(R u65 Z129 65)⟩,⟨Z1063,(R Z4843 u72 72),Z7795,Z1063⟩,⟨Z1942,(R Z5723 u102 102),Z1942,Z1942⟩,⟨Z2680,Z6520,Z2680,Z2680⟩⟩,⟨⟨Z429,(R Z3980 u72 72),(R Z7248 u82 82),Z429⟩,⟨Z1362,Z5127,Z1362,Z1362⟩,⟨Z2125,(R Z5856 u126 126),Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R Z6720 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z690,Z4328,(R Z7456 u108 108),Z690⟩,⟨Z1516,Z5266,Z1516,Z1516⟩,⟨(R u48 Z2259 48),Z6090,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3140 63),(R Z6832 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4624,Z7686,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,Z5486,Z1808,Z1808⟩,⟨(R u49 Z2510 49),Z6278,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,Z6981,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3704,Z7149,(R u65 Z221 65)⟩,⟨Z1181,(R Z4862 u72 72),(R Z7833 u108 108),Z1181⟩,⟨Z2015,(R Z5754 u102 102),Z2015,Z2015⟩,⟨Z2699,Z6568,Z2699,Z2699⟩⟩,⟨⟨Z492,(R Z4024 u72 72),(R (R Z7267 u82 82) u108 108),Z492⟩,⟨Z1394,Z5155,Z1394,Z1394⟩,⟨Z2146,(R Z5972 u68 68),Z2146,Z2146⟩,⟨(R Z3012 u126 126),(R Z6740 u68 68),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z712,(R Z4436 u102 102),Z7588,Z712⟩,⟨Z1606,(R (R Z5284 u102 102) u126 126),Z1606,Z1606⟩,⟨Z2339,Z6148,Z2339,Z2339⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6853 u68 68),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z960,(R Z4728 u126 126),Z7705,Z960⟩,⟨Z1826,Z5602,Z1826,Z1826⟩,⟨(R u113 Z2534 113),(R Z6332 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7005,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R Z7037 u82 82),(R u65 Z28 65)⟩,⟨(R u24 Z981 24),(R Z4778 u72 72),Z7740,(R u24 Z981 24)⟩,⟨(R Z1867 u68 68),(R Z5662 u126 126),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2597 49),Z6440,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3794,(R Z7187 u82 82),(R u86 Z281 86)⟩,⟨(R Z1285 u90 90),(R Z4889 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u48 Z2045 48),(R Z5788 u126 126),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z2834 127),Z6632,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4164,Z7335,(R u76 Z603 76)⟩,⟨(R u76 Z1440 76),Z5211,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2182,(R Z6020 u68 68),Z2182,Z2182⟩,⟨Z3082,(R Z6766 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z745 79),Z4516,Z7636,(R u79 Z745 79)⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R u48 Z2361 48),(R Z6200 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6894,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7097,(R u1 Z45 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4828 u72 72),Z7765,(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1920 u102 102),Z5709,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2664,Z6496,Z2664,Z2664⟩⟩,⟨⟨Z366,Z3874,(R Z7231 u82 82),Z366⟩,⟨(R u26 Z1302 26),Z5070,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2096,(R Z5814 u102 102),Z2096,Z2096⟩,⟨(R u118 Z2896 118),(R Z6686 u108 108),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4220 u102 102),Z7382,(R u79 Z648 79)⟩,⟨Z1496,Z5248,Z1496,Z1496⟩,⟨(R Z2236 u108 108),Z6066,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3112,(R (R Z6813 u68 68) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z766 15),Z4584,(R Z7662 u108 108),(R u15 Z766 15)⟩,⟨Z1783,Z5467,Z1783,Z1783⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6246,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z6916 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z154,Z3672,(R Z7123 u108 108),Z154⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z4849 u72 72),(R Z7803 u108 108),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z1977,Z5735,Z1977,Z1977⟩,⟨Z2684,Z6532,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z441 65),(R Z3992 u72 72),(R (R Z7252 u82 82) u108 108),(R u65 Z441 65)⟩,⟨Z1367,Z5138,Z1367,Z1367⟩,⟨Z2134,Z5902,Z2134,Z2134⟩,⟨(R u113 Z2958 113),(R Z6724 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z694,Z4346,Z7567,Z694⟩,⟨(R u86 Z1534 86),Z5270,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2303,(R Z6102 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3165 127),(R Z6838 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z927,Z4652,Z7691,Z927⟩,⟨Z1813,Z5496,Z1813,Z1813⟩,⟨(R u49 Z2518 49),Z6290,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3403,Z6986,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3732,Z7157,(R u65 Z232 65)⟩,⟨(R u24 Z1190 24),(R (R Z4867 u72 72) u126 126),(R Z7845 u108 108),(R u24 Z1190 24)⟩,⟨Z2025,(R (R Z5760 u102 102) u126 126),Z2025,Z2025⟩,⟨(R u49 Z2719 49),(R Z6582 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z503,(R Z4040 u72 72),(R Z7274 u82 82),Z503⟩,⟨Z1399,(R Z5160 u102 102),Z1399,Z1399⟩,⟨Z2150,(R Z5986 u68 68),Z2150,Z2150⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z6745 u68 68),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨Z716,Z4460,Z7596,Z716⟩,⟨Z1645,Z5292,Z1645,Z1645⟩,⟨Z2343,Z6158,Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R Z6859 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z964,(R Z4757 u72 72),Z7711,Z964⟩,⟨Z1830,(R Z5608 u102 102),Z1830,Z1830⟩,⟨(R u113 Z2538 113),Z6340,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,(R Z7011 u108 108),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z7018,(R u1 Z12 1)⟩,⟨Z970,(R Z4765 u72 72),(R Z7718 u108 108),Z970⟩,⟨Z1835,(R Z5619 u102 102),Z1835,Z1835⟩,⟨(R u49 Z2545 49),Z6410,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z244,Z3758,(R Z7166 u108 108),Z244⟩,⟨(R u24 Z1201 24),(R (R Z4873 u72 72) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u48 Z2032 48),Z5769,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2738 113),Z6600,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4122,(R (R Z7286 u82 82) u108 108),(R u15 Z531 15)⟩,⟨(R u26 Z1409 26),Z5170,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2155,(R Z5996 u68 68),Z2155,Z2155⟩,⟨(R u127 Z3045 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z721,Z4472,Z7609,Z721⟩,⟨(R Z1657 u88 88),Z5298,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u48 Z2349 48),(R Z6172 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3256 127),(R Z6868 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7043 u82 82),(R u65 Z34 65)⟩,⟨Z986,(R Z4801 u72 72),(R Z7749 u108 108),Z986⟩,⟨Z1873,(R Z5671 u126 126),Z1873,Z1873⟩,⟨(R u113 Z2621 113),Z6460,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R Z7215 u82 82),(R u15 Z309 15)⟩,⟨(R u26 Z1291 26),(R (R Z4897 u72 72) u126 126),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u48 Z2050 48),(R Z5794 u102 102),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z2847 127),(R Z6656 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4184,Z7343,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1469,Z5220,Z1469,Z1469⟩,⟨(R Z2188 u108 108),(R Z6034 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3091,(R Z6775 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z750 79),Z4544,Z7643,(R u79 Z750 79)⟩,⟨Z1736,Z5452,Z1736,Z1736⟩,⟨Z2366,(R (R Z6214 u82 82) u108 108),Z2366,Z2366⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6904 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z7104,Z88⟩,⟨(R Z1048 u22 22),(R Z4835 u72 72),(R Z7777 u108 108),(R Z1048 u22 22)⟩,⟨Z1928,Z5715,Z1928,Z1928⟩,⟨Z2669,Z6506,Z2669,Z2669⟩⟩,⟨⟨Z406,Z3880,(R Z7238 u82 82),Z406⟩,⟨(R u26 Z1307 26),(R Z5093 u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2109,Z5825,Z2109,Z2109⟩,⟨(R u49 Z2920 49),Z6700,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z660 79),Z4246,(R Z7429 u108 108),(R u79 Z660 79)⟩,⟨Z1503,(R Z5257 u126 126),Z1503,Z1503⟩,⟨(R u48 Z2243 48),Z6076,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3121 u108 108),(R Z6822 u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4597 u102 102),Z7674,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1789,(R Z5473 u102 102),Z1789,Z1789⟩,⟨(R u48 Z2472 48),Z6256,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3351,Z6960,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3683,Z7133,(R Z165 u12 12)⟩,⟨Z1167,(R Z4854 u72 72),Z7822,Z1167⟩,⟨(R Z2001 u47 47),(R Z5742 u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2692,Z6546,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z452 65),(R Z4006 u72 72),(R Z7258 u82 82),(R u65 Z452 65)⟩,⟨Z1376,Z5145,Z1376,Z1376⟩,⟨Z2139,(R Z5956 u68 68),Z2139,Z2139⟩,⟨(R u26 Z2980 26),(R (R Z6731 u68 68) u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z703,Z4364,Z7572,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5276 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2319 u47 47),Z6120,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3199 u54 54),(R Z6844 u68 68),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z941,Z4676,Z7697,Z941⟩,⟨Z1819,(R Z5507 u126 126),Z1819,Z1819⟩,⟨(R u113 Z2527 113),Z6310,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,Z6992,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z7023,(R u65 Z21 65)⟩,⟨Z974,(R Z4771 u72 72),(R Z7726 u108 108),Z974⟩,⟨Z1843,Z5641,Z1843,Z1843⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6420,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z256,Z3762,(R Z7176 u82 82),Z256⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z4880 u72 72),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2037,Z5776,Z2037,Z2037⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6612 u108 108),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4140,Z7320,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1427,(R Z5177 u126 126),Z1427,Z1427⟩,⟨Z2169,(R Z6006 u68 68),Z2169,Z2169⟩,⟨(R u127 Z3056 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4484,Z7622,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5310,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2354,(R Z6184 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R (R Z6875 u68 68) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R Z7048 u82 82) u108 108),(R u1 Z38 1)⟩,⟨Z990,(R Z4806 u72 72),(R Z7754 u108 108),Z990⟩,⟨Z1894,(R (R Z5679 u102 102) u126 126),Z1894,Z1894⟩,⟨(R u113 Z2632 113),(R Z6474 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3859,(R Z7220 u82 82),(R u79 Z343 79)⟩,⟨(R u26 Z1295 26),Z5058,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5799 u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2855,Z6669,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z621 15),Z4202,Z7355,(R u15 Z621 15)⟩,⟨Z1479,Z5237,Z1479,Z1479⟩,⟨Z2197,Z6050,Z2197,Z2197⟩,⟨Z3096,(R Z6786 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z754 79),(R Z4552 u126 126),Z7648,(R u79 Z754 79)⟩,⟨(R Z1760 u102 102),Z5457,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),(R Z6222 u82 82),(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,⟨(R u127 Z3297 127),(R Z6908 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,Z7112,(R u65 Z126 65)⟩,⟨(R u86 Z1053 86),(R (R Z4840 u72 72) u102 102),(R Z7787 u108 108),(R u86 Z1053 86)⟩,⟨Z1935,(R Z5719 u102 102),Z1935,Z1935⟩,⟨Z2673,(R Z6514 u108 108),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z421 1),Z3885,(R Z7244 u82 82),(R u1 Z421 1)⟩,⟨(R u26 Z1314 26),(R Z5101 u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2116,Z5845,Z2116,Z2116⟩,⟨(R u113 Z2943 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z686,Z4318,Z7446,Z686⟩,⟨Z1510,Z5262,Z1510,Z1510⟩,⟨(R u48 Z2253 48),(R Z6084 u108 108),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 Z3126 63),(R Z6828 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4612 u102 102),(R Z7681 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1799,(R Z5478 u102 102),Z1799,Z1799⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6270,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3359,(R Z6977 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3697,Z7142,(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R (R Z4859 u72 72) u102 102),Z7827,(R Z1177 u88 88)⟩,⟨Z2007,(R Z5751 u126 126),Z2007,Z2007⟩,⟨Z2696,Z6558,Z2696,Z2696⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4014 u72 72) u102 102),(R Z7264 u82 82),(R Z481 u12 12)⟩,⟨Z1390,Z5150,Z1390,Z1390⟩,⟨Z2143,(R (R Z5964 u68 68) u82 82),Z2143,Z2143⟩,⟨Z2986,(R Z6736 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z708,Z4426,(R Z7583 u108 108),Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5280 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R Z6850 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z951,Z4704,Z7701,Z951⟩,⟨Z1823,Z5598,Z1823,Z1823⟩,⟨(R u113 Z2531 113),Z6324,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,Z6997,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R Z7030 u108 108),(R u65 Z25 65)⟩,⟨Z978,(R (R Z4775 u72 72) u102 102),Z7734,Z978⟩,⟨Z1856,Z5657,Z1856,Z1856⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6434,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3773,(R (R Z7183 u82 82) u108 108),(R Z268 u22 22)⟩,⟨Z1274,(R Z4886 u72 72),Z1274,Z1274⟩,⟨(R u48 Z2041 48),(R Z5782 u126 126),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u63 Z2814 63),Z6620,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4152,Z7331,(R u79 Z556 79)⟩,⟨(R u76 Z1437 76),(R Z5192 u126 126),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2179,(R Z6014 u68 68),Z2179,Z2179⟩,⟨(R u127 Z3063 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4508,Z7631,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5440,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2358,(R Z6194 u82 82),Z2358,Z2358⟩,⟨Z3264,(R Z6882 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7069,(R u1 Z42 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4811 u72 72),(R Z7760 u108 108),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1913,Z5700,Z1913,Z1913⟩,⟨(R u113 Z2636 113),Z6490,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3866,(R Z7224 u82 82),(R u24 Z359 24)⟩,⟨(R u26 Z1299 26),Z5063,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2083,(R Z5805 u102 102),Z2083,Z2083⟩,⟨(R u118 Z2886 118),(R Z6676 u108 108),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4210,(R Z7378 u108 108),(R u79 Z645 79)⟩,⟨Z1492,Z5245,Z1492,Z1492⟩,⟨(R Z2214 u47 47),Z6060,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3106,(R Z6808 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z760 15),Z4568,(R Z7655 u108 108),(R u15 Z760 15)⟩,⟨Z1765,(R Z5463 u126 126),Z1765,Z1765⟩,⟨(R (R Z2399 u102 102) u126 126),Z6236,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3318,(R (R Z6912 u82 82) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,Z7119,(R u65 Z130 65)⟩,⟨Z1075,(R Z4846 u72 72),(R Z7798 u108 108),Z1075⟩,⟨(R Z1945 u54 54),(R (R Z5724 u102 102) u126 126),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2681,Z6522,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z434 65),(R Z3982 u72 72),(R Z7249 u82 82),(R u65 Z434 65)⟩,⟨Z1363,Z5128,Z1363,Z1363⟩,⟨Z2130,(R Z5868 u126 126),Z2130,Z2130⟩,⟨(R u113 Z2953 113),(R Z6721 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z691,Z4332,Z7464,Z691⟩,⟨(R u26 Z1519 26),(R Z5267 u126 126),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2266 u12 12),Z6092,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3162 127),(R (R Z6834 u68 68) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4628,Z7688,(R Z887 u22 22)⟩,⟨Z1809,Z5491,Z1809,Z1809⟩,⟨(R u49 Z2511 49),Z6280,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,Z6982,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3706,Z7151,(R u65 Z225 65)⟩,⟨(R u24 Z1187 24),(R Z4863 u72 72),(R Z7836 u108 108),(R u24 Z1187 24)⟩,⟨Z2016,(R Z5756 u102 102),Z2016,Z2016⟩,⟨Z2700,Z6572,Z2700,Z2700⟩⟩,⟨⟨(R u76 Z496 76),(R Z4028 u72 72),(R Z7268 u82 82),(R u76 Z496 76)⟩,⟨(R u26 Z1395 26),(R Z5156 u126 126),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2147,(R Z5978 u68 68),Z2147,Z2147⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z6741 u68 68),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z713,Z4444,Z7590,Z713⟩,⟨(R u24 Z1617 24),Z5285,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2340,(R Z6150 u108 108),Z2340,Z2340⟩,⟨(R u127 Z3248 127),(R Z6855 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z961,(R Z4732 u126 126),Z7706,Z961⟩,⟨Z1827,Z5605,Z1827,Z1827⟩,⟨(R u113 Z2535 113),Z6334,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,Z7006,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7038 u82 82),(R u65 Z29 65)⟩,⟨(R u24 Z982 24),(R Z4781 u72 72),Z7741,(R u24 Z982 24)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5663 u102 102),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2598 49),Z6446,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3799,(R Z7189 u82 82),(R u86 Z290 86)⟩,⟨(R Z1286 u90 90),(R Z4891 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2046,(R Z5789 u102 102),Z2046,Z2046⟩,⟨(R u127 Z2837 127),(R Z6634 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4168,Z7337,(R u76 (R Z612 u68 68) 76)⟩,⟨(R Z1442 u90 90),Z5212,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2183 u108 108),(R Z6026 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3083,(R Z6767 u68 68),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z746 79),(R Z4520 u102 102),(R Z7638 u108 108),(R u79 Z746 79)⟩,⟨Z1729,Z5444,Z1729,Z1729⟩,⟨(R u48 Z2362 48),(R Z6204 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3268 63),Z6895,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7098,(R u65 Z66 65)⟩,⟨Z1023,(R (R Z4829 u72 72) u102 102),Z7767,Z1023⟩,⟨(R Z1922 u102 102),Z5710,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2665,Z6497,Z2665,Z2665⟩⟩,⟨⟨(R u24 Z369 24),Z3875,(R (R Z7233 u82 82) u108 108),(R u24 Z369 24)⟩,⟨(R u26 Z1303 26),Z5071,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2104,(R (R Z5815 u102 102) u126 126),Z2104,Z2104⟩,⟨(R u118 Z2897 118),(R Z6688 u108 108),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4232,Z7392,(R u79 Z656 79)⟩,⟨Z1497,(R Z5249 u102 102),Z1497,Z1497⟩,⟨(R Z2237 u108 108),Z6068,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3115,(R Z6814 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4588 u126 126),(R Z7668 u108 108),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1785,Z5468,Z1785,Z1785⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6248,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z6922,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z160,Z3675,Z7124,Z160⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z4850 u72 72) u102 102),Z7807,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z1978,Z5736,Z1978,Z1978⟩,⟨Z2688,Z6534,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z446 65),(R Z3998 u72 72),(R Z7253 u82 82),(R u65 Z446 65)⟩,⟨Z1369,(R Z5139 u102 102),Z1369,Z1369⟩,⟨Z2135,Z5910,Z2135,Z2135⟩,⟨Z2961,(R (R Z6726 u68 68) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z695,Z4348,Z7568,Z695⟩,⟨(R u86 Z1540 86),Z5271,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2304,(R Z6104 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3166 127),(R Z6839 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z936,Z4656,(R Z7692 u108 108),Z936⟩,⟨Z1814,Z5497,Z1814,Z1814⟩,⟨(R u49 Z2520 49),Z6292,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3417,(R Z6987 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3733,(R Z7158 u108 108),(R u65 Z233 65)⟩,⟨(R u24 Z1191 24),(R (R Z4868 u72 72) u102 102),(R Z7847 u108 108),(R u24 Z1191 24)⟩,⟨Z2027,Z5765,Z2027,Z2027⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6584 u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4042 u72 72),(R Z7275 u82 82),(R Z510 u90 90)⟩,⟨Z1401,(R Z5162 u102 102),Z1401,Z1401⟩,⟨Z2151,(R Z5988 u68 68),Z2151,Z2151⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z6747 u68 68),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨Z717,Z4462,Z7597,Z717⟩,⟨(R Z1653 u88 88),Z5293,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2344,Z6160,Z2344,Z2344⟩,⟨(R u127 Z3252 127),(R Z6862 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z965,(R Z4758 u72 72),(R Z7713 u108 108),Z965⟩,⟨Z1831,Z5610,Z1831,Z1831⟩,⟨(R u113 Z2540 113),Z6346,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,Z7012,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7019,(R u1 Z18 1)⟩,⟨(R u24 Z971 24),(R Z4766 u72 72),Z7722,(R u24 Z971 24)⟩,⟨Z1836,(R Z5622 u102 102),Z1836,Z1836⟩,⟨(R u49 Z2549 49),Z6412,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z247,Z3759,Z7169,Z247⟩,⟨(R u24 Z1202 24),(R (R Z4874 u72 72) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2034,Z5771,Z2034,Z2034⟩,⟨(R u113 Z2743 113),Z6602,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4124,(R Z7287 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1412,Z5172,Z1412,Z1412⟩,⟨Z2156,(R Z6000 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3049 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z722,Z4476,Z7611,Z722⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨(R u48 Z2350 48),(R Z6174 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3257 127),(R (R Z6869 u68 68) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R Z7044 u82 82),Z35⟩,⟨(R u24 Z987 24),(R Z4802 u72 72),Z7750,(R u24 Z987 24)⟩,⟨Z1874,(R Z5673 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2622 113),Z6464,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3847,(R Z7216 u82 82),(R u15 Z320 15)⟩,⟨(R u26 Z1292 26),(R Z4901 u72 72),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2062,(R (R Z5795 u102 102) u126 126),Z2062,Z2062⟩,⟨(R u127 Z2849 127),Z6658,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4188 u126 126),Z7350,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1470,(R Z5221 u126 126),Z1470,Z1470⟩,⟨Z2189,(R Z6036 u82 82),Z2189,Z2189⟩,⟨Z3093,(R Z6776 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z751 79),Z4546,Z7645,(R u79 Z751 79)⟩,⟨Z1737,(R Z5453 u126 126),Z1737,Z1737⟩,⟨Z2367,(R (R Z6216 u82 82) u108 108),Z2367,Z2367⟩,⟨(R u63 Z3273 63),(R Z6905 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,Z7106,(R u1 Z91 1)⟩,⟨Z1049,(R Z4836 u72 72),Z7778,Z1049⟩,⟨Z1929,(R Z5716 u126 126),Z1929,Z1929⟩,⟨Z2670,Z6508,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R Z7240 u82 82),(R u1 Z411 1)⟩,⟨(R u26 Z1308 26),Z5095,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2110,Z5826,Z2110,Z2110⟩,⟨(R u49 Z2921 49),Z6706,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z669,Z4248,Z7430,Z669⟩,⟨Z1504,Z5258,Z1504,Z1504⟩,⟨(R u48 Z2247 48),Z6078,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3122 u108 108),(R (R Z6824 u68 68) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4599 u102 102),Z7677,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1796,(R Z5474 u102 102),Z1796,Z1796⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6260,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3352,Z6967,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3684,Z7136,(R Z166 u12 12)⟩,⟨Z1168,(R Z4856 u72 72),(R Z7823 u108 108),Z1168⟩,⟨(R Z2002 u47 47),Z5744,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2693,Z6548,Z2693,Z2693⟩⟩,⟨⟨Z455,(R Z4008 u72 72),(R Z7259 u82 82),Z455⟩,⟨Z1382,Z5146,Z1382,Z1382⟩,⟨Z2140,(R Z5958 u68 68),Z2140,Z2140⟩,⟨(R u26 Z2981 26),(R Z6732 u68 68),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z704,(R Z4366 u126 126),Z7577,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5277 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2326,Z6128,Z2326,Z2326⟩,⟨Z3200,(R Z6845 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z948,Z4684,Z7698,Z948⟩,⟨Z1820,(R Z5508 u126 126),Z1820,Z1820⟩,⟨(R u113 Z2528 113),Z6312,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z6993,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z7026,(R u65 Z22 65)⟩,⟨(R u24 Z975 24),(R Z4772 u72 72),Z7727,(R u24 Z975 24)⟩,⟨Z1845,Z5653,Z1845,Z1845⟩,⟨(R u113 Z2569 113),Z6428,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z258,Z3763,(R Z7177 u82 82),Z258⟩,⟨Z1235,(R Z4881 u72 72),Z1235,Z1235⟩,⟨(R u48 Z2038 48),Z5777,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6614,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u79 Z550 79),Z4144,Z7321,(R u79 Z550 79)⟩,⟨(R u76 Z1428 76),Z5178,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2170,(R Z6008 u68 68),Z2170,Z2170⟩,⟨(R u127 Z3057 127),(R (R Z6757 u68 68) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4488,(R Z7624 u108 108),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5311 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2355,(R Z6186 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R (R Z6877 u68 68) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z7050 u82 82),(R u1 Z39 1)⟩,⟨Z1005,(R Z4807 u72 72),Z7755,Z1005⟩,⟨Z1896,Z5691,Z1896,Z1896⟩,⟨(R u113 Z2633 113),(R Z6476 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R Z7221 u82 82),(R u79 Z344 79)⟩,⟨(R u26 Z1296 26),Z5060,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5800 u102 102),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2859,Z6670,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z622 15),Z4204,(R Z7357 u108 108),(R u15 Z622 15)⟩,⟨Z1480,(R Z5238 u102 102),Z1480,Z1480⟩,⟨Z2198,Z6052,Z2198,Z2198⟩,⟨Z3097,(R (R Z6788 u68 68) u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z755 79),(R Z4556 u102 102),Z7649,(R u79 Z755 79)⟩,⟨(R Z1761 u102 102),Z5458,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6224 u82 82),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3299 127),(R Z6909 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R Z7113 u108 108),(R u65 Z127 65)⟩,⟨(R u86 Z1057 86),(R Z4841 u72 72),(R Z7788 u108 108),(R u86 Z1057 86)⟩,⟨Z1937,(R Z5720 u102 102),Z1937,Z1937⟩,⟨Z2678,(R Z6516 u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z424 1),Z3886,(R Z7245 u82 82),(R u1 Z424 1)⟩,⟨Z1341,Z5116,Z1341,Z1341⟩,⟨Z2119,(R Z5852 u126 126),Z2119,Z2119⟩,⟨(R u113 Z2946 113),(R Z6718 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z688,Z4322,(R Z7448 u108 108),Z688⟩,⟨(R u26 Z1512 26),Z5263,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u48 Z2254 48),Z6086,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3127 63),(R Z6829 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4616 u102 102),Z7682,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1800,(R Z5479 u102 102),Z1800,Z1800⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6274 u108 108),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3372,Z6978,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3701,Z7144,(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R Z4860 u72 72),Z7829,(R Z1179 u88 88)⟩,⟨Z2009,(R Z5752 u126 126),Z2009,Z2009⟩,⟨Z2697,Z6560,Z2697,Z2697⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4016 u72 72) u102 102),(R Z7265 u82 82),(R u76 Z486 76)⟩,⟨Z1392,Z5152,Z1392,Z1392⟩,⟨Z2144,(R Z5966 u68 68),Z2144,Z2144⟩,⟨Z2994,(R Z6737 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z709,Z4430,Z7584,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5282 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2330,Z6140,Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R (R Z6851 u68 68) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z952,(R Z4708 u126 126),Z7702,Z952⟩,⟨Z1824,(R Z5599 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2532 113),Z6328,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,Z6998,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z7031,(R u65 Z26 65)⟩,⟨Z979,(R Z4776 u72 72),(R Z7736 u108 108),Z979⟩,⟨(R Z1865 u108 108),Z5660,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2575 113),Z6436,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3774,(R Z7184 u82 82),(R Z270 u22 22)⟩,⟨(R Z1282 u90 90),(R Z4887 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2043,Z5786,Z2043,Z2043⟩,⟨(R u63 Z2820 63),Z6626,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4156 u102 102),Z7332,(R u79 Z557 79)⟩,⟨Z1438,Z5209,Z1438,Z1438⟩,⟨Z2180,(R Z6016 u68 68),Z2180,Z2180⟩,⟨Z3068,(R (R Z6761 u68 68) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z743 79),(R Z4512 u126 126),Z7633,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5441,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2359 48),(R Z6196 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3265 63),(R Z6884 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7081,(R u1 Z43 1)⟩,⟨(R (R Z1020 u68 68) u82 82),(R (R Z4812 u72 72) u126 126),(R Z7762 u108 108),(R (R Z1020 u68 68) u82 82)⟩,⟨(R Z1918 u102 102),(R Z5701 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2645,Z6492,Z2645,Z2645⟩⟩,⟨⟨Z360,Z3868,(R Z7226 u82 82),Z360⟩,⟨(R u26 Z1300 26),(R Z5064 u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2087,(R Z5809 u102 102),Z2087,Z2087⟩,⟨(R u118 Z2888 118),(R Z6678 u108 108),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4216,Z7379,(R u79 Z646 79)⟩,⟨Z1494,(R Z5246 u126 126),Z1494,Z1494⟩,⟨Z2229,Z6062,Z2229,Z2229⟩,⟨Z3108,(R Z6809 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z761 15),Z4572,Z7657,(R u15 Z761 15)⟩,⟨Z1770,(R Z5464 u102 102),Z1770,Z1770⟩,⟨(R (R (R Z2400 u102 102) u112 112) u126 126),Z6242,(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R (R Z2400 u102 102) u112 112) u126 126)⟩,⟨Z3320,(R Z6913 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3670,Z7121,(R Z139 u68 68)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z4847 u72 72),Z7799,(R u118 (R u86 Z1111 86) 118)⟩,⟨(R Z1948 u54 54),Z5729,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2682,Z6524,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z437 65),(R Z3984 u72 72),(R Z7250 u82 82),(R u65 Z437 65)⟩,⟨Z1364,(R Z5129 u102 102),Z1364,Z1364⟩,⟨Z2131,(R Z5872 u126 126),Z2131,Z2131⟩,⟨(R u113 Z2955 113),(R Z6722 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z692,(R Z4334 u102 102),(R Z7469 u108 108),Z692⟩,⟨(R u86 Z1528 86),(R Z5268 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2295,Z6098,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z6835 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z917,Z4644,Z7689,Z917⟩,⟨Z1810,Z5492,Z1810,Z1810⟩,⟨(R u49 Z2514 49),Z6282,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,Z6983,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3719,(R Z7153 u108 108),(R u65 Z226 65)⟩,⟨(R u24 Z1188 24),(R Z4865 u72 72),Z7839,(R u24 Z1188 24)⟩,⟨Z2019,(R Z5758 u102 102),Z2019,Z2019⟩,⟨(R u49 Z2712 49),Z6574,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4032 u72 72),(R Z7269 u82 82),(R u76 Z498 76)⟩,⟨(R u26 Z1396 26),(R Z5158 u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2148,(R Z5980 u68 68),Z2148,Z2148⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R Z6743 u68 68) u108 108),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨Z714,Z4448,Z7591,Z714⟩,⟨Z1629,Z5289,Z1629,Z1629⟩,⟨Z2341,(R Z6152 u108 108),Z2341,Z2341⟩,⟨(R u127 Z3249 127),(R Z6856 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z962,(R Z4751 u72 72),(R Z7707 u108 108),Z962⟩,⟨Z1828,Z5606,Z1828,Z1828⟩,⟨(R u113 Z2536 113),Z6336,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,Z7008,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7040 u82 82),(R u65 Z30 65)⟩,⟨(R u24 Z983 24),(R Z4782 u72 72),(R Z7743 u108 108),(R u24 Z983 24)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5665,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2606 49),Z6448,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3800,(R Z7191 u82 82),(R (R Z295 u72 72) u102 102)⟩,⟨Z1287,(R Z4892 u72 72),Z1287,Z1287⟩,⟨(R u48 Z2047 48),(R Z5790 u102 102),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u127 Z2840 127),(R Z6636 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4172,(R Z7338 u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1447,(R Z5213 u102 102),Z1447,Z1447⟩,⟨(R Z2184 u108 108),(R Z6028 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3085,(R Z6768 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z747 79),Z4524,Z7639,(R u79 Z747 79)⟩,⟨Z1733,(R Z5445 u102 102),Z1733,Z1733⟩,⟨(R u48 Z2363 48),(R Z6206 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3269 63),Z6897,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,Z7100,(R u65 Z68 65)⟩,⟨Z1038,(R Z4830 u72 72),Z7769,Z1038⟩,⟨Z1923,Z5711,Z1923,Z1923⟩,⟨Z2666,Z6498,Z2666,Z2666⟩⟩,⟨⟨(R u24 Z370 24),Z3876,(R Z7234 u82 82),(R u24 Z370 24)⟩,⟨(R u26 Z1304 26),(R Z5072 u126 126),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2105,(R (R Z5816 u102 102) u126 126),Z2105,Z2105⟩,⟨(R u118 Z2899 118),Z6690,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4234,Z7394,(R u79 Z657 79)⟩,⟨Z1499,Z5251,Z1499,Z1499⟩,⟨(R Z2238 u108 108),Z6070,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3118 u108 108),(R Z6815 u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4592 u102 102),Z7670,(R u48 (R u15 Z768 15) 48)⟩,⟨Z1786,Z5470,Z1786,Z1786⟩,⟨(R u48 Z2465 48),Z6250,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3677,Z7127,(R Z162 u12 12)⟩,⟨Z1129,(R Z4851 u72 72),(R Z7808 u108 108),Z1129⟩,⟨Z1989,(R Z5737 u126 126),Z1989,Z1989⟩,⟨Z2689,Z6536,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z447 65),(R Z4000 u72 72),(R Z7254 u82 82),(R u65 Z447 65)⟩,⟨Z1370,Z5141,Z1370,Z1370⟩,⟨Z2136,Z5914,Z2136,Z2136⟩,⟨Z2965,(R Z6727 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z696,Z4350,Z7569,Z696⟩,⟨(R (R Z1549 u90 90) u126 126),Z5272,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2312,Z6106,Z2312,Z2312⟩,⟨(R Z3175 u126 126),(R Z6840 u68 68),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z938,Z4664,Z7693,Z938⟩,⟨Z1815,(R Z5498 u126 126),Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z6300,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z6988,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3735,Z7159,(R u65 Z237 65)⟩,⟨(R u24 Z1192 24),(R (R Z4869 u72 72) u102 102),Z7850,(R u24 Z1192 24)⟩,⟨Z2028,Z5766,Z2028,Z2028⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6588,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z512,(R Z4044 u72 72),(R Z7277 u82 82),Z512⟩,⟨Z1403,(R Z5163 u102 102),Z1403,Z1403⟩,⟨Z2152,(R Z5990 u68 68),Z2152,Z2152⟩,⟨(R u63 Z3024 63),(R (R Z6748 u68 68) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z718,Z4464,(R Z7600 u108 108),Z718⟩,⟨(R Z1654 u88 88),Z5295,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2345,Z6166,Z2345,Z2345⟩,⟨(R u127 Z3253 127),(R (R Z6864 u68 68) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z966,(R (R Z4759 u72 72) u102 102),Z7714,Z966⟩,⟨Z1832,Z5614,Z1832,Z1832⟩,⟨Z2541,Z6348,Z2541,Z2541⟩,⟨Z3498,Z7013,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33919 ok33919)
