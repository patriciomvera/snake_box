import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s22673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963862685005971496) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 891817740988891178) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020455122562727954) (lf 990893079265738788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3309861)) (node (node (lf 13624270987) (lf 1008926169741606956) (lf 13624270987) (lf 13624270987)) (node (lf 3020234769) (lf 5460866824533992112136) (lf 3020234769) (lf 3020234769)) (node (lf 68725987057755) (lf 101162854940728) (lf 68725987057755) (lf 68725987057755)) (lf 3162467)) (node (node (lf 116558702747794) (lf 1080987063388209224) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136281) (lf 6936642381429482881036) (lf 66524279136281) (lf 66524279136281)) (lf 7584211023) (lf 79168327221264)) (node (node (lf 8117414157133615939724) (lf 1004400583371014164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953868501719538221060) (lf 945837291111481364) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1007735) (lf 1080966172666970136))) (node (node (node (lf 1409392645) (lf 1080959575597105196) (lf 1409392645) (lf 1409392645)) (node (lf 101166412513416) (lf 105015306780722) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045589) (lf 909835981346619428) (lf 64327672045589) (lf 64327672045589)) (lf 3424567)) (node (node (lf 85771571798154) (lf 1080959575597318190) (lf 85771571798154) (lf 85771571798154)) (node (lf 102816619585683) (lf 666607519426314248) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733455517) (lf 8117477222917199183932) (lf 121510733455517) (lf 121510733455517)) (lf 3342709)) (node (node (lf 18143619751945) (lf 1004379691844468744) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064487979) (lf 76973598867468) (lf 33539064487979) (lf 33539064487979)) (lf 68727597867061) (lf 79169669464080)) (node (node (lf 1564827) (lf 122605479559188) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 7748461254658811691028) (lf 40136939708425) (lf 40136939708425)) (lf 1958079) (lf 954848888547016732))) (node (node (node (lf 11208302727) (lf 954863182198259756) (lf 11208302727) (lf 11208302727)) (node (lf 4094009387) (lf 122608834625604) (lf 4094009387) (lf 4094009387)) (node (lf 14430036119) (lf 828755794488393770) (lf 14430036119) (lf 14430036119)) (lf 3342661)) (node (node (lf 1140957193) (lf 113254932742196) (lf 1140957193) (lf 1140957193)) (node (lf 33538930286613) (lf 765686710423339016) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827031) (lf 115456506216516) (lf 1827031) (lf 1827031)) (lf 92363473387560)) (node (node (lf 12550627467) (lf 1004423672310235144) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 7453313345080875483148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2039929) (lf 92361929850904)) (node (node (lf 794657) (lf 115461539381284) (lf 794657) (lf 794657)) (node (lf 14631395466) (lf 81371645640724) (lf 14631395466) (lf 14631395466)) (lf 17248952545) (lf 1080949679992668188))) (node (node (node (lf 92918464454791) (lf 136347495497772) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780147877691534) (lf 122608834904134) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104575551798932480008470554) (lf 97864320057394) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3359063)) (node (node (lf 14161191059) (lf 1117012562409111604) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 945830694041976840) (lf 135802102669491) (lf 135802102669491)) (lf 6912794663) (lf 7822122127965194256400)) (node (node (lf 103914386186389) (lf 122604942295052) (lf 103914386186389) (lf 103914386186389)) (node (lf 16912982202) (lf 7453376395475658784780) (lf 16912982202) (lf 16912982202)) (lf 138555311210682) (lf 131948911886360)) (node (node (lf 30239724199943) (lf 122606687125542) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714383) (lf 828755793682972708) (lf 16040714383) (lf 16040714383)) (lf 3277077) (lf 1080956277062205480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150539916047970631720) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 105014769909802) (lf 57727112241161) (lf 57727112241161)) (node (lf 117661972979858) (lf 891816085010481188) (lf 117661972979858) (lf 117661972979858)) (lf 3244331)) (node (node (lf 7453250302387237781643) (lf 1135030259721961516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583670289) (lf 630578719186059272) (lf 7583670289) (lf 7583670289)) (node (lf 6241869853) (lf 8117477220718175928376) (lf 6241869853) (lf 6241869853)) (lf 3260777)) (node (node (lf 1237015) (lf 8855392031758801862734) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 666609718449569804) (lf 66524279119897) (lf 66524279119897)) (lf 16175194287) (lf 954842291477250064)) (node (node (lf 270359) (lf 122605479165972) (lf 270359) (lf 270359)) (node (lf 43435608825863) (lf 747678909788897300) (lf 43435608825863) (lf 43435608825863)) (lf 2105591) (lf 1080981565829988376))) (node (node (node (lf 4630683653) (lf 102258474123308) (lf 4630683653) (lf 4630683653)) (node (lf 32438747488267) (lf 891817741928415288) (lf 32438747488267) (lf 32438747488267)) (node (lf 14295916693) (lf 111057654333476) (lf 14295916693) (lf 14295916693)) (lf 3350935)) (node (node (lf 3154239499) (lf 837769590141796404) (lf 3154239499) (lf 3154239499)) (node (lf 12483715218) (lf 828737101985251336) (lf 12483715218) (lf 12483715218)) (node (lf 139103322218653) (lf 945859283626115132) (lf 139103322218653) (lf 139103322218653)) (lf 3449251)) (node (node (lf 10330428900450345598984) (lf 122604673597448) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399648923) (lf 765688907030675468) (lf 103916399648923) (lf 103916399648923)) (lf 13724936103172250681396) (lf 8855256889685120040976)) (node (node (lf 1826959) (lf 122606955348004) (lf 1826959) (lf 1826959)) (node (lf 1477237857281687560) (lf 846758098370002964) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 8658067553) (lf 1116978477548273692))) (node (node (node (lf 11208417415) (lf 1116992771199516716) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898317) (lf 122610311200836) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101255893) (lf 8117414162626811232298) (lf 15101255893) (lf 15101255893)) (lf 3457353)) (node (node (lf 88520417976457) (lf 131948912115764) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864341) (lf 7305739390291907379208) (lf 64325255864341) (lf 64325255864341)) (node (lf 1585337444088922144) (lf 8117477228414757322822) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 756683904919994384)) (node (node (lf 33537051025429) (lf 122604674252808) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124061) (lf 846753700323491852) (lf 4094124061) (lf 4094124061)) (lf 13872528070710259417144) (lf 92363808899096)) (node (node (lf 123156108116112) (lf 12818645028) (lf 123156108116112) (lf 123156108116112)) (node (lf 6241738765) (lf 909808496374530068) (lf 6241738765) (lf 6241738765)) (lf 3260675) (lf 9298140883638609985564))) (node (node (node (lf 92368171745412) (lf 1117005965339246636) (lf 92368171745412) (lf 92368171745412)) (node (lf 8781505959233624260750) (lf 111063493050442) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139083) (lf 990889782341763122) (lf 138003542139083) (lf 138003542139083)) (lf 3490135)) (node (node (lf 14161240211) (lf 7822257256844736544822) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 7453376393276635529224) (lf 100617327796375) (lf 100617327796375)) (lf 57731273269289) (lf 756683905188560912)) (node (node (lf 88521223348365) (lf 1004423672578670604) (lf 88521223348365) (lf 88521223348365)) (node (lf 16912982172) (lf 909804097522712588) (lf 16912982172) (lf 16912982172)) (lf 14020102025499227619388) (lf 1080959575597105176)) (node (node (lf 88859811120682653817520134) (lf 1004418176765280294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16174932113) (lf 990885382684229668) (lf 16174932113) (lf 16174932113)) (lf 3408153) (lf 783718698971414568)))) (node (node (node (node (lf 1138823) (lf 9150666016837537234984) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 105015306387506) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995625029) (lf 103361072824356) (lf 51132995625029) (lf 51132995625029)) (lf 3211569)) (node (node (lf 3020038157) (lf 819750793317351470) (lf 3020038157) (lf 3020038157)) (node (lf 925713) (lf 630578722407284744) (lf 925713) (lf 925713)) (node (lf 6510321693) (lf 891816085010546748) (lf 6510321693) (lf 6510321693)) (lf 3441009)) (node (node (lf 5838675991) (lf 8855401042256591503444) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297257) (lf 828739301008506892) (lf 136901614297257) (lf 136901614297257)) (lf 8657969257) (lf 1116971880478507024)) (node (node (lf 10551960966120767406094) (lf 1004413777510744084) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 98531217785703672605851654) (lf 7305712375291212873748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056439) (lf 756690502258327580))) (node (node (node (lf 10000375941) (lf 117653515960364) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 105015709433912) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1761367) (lf 7785480228) (lf 1761367) (lf 1761367)) (lf 3473729)) (node (node (lf 11745239183) (lf 1008906378532012084) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864371) (lf 990866690986508296) (lf 64325255864371) (lf 64325255864371)) (node (lf 1135030266232520860) (lf 909835981346619460) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3219847)) (node (node (lf 6107144219) (lf 860288693024784392) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 765688909446594572) (lf 102816351084699) (lf 102816351084699)) (lf 2023543) (lf 8855364976076177129488)) (node (node (lf 2214830097) (lf 105015977410596) (lf 2214830097) (lf 2214830097)) (node (lf 7181295691) (lf 8117414150532183326740) (lf 7181295691) (lf 7181295691)) (lf 1056889) (lf 85766739230748))) (node (node (node (lf 22541666230281) (lf 1080966172666970156) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124849165) (lf 14966227012) (lf 33538124849165) (lf 33538124849165)) (node (lf 136354475983060) (lf 891806191687614506) (lf 136354475983060) (lf 136354475983060)) (lf 3490125)) (node (node (lf 720655664502898824) (lf 1117005965339246644) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987297813) (lf 7305757404690416893960) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843361) (lf 990907373722501202) (lf 1843361) (lf 1843361)) (lf 954842291477086224)) (node (node (lf 51131384569877) (lf 122604942032908) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094074909) (lf 8117414146134136815628) (lf 4094074909) (lf 4094074909)) (lf 140754200477880) (lf 3490021400)) (node (node (lf 417827) (lf 1004396186532397094) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 990873289667346452) (lf 1695823) (lf 1695823)) (lf 3178761) (lf 819747494782402600))) (node (node (node (lf 2885787659) (lf 1008922871206674476) (lf 2885787659) (lf 2885787659)) (node (lf 7583686701) (lf 122609640210514) (lf 7583686701) (lf 7583686701)) (node (lf 138003407790235) (lf 8117414170323392626744) (lf 138003407790235) (lf 138003407790235)) (lf 3318163)) (node (node (lf 46731190542357) (lf 8855364996966898057270) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 8117513223126915891208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13282196226605860044840) (lf 756683907067609104)) (node (node (lf 121508719763613) (lf 122604942688268) (lf 121508719763613) (lf 121508719763613)) (node (lf 499769) (lf 990868890815528972) (lf 499769) (lf 499769)) (lf 16980599005) (lf 117653515960344)) (node (node (lf 100617059360903) (lf 122606687420454) (lf 100617059360903) (lf 100617059360903)) (node (lf 16107815056) (lf 846774590507466788) (lf 16107815056) (lf 16107815056)) (lf 3522841) (lf 9297942731852075089960)))) (node (node (node (node (lf 872488965) (lf 837765192095219756) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 945860937054306354) (lf 7046766601) (lf 7046766601)) (node (lf 46734814781461) (lf 115454224400420) (lf 46734814781461) (lf 46734814781461)) (lf 3277107)) (node (node (lf 86321394720901) (lf 1080959575597154350) (lf 86321394720901) (lf 86321394720901)) (node (lf 32439284424723) (lf 666607516205088776) (lf 32439284424723) (lf 32439284424723)) (node (lf 8389369885) (lf 103361072889916) (lf 8389369885) (lf 8389369885)) (lf 3539313)) (node (node (lf 12282159239) (lf 9150666042126304673878) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 909804095509135372) (lf 136351858475176) (lf 136351858475176)) (lf 7852679251) (lf 8264925050528321617936)) (node (node (lf 1564833) (lf 1004423673115541524) (lf 1564833) (lf 1564833)) (node (lf 13826056326) (lf 6936804515414115024916) (lf 13826056326) (lf 13826056326)) (lf 2023663) (lf 819740897712635932))) (node (node (node (lf 2617434119) (lf 136347495333932) (lf 2617434119) (lf 2617434119)) (node (lf 11678343306) (lf 105015977771068) (lf 11678343306) (lf 11678343306)) (node (lf 14430134471) (lf 91266444984358) (lf 14430134471) (lf 14430134471)) (lf 3178821)) (node (node (lf 11745222791) (lf 102259413696564) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 747672311913824264) (lf 29140480991253) (lf 29140480991253)) (node (lf 778327) (lf 990902974870536260) (lf 778327) (lf 778327)) (lf 3359103)) (node (node (lf 12550643867) (lf 891817738707189768) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 801717707270930444) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16712130775) (lf 9298239956233342550032)) (node (node (lf 270361) (lf 108864469516324) (lf 270361) (lf 270361)) (node (lf 120410416439435) (lf 909808493555908628) (lf 120410416439435) (lf 120410416439435)) (lf 17249050873) (lf 8855256896282189807644))) (node (node (node (lf 79791760605864921497911300) (lf 117653516124204) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328842320922066958) (lf 1004418178912763974) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16644833494) (lf 846774591044419634) (lf 16644833494) (lf 16644833494)) (lf 3162451)) (node (node (lf 5570453523) (lf 1135023662652096564) (lf 5570453523) (lf 5570453523)) (node (lf 11437512781245968695318) (lf 846751503716155400) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 843811) (lf 6198808649475800924176)) (node (node (lf 85837127663781805736280076) (lf 860288693293219852) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 945832893065232396) (lf 8389107741) (lf 8389107741)) (lf 8255135803) (lf 116553870049304)) (node (node (lf 10773132748219717271556) (lf 1004403883113906214) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16040714443) (lf 91264028819492) (lf 16040714443) (lf 16040714443)) (lf 3293453) (lf 954855485616783400))) (node (node (node (lf 10403029131) (lf 1008923970718318636) (lf 10403029131) (lf 10403029131)) (node (lf 385041) (lf 120959097798748) (lf 385041) (lf 385041)) (node (lf 9224371956933029609626) (lf 909828284765208632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3473761)) (node (node (lf 83418980840616371656237060) (lf 8855364999165921312826) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136309) (lf 74774576168968) (lf 66524279136309) (lf 66524279136309)) (lf 7181262891) (lf 8855193839290336739344)) (node (node (lf 121508719730829) (lf 1004393986301149204) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 828743699055018004) (lf 581699) (lf 581699)) (lf 16980353213) (lf 100060390408216)) (node (node (lf 100067236438150) (lf 860288695306485802) (lf 100067236438150) (lf 100067236438150)) (node (lf 1728595) (lf 97864319909924) (lf 1728595) (lf 1728595)) (lf 3178789) (lf 1080956277062271016))))) (node (node (node (node (node (lf 90117) (lf 1080956277062434856) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 1004411579963850794) (lf 3825541159) (lf 3825541159)) (node (lf 120410953392339) (lf 101162049536036) (lf 120410953392339) (lf 120410953392339)) (lf 3326245)) (node (node (lf 11476885643) (lf 1080983764853276716) (lf 11476885643) (lf 11476885643)) (node (lf 7583670313) (lf 630578717038575624) (lf 7583670313) (lf 7583670313)) (node (lf 53332555816989) (lf 8117459206319666413624) (lf 53332555816989) (lf 53332555816989)) (lf 3342691)) (node (node (lf 116558232961156) (lf 1135030259721961544) (lf 116558232961156) (lf 116558232961156)) (node (lf 3825639465) (lf 666609715228344332) (lf 3825639465) (lf 3825639465)) (lf 7584210991) (lf 819734300642869264)) (node (node (lf 8117414155484147122316) (lf 860290892853379092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 990873288056274964) (lf 1630279) (lf 1630279)) (lf 974959) (lf 131948912115736))) (node (node (node (lf 2483134469) (lf 1116988373152940076) (lf 2483134469) (lf 2483134469)) (node (lf 12349415560) (lf 122607492825138) (lf 12349415560) (lf 12349415560)) (node (lf 64327135043605) (lf 108858631045156) (lf 64327135043605) (lf 64327135043605)) (lf 3506487)) (node (node (lf 85771370446980) (lf 8855392014166615818286) (lf 85771370446980) (lf 85771370446980)) (node (lf 102266796662930) (lf 747672307484622856) (lf 102266796662930) (lf 102266796662930)) (node (lf 139103053766813) (lf 909830485801779260) (lf 139103053766813) (lf 139103053766813)) (lf 3252619)) (node (node (lf 10330320810210796666888) (lf 860268901815189512) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 67624059232307) (lf 6936723446222775697420) (lf 67624059232307) (lf 67624059232307)) (lf 66528305913909) (lf 954842291477315600)) (node (node (lf 1826971) (lf 105014500835364) (lf 1826971) (lf 1826971)) (node (lf 57729259986953) (lf 8117396136133673811988) (lf 57729259986953) (lf 57729259986953)) (lf 9445859000902036996286) (lf 963856087935975452))) (node (node (node (lf 13355786375) (lf 963870381587218476) (lf 13355786375) (lf 13355786375)) (node (lf 3020251149) (lf 122609103093828) (lf 3020251149) (lf 3020251149)) (node (lf 16577650839) (lf 846770192997908522) (lf 16577650839) (lf 16577650839)) (lf 3162439)) (node (node (lf 10035172900632860393480) (lf 117653516124212) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 801715508247674888) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827023) (lf 120953259130948) (lf 1827023) (lf 1827023)) (lf 4832198691)) (node (node (lf 14698111115) (lf 105012488110088) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 8117396131735627300876) (lf 1548349) (lf 1548349)) (lf 66528306077753) (lf 783718697226534936)) (node (node (lf 10805813393) (lf 122609640030244) (lf 10805813393) (lf 10805813393)) (node (lf 119860593516682) (lf 8117459186528457113620) (lf 119860593516682) (lf 119860593516682)) (lf 3162371) (lf 1134992876326420508))) (node (node (node (lf 92918464454789) (lf 138546787188780) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260774) (lf 108864469893190) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357961242) (lf 891810590539431986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408215)) (node (node (lf 12013723795) (lf 1117015860944044084) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 990866690986770440) (lf 101717107859607) (lf 101717107859607)) (lf 66528037642343) (lf 8264843985735028801552)) (node (node (lf 103914386186381) (lf 1004411577950584844) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150198940) (lf 8117459182130410602508) (lf 138551150198940) (lf 138551150198940)) (lf 2072701) (lf 136347495268376)) (node (node (lf 56628540203047) (lf 1004411579695415334) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 846770192460890148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3293461) (lf 1116985074618040360)))) (node (node (node (node (lf 1106053) (lf 9298113868637915480104) (lf 1106053) (lf 1106053)) (node (lf 3825541157) (lf 860288695843356722) (lf 3825541157) (lf 3825541157)) (node (lf 119860996235410) (lf 909830483788398628) (lf 119860996235410) (lf 119860996235410)) (lf 3457325)) (node (node (lf 1155085) (lf 1117024657037197356) (lf 1155085) (lf 1155085)) (node (lf 335889) (lf 7305541231908302716936) (lf 335889) (lf 335889)) (node (lf 6510321749) (lf 945857084602859576) (lf 6510321749) (lf 6510321749)) (lf 3309929)) (node (node (lf 1677910035) (lf 8855401038958056620110) (lf 1677910035) (lf 1677910035)) (node (lf 3825541145) (lf 747674506507878412) (lf 3825541145) (lf 3825541145)) (lf 16040714415) (lf 963849490866208784)) (node (node (lf 270351) (lf 891817739512496148) (lf 270351) (lf 270351)) (node (lf 56630687899719) (lf 765693308298412052) (lf 56630687899719) (lf 56630687899719)) (lf 2105583) (lf 1080983764853276696))) (node (node (node (lf 4630814725) (lf 4832264236) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 1004411580903374904) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510330785941) (lf 990907372917112868) (lf 121510330785941) (lf 121510330785941)) (lf 3375425)) (node (node (lf 5301985295) (lf 100060390408244) (lf 5301985295) (lf 5301985295)) (node (lf 102266796662930) (lf 846751500763168776) (lf 102266796662930) (lf 102266796662930)) (node (lf 139103053717661) (lf 990895279094595644) (lf 139103053717661) (lf 139103053717661)) (lf 3506553)) (node (node (lf 10330428900450345582600) (lf 860278797419986952) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001394393267) (lf 7305676342096147333132) (lf 138001394393267) (lf 138001394393267)) (lf 13724918087124272185396) (lf 954842291477479440)) (node (node (lf 8191210140627507527822) (lf 105015306240036) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477237857281671176) (lf 7305757411287486660628) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 1056893) (lf 1134992876326191132))) (node (node (node (lf 13355901063) (lf 1135007169977434156) (lf 13355901063) (lf 13355901063)) (node (lf 4094009381) (lf 12818645060) (lf 4094009381) (lf 4094009381)) (node (lf 16711868629) (lf 846770195413827626) (lf 16711868629) (lf 16711868629)) (lf 3490121)) (node (node (lf 9731940489) (lf 136347495497780) (lf 9731940489) (lf 9731940489)) (node (lf 33538661720085) (lf 828737105206640648) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843421) (lf 990900777458040902) (lf 1843421) (lf 1843421)) (lf 79167790186512)) (node (node (lf 33537319477269) (lf 860268902083624972) (lf 33537319477269) (lf 33537319477269)) (node (lf 8389107771) (lf 7305757406889440149516) (lf 8389107771) (lf 8389107771)) (lf 13872528070710125199416) (lf 1080956277062172696)) (node (node (lf 303139) (lf 14966128676) (lf 303139) (lf 303139)) (node (lf 6241689613) (lf 8117513229723985657876) (lf 6241689613) (lf 6241689613)) (lf 3285391) (lf 8855446047466539712540))) (node (node (node (lf 92368641532038) (lf 1135020364117164076) (lf 92368641532038) (lf 92368641532038)) (node (lf 3154485289) (lf 122609103339594) (lf 3154485289) (lf 3154485289)) (node (lf 121510733373595) (lf 97864320352306) (lf 121510733373595) (lf 121510733373595)) (lf 3539287)) (node (node (lf 14161436819) (lf 8855274924974350483510) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 891787500795248648) (lf 135801968418983) (lf 135801968418983)) (lf 66528037642313) (lf 6420223621556246741008)) (node (node (lf 103914654638229) (lf 105012756545548) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 909804098328018956) (lf 1564859) (lf 1564859)) (lf 114852675792889672658288700) (lf 100059182432280)) (node (node (lf 100617059377319) (lf 990896932522786854) (lf 100617059377319) (lf 100617059377319)) (node (lf 16175079569) (lf 93465468026916) (lf 16175079569) (lf 16175079569)) (lf 3424537) (lf 7822203205952626606120)))) (node (node (node (node (lf 1204359) (lf 9298275998224501112872) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 122607492431922) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045651) (lf 103361878130724) (lf 64327672045651) (lf 64327672045651)) (lf 3244337)) (node (node (lf 3020136461) (lf 837765192095268910) (lf 3020136461) (lf 3020136461)) (node (lf 11216124825265393434640) (lf 666607514057605128) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 68725987057693) (lf 909830483788464188) (lf 68725987057693) (lf 68725987057693)) (lf 3457393)) (node (node (lf 5838921751) (lf 8855446078252865290324) (lf 5838921751) (lf 5838921751)) (node (lf 12416630952) (lf 846753699786424332) (lf 12416630952) (lf 12416630952)) (lf 1657395039200723048) (lf 1134986279256424464)) (node (node (lf 1319067) (lf 945860935041040404) (lf 1319067) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 7748434233061047418900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056431) (lf 8855193845887406506012))) (node (node (node (lf 1105927) (lf 119852807651372) (lf 1105927) (lf 1105927)) (node (lf 102816082649227) (lf 105015977476156) (lf 102816082649227) (lf 102816082649227)) (node (lf 12617996332616565440534) (lf 801732000922091558) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3506497)) (node (node (lf 13892722831) (lf 1080963973643681844) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834789) (lf 74773770305544) (lf 33538661834789) (lf 33538661834789)) (node (lf 1135030266232471708) (lf 990900775847247940) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3391869)) (node (node (lf 6107389979) (lf 860290892048072712) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 765688910251900940) (lf 138001260109995) (lf 138001260109995)) (lf 8121147479) (lf 8855391997673941401616)) (node (node (lf 270365) (lf 122608163455012) (lf 270365) (lf 270365)) (node (lf 6107521035) (lf 846758100785922068) (lf 6107521035) (lf 6107521035)) (lf 8657969249) (lf 1080949679992504348))) (node (node (node (lf 40133852274697) (lf 1135009369000722476) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068316684945203691532) (lf 909835989198389318) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15034138836) (lf 6936804531906789441586) (lf 15034138836) (lf 15034138836)) (lf 3359055)) (node (node (lf 1204243) (lf 981901273039798324) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 7453331357280361742344) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 990907374527807570) (lf 876647) (lf 876647)) (lf 1008885487810838544)) (node (node (lf 51131384569869) (lf 1004393985764278284) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107765) (lf 846753702739410956) (lf 8389107765) (lf 8389107765)) (lf 2056315) (lf 100059182366744)) (node (node (lf 88253503491431971867082756) (lf 860285396503117862) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12322920488879339945998) (lf 81371645935636) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3211529) (lf 837761893560320040))) (node (node (node (lf 5033271307) (lf 1080980466318344236) (lf 5033271307) (lf 5033271307)) (node (lf 385065) (lf 122609640308818) (lf 385065) (lf 385065)) (node (lf 9224371956933029675210) (lf 846777891995222072) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375457)) (node (node (lf 46732801155093) (lf 8855401025763917086774) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 945830696323792904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13282160193960348811304) (lf 7822176171160722800656)) (node (node (lf 103914386137229) (lf 105013292859412) (lf 103914386137229) (lf 103914386137229)) (node (lf 466977) (lf 990868891620835340) (lf 466977) (lf 466977)) (lf 16980598973) (lf 123151745187864)) (node (node (lf 819750800968704134) (lf 105014501474342) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131956429406352) (lf 97861098684452) (lf 131956429406352) (lf 131956429406352)) (lf 3391773) (lf 819747494782468136)))) (node (node (node (node (lf 1409359877) (lf 95662343831596) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 990896933328093234) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158293) (lf 120952453627940) (lf 64327135158293) (lf 64327135158293)) (lf 3309875)) (node (node (lf 702640716170477700) (lf 1116988373152989230) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878470707) (lf 7305577260705321746440) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103322218715) (lf 103361878196284) (lf 139103322218715) (lf 139103322218715)) (lf 3178869)) (node (node (lf 14429642887) (lf 9150666047623862812768) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475176) (lf 945832893064970252) (lf 136351858475176) (lf 136351858475176)) (lf 7852679219) (lf 8855220860888101011472)) (node (node (lf 1826977) (lf 105013293416468) (lf 1826977) (lf 1826977)) (node (lf 14362927238) (lf 828743699860488212) (lf 14362927238) (lf 14362927238)) (lf 2023647) (lf 837755296490553372))) (node (node (node (lf 4765048839) (lf 138546787024940) (lf 4765048839) (lf 4765048839)) (node (lf 12483649674) (lf 105015977869372) (lf 12483649674) (lf 12483649674)) (node (lf 16577650899) (lf 909818391173873702) (lf 16577650899) (lf 16577650899)) (lf 3195205)) (node (node (lf 13892706439) (lf 954865381221548084) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412517) (lf 6936741458422261956616) (lf 64324987412517) (lf 64324987412517)) (node (lf 778319) (lf 111057654333508) (lf 778319) (lf 778319)) (lf 3383707)) (node (node (lf 14698127515) (lf 1004411577682149384) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 6936804511016068513804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16712130743) (lf 85764859985944)) (node (node (lf 6509830169) (lf 122608834625572) (lf 6509830169) (lf 6509830169)) (node (lf 14631420107) (lf 945837291111743508) (lf 14631420107) (lf 14631420107)) (lf 17249050865) (lf 837755297430192156))) (node (node (node (lf 79791760605869319544422404) (lf 119852807815212) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218744414351) (lf 990900782491205702) (lf 96218744414351) (lf 96218744414351)) (node (lf 16644833492) (lf 7453331380370105925682) (lf 16644833492) (lf 16644833492)) (lf 3277139)) (node (node (lf 10134659219) (lf 1080981565829988404) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968597014) (lf 846751504521461768) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 13060808272824844697634) (lf 702640709660016656)) (node (node (lf 85837127663780156267462668) (lf 860290892316508172) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 990868890010025996) (lf 68723570810909) (lf 68723570810909)) (lf 16980599003) (lf 117653515894808)) (node (node (lf 10773132750418740527108) (lf 860290894061338662) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893197967) (lf 909818389160312868) (lf 13893197967) (lf 13893197967)) (lf 3457297) (lf 963862685005742120))) (node (node (node (lf 11476770955) (lf 1080981565829988396) (lf 11476770955) (lf 11476770955)) (node (lf 925743) (lf 122610311397468) (lf 925743) (lf 925743)) (node (lf 9224371956382669815962) (lf 945857082321043512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490145)) (node (node (lf 117108525670547) (lf 1080980466318344264) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655849) (lf 666609713080860684) (lf 3825655849) (lf 3825655849)) (lf 2072817) (lf 9150341744470226436112)) (node (node (lf 6936696433977169445004) (lf 860280997248581652) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 846758097832935444) (lf 614467) (lf 614467)) (lf 1153060609606779068) (lf 1008906378532012056)) (node (node (lf 1384489) (lf 860290894329774122) (lf 1384489) (lf 1384489)) (node (lf 50033618231379) (lf 846777889042399268) (lf 50033618231379) (lf 50033618231379)) (lf 3195173) (lf 1116985074618105896))))) (node (node (node (node (node (lf 155653) (lf 8855364989270316662824) (lf 155653) (lf 155653)) (node (lf 2751782921) (lf 1004423674591936554) (lf 2751782921) (lf 2751782921)) (node (lf 119861130461395) (lf 101162854842404) (lf 119861130461395) (lf 119861130461395)) (lf 3162407)) (node (node (lf 13624369291) (lf 1080987063388209196) (lf 13624369291) (lf 13624369291)) (node (lf 368657) (lf 6272523563778688778248) (lf 368657) (lf 368657)) (node (lf 6241869909) (lf 891813888269008952) (lf 6241869909) (lf 6241869909)) (lf 3178857)) (node (node (lf 954848892909928580) (lf 1117024657037197384) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825639449) (lf 7305577262904345001996) (lf 3825639449) (lf 3825639449)) (lf 7449731119) (lf 79169669398544)) (node (node (lf 8117414157133615890572) (lf 1004406080929234964) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47834058006599) (lf 81370840072212) (lf 47834058006599) (lf 47834058006599)) (lf 14093889000144529899614) (lf 1080977167783411736))) (node (node (node (lf 4630618117) (lf 1135002771930857516) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 860290895269298232) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509764628) (lf 108859436351524) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3522871)) (node (node (lf 85771571798148) (lf 8855446057362144362542) (lf 85771571798148) (lf 85771571798148)) (node (lf 12483739827) (lf 765686706262540296) (lf 12483739827) (lf 12483739827)) (node (lf 139103322218709) (lf 909830486607085628) (lf 139103322218709) (lf 139103322218709)) (lf 3375481)) (node (node (lf 10330428900450345598996) (lf 1004384089891045384) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11584825526706189451290) (lf 747674510937079820) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 68727329169461) (lf 1080943082922737680)) (node (node (lf 1237135) (lf 122606686879780) (lf 1237135) (lf 1237135)) (node (lf 57729259970569) (lf 828743702276407316) (lf 57729259970569) (lf 57729259970569)) (lf 2105473) (lf 1008892084880769052))) (node (node (node (lf 11208351879) (lf 1008906378532012076) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 122609640030276) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804116164759) (lf 7305757423382114566186) (lf 135804116164759) (lf 135804116164759)) (lf 3342663)) (node (node (lf 9731956877) (lf 119852807815220) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 6936804508817045258248) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843297) (lf 120954064437316) (lf 1843297) (lf 1843297)) (lf 113254932578339)) (node (node (lf 14698373275) (lf 122604674154504) (lf 14698373275) (lf 14698373275)) (node (lf 4094124085) (lf 828739304229896204) (lf 4094124085) (lf 4094124085)) (lf 13872528070710259515448) (lf 92362466721816)) (node (node (lf 15100813469) (lf 120959097602084) (lf 15100813469) (lf 15100813469)) (node (lf 6241738821) (lf 891794097059708948) (lf 6241738821) (lf 6241738821)) (lf 3187075) (lf 8855364982673246896156))) (node (node (node (lf 79174032212100) (lf 954876376337989676) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071961176664260750) (lf 122608835002438) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357895706) (lf 909824989048946738) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424599)) (node (node (lf 14161207443) (lf 1135030259721961524) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 74773770567688) (lf 135802102669479) (lf 135802102669479)) (lf 66527500755017) (lf 8855139796094808195088)) (node (node (lf 121506572230797) (lf 1004413776973873164) (lf 121506572230797) (lf 121506572230797)) (node (lf 138551150198940) (lf 891789699013197836) (lf 138551150198940) (lf 138551150198940)) (lf 68727329235005) (lf 138546786959384)) (node (node (lf 88859811120685952419553314) (lf 1004413778718703654) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16175079631) (lf 93463052107812) (lf 16175079631) (lf 16175079631)) (lf 3326229) (lf 1134999473395957800)))) (node (node (node (node (lf 1138821) (lf 8855401018067335692328) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 860290894866645042) (lf 2751766537) (lf 2751766537)) (node (lf 119861130453138) (lf 945859281344233508) (lf 119861130453138) (lf 119861130453138)) (lf 3359023)) (node (node (lf 1140957195) (lf 1135039055815114796) (lf 1140957195) (lf 1140957195)) (node (lf 925737) (lf 7453115184498247565320) (lf 925737) (lf 925737)) (node (lf 68725987057749) (lf 990893080071340088) (lf 68725987057749) (lf 68725987057749)) (lf 3342697)) (node (node (lf 1677910023) (lf 8855419053356566134862) (lf 1677910023) (lf 1677910023)) (node (lf 8120639529) (lf 765688905285795852) (lf 8120639529) (lf 8120639529)) (lf 131957436039342) (lf 1008885487811002384)) (node (node (lf 221207) (lf 1004411578487455764) (lf 221207) (lf 221207)) (node (lf 47833655336967) (lf 6936777493816350752788) (lf 47833655336967) (lf 47833655336967)) (lf 2105567) (lf 1080987063388209176))) (node (node (node (lf 9463472261) (lf 113254932578348) (lf 9463472261) (lf 9463472261)) (node (lf 58827026554891) (lf 990896933730746424) (lf 58827026554891) (lf 58827026554891)) (node (lf 14832803989) (lf 115456506216484) (lf 14832803989) (lf 14832803989)) (lf 3408193)) (node (node (lf 9731956875) (lf 954863182198259764) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286643) (lf 74771354386440) (lf 33538930286643) (lf 33538930286643)) (node (lf 1135030266232520916) (lf 990895279899902012) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3539321)) (node (node (lf 1269787) (lf 1004393985495842824) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 7453250294686092181516) (lf 103916399583387) (lf 103916399583387)) (lf 13724936101522781667380) (lf 1080943082922901520)) (node (node (lf 1318945) (lf 122607492284452) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 7453331363877431509012) (lf 1663051) (lf 1663051)) (lf 8658034801) (lf 819740897712701468))) (node (node (node (lf 13356032135) (lf 102259413696556) (lf 13356032135) (lf 13356032135)) (node (lf 3020201997) (lf 14966128708) (lf 3020201997) (lf 3020201997)) (node (lf 16711950551) (lf 891806189405896746) (lf 16711950551) (lf 16711950551)) (lf 3539273)) (node (node (lf 10805715085) (lf 138546787188788) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299813) (lf 828737106011947016) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101304993) (lf 108859436630086) (lf 15101304993) (lf 15101304993)) (lf 783705503086870544)) (node (node (lf 33537050976269) (lf 1004384090159480844) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 7453331359479384997900) (lf 68723570860061) (lf 68723570860061)) (lf 16712130745) (lf 1116985074618007576)) (node (node (lf 319523) (lf 12818743332) (lf 319523) (lf 319523)) (node (lf 182525104832524) (lf 945837293393559572) (lf 182525104832524) (lf 182525104832524)) (lf 3293443) (lf 783718697226567720))) (node (node (node (lf 92368641532036) (lf 963886874261880876) (lf 92368641532036) (lf 92368641532036)) (node (lf 385069) (lf 990907379560972370) (lf 385069) (lf 385069)) (node (lf 138003407855819) (lf 846777889579302968) (lf 138003407855819) (lf 138003407855819)) (lf 3359067)) (node (node (lf 1220629) (lf 963870381587365942) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 8117477194329896861704) (lf 135801968320663) (lf 135801968320663)) (lf 66527500509225) (lf 756683905725431824)) (node (node (lf 103914654638221) (lf 122604942589964) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564855) (lf 8117513225325939146764) (lf 1564855) (lf 1564855)) (lf 14020102025499227422780) (lf 4832264216)) (node (node (lf 96218610196615) (lf 1004423674323501094) (lf 96218610196615) (lf 96218610196615)) (node (lf 16107962574) (lf 93466273333284) (lf 16107962574) (lf 16107962574)) (lf 3473689) (lf 8264925063722461151272)))) (node (node (node (node (lf 1204363) (lf 95661001654316) (lf 1204363) (lf 1204363)) (node (lf 3825541129) (lf 891817741525762098) (lf 3825541129) (lf 3825541129)) (node (lf 51132995624981) (lf 108856349327396) (lf 51132995624981) (lf 51132995624981)) (lf 3162419)) (node (node (lf 80999653353768227677749252) (lf 95662343880750) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 6567707497755597504520) (lf 1466419) (lf 1466419)) (node (lf 8389369941) (lf 945859281344299068) (lf 8389369941) (lf 8389369941)) (lf 3482023)) (node (node (lf 12282159251) (lf 9150666041026793046100) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475176) (lf 76970377641996) (lf 136351858475176) (lf 136351858475176)) (lf 1974511) (lf 783705504831881232)) (node (node (lf 1319063) (lf 1004418175557320724) (lf 1319063) (lf 1319063)) (node (lf 14362984647) (lf 801722104512135188) (lf 14362984647) (lf 14362984647)) (lf 2056415) (lf 783712100156801052))) (node (node (node (lf 2617319431) (lf 123151745187884) (lf 2617319431) (lf 2617319431)) (node (lf 102266259726474) (lf 1004411581171810364) (lf 102266259726474) (lf 102266259726474)) (node (lf 12618104422856248672278) (lf 828753597881057318) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522881)) (node (node (lf 11745222795) (lf 1116992771199516724) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 74774575611912) (lf 33538661834773) (lf 33538661834773)) (node (lf 794719) (lf 108858631045188) (lf 794719) (lf 794719)) (lf 3416479)) (node (node (lf 10537361555) (lf 105012487815176) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 6936777489418304241676) (lf 138001260109979) (lf 138001260109979)) (lf 8121147447) (lf 8855401004873196158992)) (node (node (lf 6509830173) (lf 12818350116) (lf 6509830173) (lf 6509830173)) (node (lf 58829979607051) (lf 846758101591228436) (lf 58829979607051) (lf 58829979607051)) (lf 1056881) (lf 1116978477548339228))) (node (node (node (lf 40134926016521) (lf 113254932742188) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 1004413780866187334) (lf 1433647) (lf 1433647)) (node (lf 136354475983060) (lf 828760192534904882) (lf 136354475983060) (lf 136354475983060)) (lf 3440975)) (node (node (lf 3422724115) (lf 1008922871206674484) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 7748479262460251439112) (lf 31339772796967) (lf 31339772796967)) (node (lf 942183) (lf 115456506396754) (lf 942183) (lf 942183)) (lf 1080943082922508304)) (node (node (lf 85835946946058649289785356) (lf 860280996711710732) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094009373) (lf 846753703544717324) (lf 4094009373) (lf 4094009373)) (lf 8389615707) (lf 4832198680)) (node (node (lf 10773132750418941878306) (lf 1004400584578973734) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12322920488879339913230) (lf 828753594659684388) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3293449) (lf 92363808931880))) (node (node (node (lf 5033517067) (lf 1117009263874179116) (lf 5033517067) (lf 5033517067)) (node (lf 3154452497) (lf 120959097700444) (lf 3154452497) (lf 3154452497)) (node (lf 8191345281055680184474) (lf 846777892800528440) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3408225)) (node (node (lf 46732801187861) (lf 8855446061760190873654) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 990866691792273416) (lf 1515577) (lf 1515577)) (lf 13282196222757367775272) (lf 7895963147455695224848)) (node (node (lf 121506572181645) (lf 122605478903828) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441222253529727008) (lf 765693303332306964) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 17249050845) (lf 131948911951896)) (node (node (lf 95668787273862) (lf 122606687518758) (lf 95668787273862) (lf 95668787273862)) (node (lf 131956429406352) (lf 891810587452260388) (lf 131956429406352) (lf 131956429406352)) (lf 3473693) (lf 92363808997416)))) (node (node (node (node (lf 2483101701) (lf 954858784151683116) (lf 2483101701) (lf 2483101701)) (node (lf 12349415590) (lf 1004423675128807474) (lf 12349415590) (lf 12349415590)) (node (lf 64327672045637) (lf 6979878948) (lf 64327672045637) (lf 64327672045637)) (lf 3326259)) (node (node (lf 702640716170477700) (lf 7822239238048180518958) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 7748299118475156291592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709890977949) (lf 8117459208518689669180) (lf 123709890977949) (lf 123709890977949)) (lf 3277173)) (node (node (lf 14429905047) (lf 9298240000213807661152) (lf 14429905047) (lf 14429905047)) (node (lf 16644513960) (lf 990868890009763852) (lf 16644513960) (lf 16644513960)) (lf 7718199347) (lf 9150368766067990708240)) (node (node (lf 1269911) (lf 122605479460884) (lf 1269911) (lf 1269911)) (node (lf 117661570228358) (lf 7305739396888977145876) (lf 117661570228358) (lf 117661570228358)) (lf 2023615) (lf 85766739165212))) (node (node (node (lf 9597689991) (lf 837769590141796396) (lf 9597689991) (lf 9597689991)) (node (lf 102266259726474) (lf 122608163913788) (lf 102266259726474) (lf 102266259726474)) (node (lf 14430134423) (lf 801734199945347114) (lf 14430134423) (lf 14430134423)) (lf 3260741)) (node (node (lf 13892968591) (lf 1008908577555300404) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 765686708007419912) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843423) (lf 990907372917112900) (lf 1843423) (lf 1843423)) (lf 3506559)) (node (node (lf 12550627475) (lf 1004413776705437704) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 828739301813977100) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577650871) (lf 85765396856856)) (node (node (lf 270353) (lf 111063492804644) (lf 270353) (lf 270353)) (node (lf 119860593516682) (lf 990873288056537108) (lf 119860593516682) (lf 119860593516682)) (lf 17249050849) (lf 8855274910680699322396))) (node (node (node (lf 79791760605869320014209030) (lf 123151745351724) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 131403384971431) (lf 1004423676470984774) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 846774594265645106) (lf 1794139) (lf 1794139)) (lf 3424597)) (node (node (lf 10403094675) (lf 1117010363385823284) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 891787497708224520) (lf 101717107957927) (lf 101717107957927)) (lf 7047274567) (lf 702640710196887568)) (node (node (lf 85837127663781805736230924) (lf 1004406080392364044) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 76972793823244) (lf 139100906021021) (lf 139100906021021)) (lf 16980598971) (lf 119852807585816)) (node (node (lf 1368103) (lf 1004406082137194534) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 91266444738596) (lf 16040714439) (lf 16040714439)) (lf 3490065) (lf 981877083783659560))) (node (node (node (lf 13624254603) (lf 1117010363385823276) (lf 13624254603) (lf 13624254603)) (node (lf 7583686673) (lf 12818743400) (lf 7583686673) (lf 7583686673)) (node (lf 1810525) (lf 990893079265837112) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 117108525670533) (lf 1080981565829988424) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655833) (lf 6272559594774731063308) (lf 3825655833) (lf 3825655833)) (lf 2064624) (lf 9297915697060171284496)) (node (node (lf 8117288054694580748428) (lf 1004396185324437524) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 81368424153108) (lf 680003) (lf 680003)) (lf 1056891) (lf 1080963973643681816)) (node (node (lf 2751782949) (lf 105014769516586) (lf 2751782949) (lf 2751782949)) (node (lf 102158438020456222141603906) (lf 101159633616932) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3227941) (lf 9150404808059149271080))))) (node (node (node (node (node (lf 548869) (lf 8855392010868080934952) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 105014769811498) (lf 7046766631) (lf 7046766631)) (node (lf 981902380739747986) (lf 103358656905252) (lf 981902380739747986) (lf 981902380739747986)) (lf 3162411)) (node (node (lf 13624500363) (lf 1117015860944044076) (lf 13624500363) (lf 13624500363)) (node (lf 925741) (lf 6936606350433440595976) (lf 925741) (lf 925741)) (node (lf 8389369947) (lf 891813889074315320) (lf 8389369947) (lf 8389369947)) (lf 3211625)) (node (node (lf 116558702747780) (lf 1135039055815114824) (lf 116558702747780) (lf 116558702747780)) (node (lf 8120639541) (lf 666609717644263436) (lf 8120639541) (lf 8120639541)) (lf 16175194319) (lf 927820693310373904)) (node (node (lf 270363) (lf 105013293121556) (lf 270363) (lf 270363)) (node (lf 56630151028807) (lf 81371645378580) (lf 56630151028807) (lf 56630151028807)) (lf 2105595) (lf 1080980466318344216))) (node (node (node (lf 2483200005) (lf 100059182432300) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 105015709040696) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832804051) (lf 990902974870536228) (lf 14832804051) (lf 14832804051)) (lf 3522875)) (node (node (lf 5301739535) (lf 9150666020136072118318) (lf 5301739535) (lf 5301739535)) (node (lf 12215279762) (lf 801715503818375176) (lf 12215279762) (lf 12215279762)) (node (lf 123709890928797) (lf 945859282820808764) (lf 123709890928797) (lf 123709890928797)) (lf 3424633)) (node (node (lf 10330428896601853558792) (lf 105012487553032) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399648939) (lf 6936741460621285212172) (lf 103916399648939) (lf 103916399648939)) (lf 13724936103172250681428) (lf 1116971880478572560)) (node (node (lf 1564815) (lf 105014769303588) (lf 1564815) (lf 1564815)) (node (lf 1477220814650114056) (lf 828743703081713684) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8658067577) (lf 1080949679992438812))) (node (node (node (lf 13355835527) (lf 1080963973643681836) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 120959097602116) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 7453331375972059414570) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424585)) (node (node (lf 9731956873) (lf 123151745351732) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864357) (lf 828737102790721544) (lf 64325255864357) (lf 64325255864357)) (node (lf 12987084341976450695200) (lf 7785480260) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 702640708586242064)) (node (node (lf 1286173) (lf 105012488208392) (lf 1286173) (lf 1286173)) (node (lf 4094124077) (lf 828739305035202572) (lf 4094124077) (lf 4094124077)) (lf 13872496543863466164280) (lf 819747494782369816)) (node (node (lf 15100813457) (lf 122610311200804) (lf 15100813457) (lf 15100813457)) (node (lf 5033730061) (lf 891794097865015316) (lf 5033730061) (lf 5033730061)) (lf 3219847) (lf 8855401011470265925660))) (node (node (node (lf 756683911430455428) (lf 1080977167783411756) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664227982) (lf 1004423676739420234) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439179) (lf 945853786067976242) (lf 121510733439179) (lf 121510733439179)) (lf 3473751)) (node (node (lf 12013756563) (lf 1117024657037197364) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 74774575874056) (lf 135802102669463) (lf 135802102669463)) (lf 66527500754985) (lf 9297861653864642740240)) (node (node (lf 121508719730843) (lf 1004418175020449804) (lf 121508719730843) (lf 121508719730843)) (node (lf 138551150198940) (lf 7748542315054057996300) (lf 138551150198940) (lf 138551150198940)) (lf 14020102025499227619420) (lf 95662343831576)) (node (node (lf 88859811084653856798556166) (lf 945860936248999974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101190289) (lf 891806189405683748) (lf 15101190289) (lf 15101190289)) (lf 3375385) (lf 783718697629237288)))) (node (node (node (node (lf 1204357) (lf 8855446054063609479208) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 1004406082942500914) (lf 7046766629) (lf 7046766629)) (node (lf 1744981) (lf 990895278289027108) (lf 1744981) (lf 1744981)) (lf 3178801)) (node (node (lf 1946296333) (lf 1135043453861691436) (lf 1946296333) (lf 1946296333)) (node (lf 7583637521) (lf 630578721601978376) (lf 7583637521) (lf 7583637521)) (node (lf 8389402717) (lf 990893080876646456) (lf 8389402717) (lf 8389402717)) (lf 3285391)) (node (node (lf 3691192343) (lf 9150666037728258162766) (lf 3691192343) (lf 3691192343)) (node (lf 8120639513) (lf 801717702841630732) (lf 8120639513) (lf 8120639513)) (lf 1974385) (lf 1080943082922672144)) (node (node (lf 188431) (lf 909832138022010900) (lf 188431) (lf 188431)) (node (lf 98531217821735768226848834) (lf 801722102096216084) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 2105535) (lf 1117024657037197336))) (node (node (node (lf 10000343173) (lf 116553870114860) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 105015709335608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960574963860) (lf 120954064437284) (lf 120960574963860) (lf 120960574963860)) (lf 3440961)) (node (node (lf 9731956871) (lf 963870381587218484) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 891787497707962376) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008927827197329564) (lf 103361878491196) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3187075)) (node (node (lf 3959660571) (lf 860285394489851912) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 8117333081340843999244) (lf 138001394393259) (lf 138001394393259)) (lf 13724936103172250435636) (lf 1134986279256653840)) (node (node (lf 2214830105) (lf 105015708942372) (lf 2214830105) (lf 2214830105)) (node (lf 6107553867) (lf 7748479269057321205780) (lf 6107553867) (lf 6107553867)) (lf 8658034785) (lf 837755296490618908))) (node (node (node (lf 1122313) (lf 954865381221548076) (lf 1122313) (lf 1122313)) (node (lf 4094009357) (lf 12818743364) (lf 4094009357) (lf 4094009357)) (node (lf 16711950549) (lf 93465468239914) (lf 16711950549) (lf 16711950549)) (lf 3162443)) (node (node (lf 10805715081) (lf 1080977167783411764) (lf 10805715081) (lf 10805715081)) (node (lf 64325524299797) (lf 846751501300236296) (lf 64325524299797) (lf 64325524299797)) (node (lf 2105569) (lf 990902975675990090) (lf 2105569) (lf 2105569)) (lf 79168327057424)) (node (node (lf 51129237020685) (lf 105012755988492) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094074925) (lf 7748479264659274694668) (lf 4094074925) (lf 4094074925)) (lf 17249018041) (lf 95660598984728)) (node (node (lf 352291) (lf 14966226980) (lf 352291) (lf 352291)) (node (lf 182525104783372) (lf 990873288862040084) (lf 182525104783372) (lf 182525104783372)) (lf 3326211) (lf 92362466754600))) (node (node (node (lf 1138699) (lf 981901273039798316) (lf 1138699) (lf 1138699)) (node (lf 3154485265) (lf 1004423677276291154) (lf 3154485265) (lf 3154485265)) (node (lf 138003407855771) (lf 7305757431078695960632) (lf 138003407855771) (lf 138003407855771)) (lf 3391835)) (node (node (lf 29139004497941) (lf 1080963973643829302) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 909801898499457032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13282196226605860044872) (lf 6715371526736136437776)) (node (node (lf 121506840682637) (lf 105012756643852) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 945832895347048460) (lf 1564847) (lf 1564847)) (lf 14020102025498824769596) (lf 116553870114840)) (node (node (lf 100616656707719) (lf 105014501376038) (lf 100616656707719) (lf 100616656707719)) (node (lf 15034073232) (lf 828760191729549348) (lf 15034073232) (lf 15034073232)) (lf 3490073) (lf 8855220874082240544808)))) (node (node (node (node (lf 80273610948740) (lf 819750793317302316) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046897705) (lf 1004411580500721714) (lf 7046897705) (lf 7046897705)) (node (lf 64327135158341) (lf 111055641018404) (lf 64327135158341) (lf 64327135158341)) (lf 3227955)) (node (node (lf 86321394720907) (lf 954858784151732270) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284441139) (lf 6936642379230459625480) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241820701) (lf 990895278289092668) (lf 6241820701) (lf 6241820701)) (lf 3506545)) (node (node (lf 14429642899) (lf 8855419057754612645974) (lf 14429642899) (lf 14429642899)) (node (lf 16644513974) (lf 891789696731217932) (lf 16644513974) (lf 16644513974)) (lf 2105585) (lf 7822203192758487072784)) (node (node (lf 1319055) (lf 990896931314827284) (lf 1319055) (lf 1319055)) (node (lf 117661570228358) (lf 801722105317441556) (lf 117661570228358) (lf 117661570228358)) (lf 2056383) (lf 85765396987932))) (node (node (node (lf 4764803079) (lf 131948911951916) (lf 4764803079) (lf 4764803079)) (node (lf 12483674283) (lf 1004423675799896124) (lf 12483674283) (lf 12483674283)) (node (lf 12618104422856248573974) (lf 846767993974652966) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3547567)) (node (node (lf 13892706443) (lf 1135007169977434164) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 6789149491433807593480) (lf 64325524299827) (lf 64325524299827)) (node (lf 778331) (lf 108859436351556) (lf 778331) (lf 778331)) (lf 3506557)) (node (node (lf 10537361547) (lf 122604673859592) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 8117369110137863028748) (lf 138001260044443) (lf 138001260044443)) (lf 7986667575) (lf 9150666003643397701648)) (node (node (lf 2214797329) (lf 14965833764) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 891794094777991188) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1056865) (lf 1134992876326256668))) (node (node (node (lf 40134926082057) (lf 116553870278700) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154468903) (lf 945864786217418822) (lf 3154468903) (lf 3154468903)) (node (lf 16644751572) (lf 828760195756130354) (lf 16644751572) (lf 16644751572)) (lf 3457359)) (node (node (lf 5570207763) (lf 1080980466318344244) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 8117414143935113560072) (lf 30239992635415) (lf 30239992635415)) (node (lf 843843) (lf 120954064535644) (lf 843843) (lf 843843)) (lf 1116971880478343184)) (node (node (lf 85837127663781805736280084) (lf 860285394758287372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 891789696731480076) (lf 8389107757) (lf 8389107757)) (lf 8255266907) (lf 113254932512792)) (node (node (lf 10773096719422698307588) (lf 860288695038050342) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893198023) (lf 846767993437601828) (lf 13893198023) (lf 13893198023)) (lf 3326217) (lf 927833887449907240))) (node (node (node (lf 9597722763) (lf 1135023662652096556) (lf 9597722763) (lf 9597722763)) (node (lf 7583686697) (lf 122610311299164) (lf 7583686697) (lf 7583686697)) (node (lf 9224371956933029675162) (lf 891813885987291192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440993)) (node (node (lf 83418980840616371454885892) (lf 9150666024534118629430) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825655861) (lf 990866692597579784) (lf 3825655861) (lf 3825655861)) (lf 13282196226605859799080) (lf 8264898028930557345808)) (node (node (lf 121508719730837) (lf 860278798225293332) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 801722100888141844) (lf 565315) (lf 565315)) (lf 17249050813) (lf 136347495333912)) (node (node (lf 100066833784966) (lf 860285396771553322) (lf 100066833784966) (lf 100066833784966)) (node (lf 16107962512) (lf 97863514603556) (lf 16107962512) (lf 16107962512)) (lf 3522847) (lf 954855485616848936)))) (node (node (node (node (lf 4630585349) (lf 1008901980485435436) (lf 4630585349) (lf 4630585349)) (node (lf 11342758024) (lf 105015306682418) (lf 11342758024) (lf 11342758024)) (node (lf 51132995510293) (lf 7785185316) (lf 51132995510293) (lf 51132995510293)) (lf 3359031)) (node (node (lf 79174300680324) (lf 8855256906177794457646) (lf 79174300680324) (lf 79174300680324)) (node (lf 92487031319405306755432466) (lf 666607518621007880) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103053766869) (lf 891816087292264508) (lf 139103053766869) (lf 139103053766869)) (lf 3309941)) (node (node (lf 963870385950048390) (lf 12818743391) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 76972793561100) (lf 1531963) (lf 1531963)) (lf 68727597867093) (lf 819734300642934800)) (node (node (lf 1269903) (lf 105013293514772) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 7453313349478921994260) (lf 57729259987013) (lf 57729259987013)) (lf 1958111) (lf 927827290380140572))) (node (node (node (lf 10134560903) (lf 100060390408236) (lf 10134560903) (lf 10134560903)) (node (lf 3020251173) (lf 108864469516356) (lf 3020251173) (lf 3020251173)) (node (lf 16577650887) (lf 6936804527508742930474) (lf 16577650887) (lf 16577650887)) (lf 3293509)) (node (node (lf 1187857) (lf 1135009369000722484) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 7305676339897124077576) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827035) (lf 115455700910148) (lf 1827035) (lf 1827035)) (lf 92361929850915)) (node (node (lf 14698111123) (lf 1004418174752014344) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 7305739392490930634764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 136356019486902) (lf 1080949679992307736)) (node (node (lf 6509830161) (lf 122609103093796) (lf 6509830161) (lf 6509830161)) (node (lf 13826089098) (lf 81370840334356) (lf 13826089098) (lf 13826089098)) (lf 17249018097) (lf 1008892084880998428))) (node (node (node (lf 79791760605869320014209028) (lf 131948912115756) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 131403384938639) (lf 108864469794886) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398278219) (lf 891810587452407858) (lf 51133398278219) (lf 51133398278219)) (lf 3490133)) (node (node (lf 12013707411) (lf 1008926169741606964) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 909801896486141960) (lf 101717107957911) (lf 101717107957911)) (lf 7047274535) (lf 702640711539064848)) (node (node (lf 86322065875085) (lf 105012756250636) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685099164) (lf 76973599129612) (lf 12685099164) (lf 12685099164)) (lf 16846119099) (lf 123151745122328)) (node (node (lf 30239724216359) (lf 105014501081126) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893165199) (lf 801734195516096548) (lf 13893165199) (lf 13893165199)) (lf 3178773) (lf 1008898681950535720))) (node (node (node (lf 11476787339) (lf 1135024762163740716) (lf 11476787339) (lf 11476787339)) (node (lf 368681) (lf 14966227048) (lf 368681) (lf 368681)) (node (lf 6510321755) (lf 101162049634360) (lf 6510321755) (lf 6510321755)) (lf 3539297)) (node (node (lf 85771907383428) (lf 1080983764853276744) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 6789068428839538032652) (lf 8120639543) (lf 8120639543)) (lf 1957999) (lf 783705503087034384)) (node (node (lf 8117414157133615939732) (lf 860285395295158292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5704851525) (lf 891794094777729044) (lf 5704851525) (lf 5704851525)) (lf 1056887) (lf 1116992771199516696)) (node (node (lf 22542605918217) (lf 122606955561002) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438002440724053245970) (lf 891813885987192868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3260709) (lf 954855485617012776))))))
set_option maxRecDepth 524288 in
private def p22673 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29433a8d629b0b07646c1c6030c8111961d784649b030dd435c81289aff02ac1ea4d7d8abe11ea6b3c3850a6e044c21b4d5f8062027269dc109035534ce02081f48adb16a4247856c9a3f04ec23c4d1d828a157c23c45dd8bba18ca669c7fb04fe20e233dc6330cf61322470c0b104c91dfe05886b48d7b156c23c45018a020e141ea46bb8c6a1a622f4c0a50bd11ae62f7863287530e141d446b58a1209922fac50b04c9176e2ed85f48adb12d42b686b38cde19d2358c66f0ad91abe09d88e08d5300f401f81aa8d4b16a424984b48d47142413146278c4e19fa34ec0eb05511a562f581288d270dbc6b3409b8062026a347c01d1a391a0e18086a4896f12fc6af4133896e04ca33ec01f1a7519c6669877e8cbf13e469946378052347a0e9c1cb03a508c60e78230845f073c11743b786f60eda1c7c379071d0e4e1bc839283d307340f441e5839a07920f3c1cd03cd07660e581d883ab072c0ea41db8396076a14fc1d1053d0ffe1be83fe87230de41c843fd86fa0ff2230c4b708c1119625b846487a712ec1e941918c6e064231ac6370c69189e31b86268c4b18dc31245f18c6e17c2328c67d0cbd192e33e86508bbb19f42ee46298cfa192a2f7c67d0bdd002631480088c0718a430145d78c52175a30ec6290c39170e33885c28bb319c42ec46818d2a1a4a32bc6950cad192634a86488c171a54305465d8d521972332c6a90cc9191e35486468cdf1ad4359466d8d6a19ba2e6c6bb0b99198635d866c8cb31aec33046538d76194a30fc6bb0c3d184e347869c8c231a8c30945f78d62184226dc6af09b512e635784b88b9f1abc32c45858d7a16122e6c6b90b09136e34084da8b931a0c26d41918bee0642004c5cf0011170e2e68008898f172400444b98b860022231c4b708c510d625c8434886712e42194437897210da1eac4bb07a910061be8400896b12d42634d7b8382358a6aec36b1ab9041e25f81069a8f0dac6a34d7980860e6267bc36f19ed33b62518cec84c70dbc131426986de09a21f1c4c307c511ce25f847285e30db417842f386da0bca1a0c36b06810cee1b5833a86730dac19c4ce380fe338a223c4c1088d0bbe1b682ee88f712fc23d4477897e11da23ac4bf08e911e625f84789a0b0db46824d77824a35d633b85eb8d5217aa6b9c029070135c631186698cfa19a2310c6a90c4135be2958d6d870218fc34f4d6b885a04026b4c5e30d3d359e2d1825f03550e76026839c9acb02e405a801687030ddc1c04d63896a16dc2634d6186de02c467b4cbd883632f26afc143015a06aa099c1330ab20fec2314d5d8aba0cea5c0cb8118322df420a8c1a899312d42644d5b826a005a6acc6770d4f1aa43534cd3861a0c3c17f87468ffb2f44662841919a51dfe3fe877e9aaf2684539841914a132a65da8ca90832326a6aac0eb0811354e5a78b0108322d2219ec36b06791ff618582fd0ff91dfe3bf82fb0e99354626084bd08a9353e15580170466050419f4d4d808207da6a5c4bf0982101214ec1d10539352607084089a8f157419e4b819a8e2e042088b829a8f107c20c8c2a9a8b1a2c2eac6710ba90cfe1b5833e9a870dac2ae833e9a8304e40c04d3f810e08ea69ec5a70a4215aa133c36f04cd34ee1d2838099cb339469d82fd061e22d269dcce50eee0bfc3b5463f8ce218fa2f1c6710bc52bde32085e58c521792578caf115ee105c5714d398b560dd269bc4c309820e7269ac269010202f41df4d3380ea08ba30ac6af0c2934c6075840c8ba7174c31d4d2f85ba33aa696c07d077934ae2608119002e04d40d5460d8d7618322f9c675014b1ad42f940a1814200340524d2980fa0efa693c07d07813496319867b8cfa19ea691c0310cb6005a690c4bf06d6157c2d1418581d60a9a0c1c1830326061268fc2bd0846035407b4d1d83fe346e0eb8d1980b2345e2fd85d38d62174a68ac0cb0139344e2ae85a29a23198435d85e69a1f084c0eb4d0d8af213f2685c20f047e075a684c1cb059a09140ed409b8136057c0b481aa9a0f0cb40d54d058a7a04741774d0380220034680c0cb00c933fe20d80d701ed33f607b85ff0bc31a3c2f04cfb822214cc094854919f317bc33e86aa99ef142413346a5821e14d416d85490c3e1aec35241078ab611da080c107001e0402036c07b013501ae036800b00d533d632d80fe8d0f021c1df465b81ba036c0d546058cb61812132c36f04c9193e261850b07c5190e357864e8b8b1714321465b8d5e1a12303c6af0c0d172e2e5865a800f001c00084dd0721171e2e3868699e713d426a85268c33172c30c426186de098230bc6af0c09182630b86a30c1133c60708429020933be33c85db8d2a176a08cc1170236005a08ac119022a005a676c55b027611da675c04d03ed33a606f82a699cf0184031801699cb0c1c17b83050efd338e12d8234991306540ce818098f331e463e83c7191131e61e483cb18f1338609b813b0781337e0cb819f0301315e16e831683af072c0eb4c53855a315c6294b35966a2c4c15d8b5498af337c60982af18b90ab662b82c3055a0afc5fc4cdf85620b1c5f84c5398a6315e62b82b7059a2fba62bcc050566315a629cbfb18a60aec63a4cdd808a01240d54cdb80620412540ccdb1502006400e8afa9503336c54980231501336e00d8021004e2a0a66cc1c106e9) (ReplayFast.packedGroup 6 0xe4402c83d1076203044de8d29129d0d8e1588df90b1e0db42ce836f06c6297c51f8a6306ee00ac1c985511c4a24e410981d90c0218fc33e840f082e108c52b898b03f203840058102872737e41b686950a860c5c514436386c60e4c4a1836d19ca0c5c5174943872629f46f98a1f0a3600ac2c7859d0a8215447128943006e0e8418a81fb03b218042ff85d50c7e184c02c83810a520304207841d0846158c4b58a75133605d44bb439386da0e4c44a8541126224d60fd8312926300ac70e81d8912b0db418b4393873e137401583790b1e0db42ce85510d2a22544988037042607642fc86010b8a18fc1c9867d0862103c67284551462132c20e8a2c9263251c2a18930912b00ac6f881fb03b217ec2e384f30a1e0dbc44a43638b1e16745258a4f06c624d47128a270aa2149e2a1869486c713741b68213003a0e8c0ec85fb0b8e13d42a08ce5062e289a158cdf30562388452742b19be637e41b68a0b139226e44d5839f056226bc7128927003e273428d82bd056e25cc4d883630ac615e44e2841d070218f43098e090a4d0d8e1b5836285630ac44e6436386c605dc0b989c50796253a505ca0b1c460acc15c82af1c2d38a620783809c4f002c00981029c4b086c6f84e179c4a00ac6fc8a6314fa28ec4cf8a3109ba0e7c18a821b128e00dc70b8381081e04040bb817314f20f2c4b74e2583f60db41078313145d388e6f98a20941700ac6f98df905760b1c5058a15143e0e7c18a81fb1c4618042fd863f0b8e0e042918e049c47342c4e989f6862b0db418a4e21936a387e15d8a109c3b17ec2e38e048e4f1c9c0ec4e1b802607e270cc0cb09960fda70bc36d0c8218ec2eb86030b8e016c0ec84f50612150418b8a308b0b19a42c24e15803a0aec0ec4e139b3213ca708c541062e282a707c4b91c1717e40ec4d179a2e075a700c5c30c0137e61b6836f1beb01340fc4ded802207e24f9c06513df004404e49eb87ae1a1a4f3c4671a4d277e21c860980860e6a002c1470ac60d92001c003000a08c4304829e93b70dac1b78e0a93af0bf442449d386d60dbc11b49a382e60d7a448c891134525de26584b29257005408148919be6274c6fa8890915737e40ec489193ae37cc4e9889103f60db44f789df0056076430085ff0c7e184c45583a512560c5c2a089f30a3614ac211840f082e25dc4f3802f1c0122ae1b5836d070222ac45c840f053627cc211841d12ee27ac080831702ee15044ed8ded0a51336e0ba8cda9c1b35c46ee4e0b80f608d2704c541062d381e1d184dd006e0e4a702c39f09ba13d2701c4391a91225644a827b1191380607081029bff22ac17e876c93af0db44eb8ce51bf7163c2ce85509bf314ac6fbc6130bfd22464d18df906da37dc3f9836f11210c566fd8314912309cc4484df786da0c4c6fb89d71bfb0bec17e87449bf7163c1b6859d062615426fccdf31bea274a6fbcdf313a6268c6fac2bb13e537ce1b5836d054937c61b6836f03e701040f94def86a634e26f6c353069622e26f5c61f0c55360e6c181d69bd32f941cf8be69bcf132c1f743d381560f4a6f2c1450abe11da2b5c5a90ad5378e05680af002d37862db8ddf837e13226eec53702260b6a6edc1110a6610d26eccdbd01452aa65548219041a300a554cacb041e2aa2312c4c91baa189433f4d2380f6348a6e6c3011b99375e4238dd58602043c29a82da9ba704742234dd18a6615126e7c10f0222210a6e6c10f1b85372e07480e50355372620184588f93123c248847f0f91371e0c08d41026e08ea6e2c00d002201a26e1c5af1b1706ec6c54dc1801600440514dbf83720d4c2d5830506e936f61b58139035536ee0298da4916b044c45a4db982d6196a6dbc07b0471367e1ae8d9e9b6b04e46a34db3895207146a04db1817207c41334daf87e2232e28588ca9b5b17d41f84da380a604a2352c1b50d49364601780649b1f098411981149acf0a846b248e78cae19e2471c13501f605f2359c0df054515ae25a86b30ad52376206842e91a304440298385014e04a42f386530cb2368c1ea48cb817a099a45ac53705b117a600980fe82ab17a40aa46559b1e195244dc1eb04c609842cc81a505e117d605e85f49073196c08147fb805e1aa400b47b5809611041cd477781be040a393cd8307011a5639388e707d60fa447188cb11a216dc0e0883904da09fc44d87fb06de02c467b81ed03d622d46c887b503861a5404b80991a5623746b386af8cb219cc26446958e4e36443da81c311ce20e4136889b016233dc13f87fb03d622d41f588e3038216dc35780d10eee339425a810f0d2a19da6c8c8e70e4e20e4136889b016233dc13f87fb03d60fac47181c10b6e12441aa8d91096936ae0f882a1002d36a609a813719cd369e04c8d2a99a704d409b80168d5f334c23e847f0d5d369608781289b47160c21b4da181c60ba41534d9f8272350a6bac4c91aea04aa6cec56309f9366e1d783d38a0a0f4a6ccc5c70bf5365e02180648d5f1abc0c04d938b260cfa669c8e719a61c9c1f588e3107209b444d80b119ee07ac6c988e70e4e0fac4718d95838216dc2644d938b6e0d0c6c8c67f0c6a339466c4d898cde18b2358c6b10c59239e6c488e69b1f199421b4695809e1a526c6c1bf00a6362e2648d750251362614388389b0f08ec130472790720a14393415982b2)) (q (ReplayFast.packedGroup 6 0x25ca4c1c02b12a125fe4bd892312d225cc207842d070200a44a6497b897e130c1dd4973897a12fc2bc84ac9297130426183a5073e24844b1894780860e5a497c4c1098638144b1839d12a6137c27a83a5072e010c4904923878a0f2c4b2491f8abe051419f48e9891e15146ac84b4917b01341cd48b98b76344a45bc03b03cd22a645482bb057a2a4a454ca9505a22a9a44ec3270475225e6cc81d69127143c30ec4cb07d90ede2a785a2869b116c16a85bf0b450b5e25684b3027611ea16ac45b0a72114a14cc4dd074600dc1c8422985ba07da0f2c4dd074613d20f1c3e70731078616e82a683bf14f46e941db87ae0e6400883be83230d746d9414b8046007454441498062041407cc015014502a60fe81d6800b0d946f981df03c60014015840f06d606640d0836d0452076c0548a0d138a28844b986010bfe178c30980f91c2e22a40bf84ab069622da07cca0d12fe103c0c880f9143233fc28c81e481f328344bf814b141a25fc20780f906da0d2c0a4419186d620a20a5c151076d052617e8e110a5d02a6015840f11220dac1b78299133e28ec48f80d512e618042f180f7028e05440a581491c2e29e416b834911260d640f088bf015212940c888bd0cfe358a14cc89106d60dbc14c898313b618744bd42998a3600ac448836d01aa0a644b985f90bfe1854309829d0a560b542a0831714490a6606a851b00560a644b941db845200ac4ab894b12b627244b780d503b6146c14cc5f90c0217fc30a85e30c260a7c31b81e5869a14b2002c36503be103c6f981e512ae252c4b7851b05720354002889083cb0d940f181df081e37cc114829903ca22e450f41e593b622441b781e5141208fc12b88148c871ab42a241e581aa0794448429984520a644cd43b7884e286a114c89d12fe0b4451041e383be0d946f981e312bd079628d800583fa00120f1ca111122261c0f182d5144e0ae401389731422261c15c840f06da17fc3098a4f062e146c4a341e3912207f401382b901aa22441db81e483bf078c0ef8229130d117628d81d9053a18542fc41e59c16185c30a81e484530d94114895f149e1084523817911d10ede4ed8a3e8453257c1148df314220ae41b788968453276c113c9fd04ae2242002c027000a07620efc1e306ca37cc113894b076e37cc4ab822912aa035415c802b06ee22441b6836f115a225c0ef81d919e217e2114c0d505720edc448836b06da0dbc45688bb0452225a1dbc42312dd089e11389b1044e26ac49183b7083e266a1dbc2271356248c1db842314f90ede4488997113a267c0fe8417132600ac44881d913ce17e426984e10c86262c21c839507360f44009840708ba119c4c78075076d248e448820109be248c4978997133e279e01583771122073428d82bb082e07644c985f909b613e44f3898e925f10744cf4923883e108c474817914f123a61b5835e844f276c113897b13b627dc15c88e8800b0dac30085ff0bc6184c07b80050a5923a61b7889704da20ba113c227112225fc51082d106de095c44b48b992fe2884168802b06ee224410081d90c0218fc1c0867d073e24bc52f8a14844f227411f8226853300ac44882011b0a22e2113c22711220dac1b7884f103a0a64114c22903c122e61bb867d14ae248a44ec2bb0572267a0f0c02b06ee07340ef81e11c1d089e1b5836d06de23a444e822710810a6e06c851d0801078e1b28df3117228cc4ad802b141a260c15c89730bf20ddc4ed89fb03c6108c51d41e3912207341b5836d06de22b445d88970536078a45cc3651be606640d088b912ae05ec15989c9149533c644881cd06d60dbc0f084b900de08f2525c36b139b20a41a48796939309144e9895491730d946f988b91be62844159889106d60dbc4ed89fd0c3b0c8430e49c5848a276c4fb49c184fa079a4b9cd97112122e61b588b9138225fc15988bb064225ca4e0c36b059622ec1a3882e917322e44d8c97f0846288245cc8b9135725cc2118a4a92e7276c4bd48b985660c841b5837f11711ab631a86ac86cb37cc1b289b1135625cc15b89cc92e70dac1b289b11be626ac4a789db134e0c84448836f0c3b095c44945e1853e18742e443659be626ac4da894f06d60d944d1897286cb253c4e080d50bc21a7c4e6851b057a0d922f0c5e3139a0dac31b814706bd0d96014836b0a5a158c1b2814702f203dc4e285e10c7a0e041e289bd00fa27241df839f07ae26e24e0ce2113820dac67889c502f20d7a678c41f12e600c46784e21882e273270bc36b06da22a41a487ac99e305cc67841e583ca135414e45df8972177a704c61703cd37f60078015013d37e6008809e93e700b44f94df1801e08ae00a809c83c7078c11584da9b2f07f40ec4d01805a340252bc02d0056224410081d90c0218fc1c0839f14ae262a52fc02d14af032c6cb4a4b93b6282251fc25713f928c602c8d4509e528be26e84f2945b01046c84a0b82e6028a4bbc4cb02fd251e2a0852a92870b1c0ec45d3803e0e042e9805892731c0413c881491230ac4448492784f21f323f9c0cb1b210e4e67c812486c7143c27942b186c60ac41c989b4876337f43f9439393920db44e683930d2a150c18b89ae872737cc4d589cd0a3607444e4858f06da16742a08551062637e44dc8e25124e00dc00f839f09ba0ddc0fd8e050d0a1a2c2e284db0baa) (q (ReplayFast.packedGroup 6 0xaec15c8bc692db2e441688c6292a7254c63582d11729254e15d82b917a5253665b82bb18bd24ee26180b3035524b60dc81249157044c29b82f7052e10d46b888b488d7021423583c08d5f01ec11d45cb836a055a2cac5af1ba10a7628d829c89cf16bc0dd86af1bb50d9e16882bd13590a6e1cf8d728463009c67e81d884030b140ec41a9846213e44e489e9035227d420b89e0835308c427c897312a626941b389c913d201b44fa851909ce27841cf82011ade0e042a0863913ce173c4f6869f13ca06a414d89d489cf27d411884f912e6254c4d2836700da27641088543126227821b3c03113ea0aec16689d513ba037c4a64231941a01b44f0839f04020e0431e86130c82179411889e906ce27b44fa84e705a22692273c519097a27da1b3c9e1078a25ec4f24231941a01b44f08201073e278426084bf1a62275425e89f5057a146c4c98d6e840300ac4d2406d80da01d626084c3148d01b6504899d09ce080400e823109b201b416882c706ce06a403a4231881e172c118837d09ce0804300863f0cfa16522e5c99d098212fc69883670b96103c6a545cb89ce08041098e150bfe184c15d851b097a13044e545958982130c4d844339c1a10ca274c4ed0a55139e4e28a41138a13544c784e5878e25ec52a44d5897a130c2e54407883614aa001c4df09ba13544bc800306ce0aec4ce400389be1374001820109ca2714203400394220e94273800309ba137c4ce84d505a225e21b3c4c109860d9a273c4dd09be139603a899d09aa0b1c4bc44d589aa284226cc21303b1135626e84df09ca1354211899c89ab137426f899d09ca00a44bc84d509b1139626e84df09aa13e44bc89c9005608c44ce841709b313646b7838109ce361226cc4d509ca13a445544d79bee0762203c9e3043601041144367942e0e744ea42318982130c4f4839d14b1080626084c312760e7449640758982130c515839d13b101b61098e14800706a427c8973001212fc26c84d709be13744bc899d131e349c513800313c6275469b80330022010c100892d003a38542fc86010baa18fc02c80bf00da274403a84b901b227a42038e29142101b60188595034608ec03681730679000e01880090b2a13040d184c3073a000c03d823b14160cf2001c4dd142e0aec25f8d27144e1354269859503460d04501807506ce28d419082450462000c30385f91a110d9e25e84bf02e60d9c2bc896d047e20cc41a84830f2d263e26084c3131d06a627c81a905ba33a24bec21b1a99248e30b85d084030804109892c835306a427c892312fa2642491c9731245264606f8595034600c407f8173067e0aa24bec9731b6e248a393c02b0e4d25e626084c3149525360b980fe8353167c0d482668c8b175c32244f9801213e451d898889f3268453884bf12e62534693899106f600244ba81cb12f22624015897d070218e432084db0c0613e24bec40f082e352c4ca44f989f225f403d823b041e076415d82cd13020c9c4c24a71898212fc28c851b132a34c44c046898a561a242784a6b82ea12f425f842d095d29860bb81009247248c4b04a5d854e0d0252bc305024a178635c83748a3b036428e85e08d1f00d43474a3b94760e7c4c6497392f625ca50ac023049a083c0eb497392e628542168a08949b137c01a820903cd10ae21584069497137c26e8a47934a0e744dd4a3f873e0e0250aca15132128ee26084c3074a0e5c0218924942b0f1c4c449798982130c26f84dd12f20e744c6497392e60f2c50a4a278982130c26f84dd13ca0e7452a4a25874a084c27a4a1b8bce286632c8436942b0f245214a118982130c26f84dd136327841ce8a40898f0dec14d80d9098d267626084c313ea0e74532497394ce0f1c524496d8982130c26f84dd128b27b41ce8a5c8537117c14d46a181be0aa234fc4bf098634b21c8c03b09c20e42004c4bd097e29fc526897b14d60f141e38a7712da00244d884af095a051c0ba8563133a00a44b983b31a9629c21d9c519129633fa004ca4d12f629ac1e28a7714fe12f4260840f142a26744b9842714e214644e58a15133a29344bd8a6b078a29dc5088945084e29c406b8a7f0a32007c20783770d361a7c35085cf0c7e10041c083b30742002250aca4d12f629ac1e2842d14ed2846526897b14d6130c25e83c712da172e06583ee898f172c2634a0d881e282625e84c108a500260048a6093f735642a449f7897e33fc29689c1828e27024f3c42d1aa1272e4c9852a939310a420340098982130c1ce839713e200cc0e680089363108c20b89b11339271626084c3128d25ce16889ca833712f40cd81a3097e12bc4b9817a878712fc2618087078527062b184b09363101c53849839b1215a24bfc4c1097e34c24b3c4bd098211624a5cd690a5924be12b81e68d13184c344492392da252c491897f125e253401489b107021904301897112ba0b3c0ec8950925f2704203896712da25fc4a584bd098225c44c18417070218ec2e3892f0a821152203c4c1097e101a4e0c96d124625744a5840f085a10a44b4897112ce159428c8983070218f4309852d059a25424d8c42312e1101e07084069247248c4bfc20f12a1248e4c1894b12fe25ec32089230c0625a44c5894d12e225444d5c2d103b1266e27989c100b1265e25e84c11327150422c498f92c60e744a9498b885a) (ReplayFast.packedGroup 6 0x19340944e8599f204a2741c21b03be047417980eb0d3a08cc6734e818b66362a73fc75305ee1d4273ec30505fa209a411c8231c4a1d8c0f58e229cf716dc5fa4e659cca087a428c343067621426e4cdc908b539e665881cf1899208e18788229cef09ec40f464d8be2193273ac145027a102a33dc81f0f2a070433d834306920cfc40c4e73803a27941d180371a3139c60948cf90a8939be3878279104139b608e82f0950b2a1459583a3166129862168a609cd716b43414e6980560762704ce090bf11a5e00980648c5318a434b470785221c1a6eac7551baa20fa5c8c4eb172133be00e802b157906fe0df84c919de030a45bc4e1116d399e41b80f310e539960f583169c870a443814e3d83660d6469c4e0b8372382c439844f0892222c67d887a9c1706e41bf83ab0c9a18d42f88375024e0d0c07680f103061e9a454ce3d01a106263f78d9b0fc1061e4548aa105722b0a0aec0b10b42167c0e180970132058c1ae81ab031236046c3415b82b6061c0ae41f1804e075a0c4c5a10b3e04546de81ab1b0e04d40f880168257152c35585ef024f04ac0c4812682af06340ab45f3889e0402144c5930b3e162c2cc8e0b0d2509de24986a50be6057213ac7d505121bc2135c26b04ee1f8438782751041317e7218c5f0fc20a2c3874e63873202e41304e619c2e013428583989cbf0a1c4824e5d88b6116421384469cb704f46734e55805a39540168a7704c1080e10b820317b939662d88bf49c8b0a1c7224d81809207da55bcd811596081c55b4d818432081461a481184fe2042612c789070a1e125fac1b91b012dd615e8b7496ff30945bf82bd17e939361438e4c9caf01f404f4271850a1cda135c26b051209c414186ea9c870a1c7214e55816a027a727c2871c9d1fbe14387ee9ca70a1c13f88029ca30e8c58b4e4f84da228271ac14506811fbe13f826d0fdd385e02681f495472a8c1038ab29c17012471a4deb816a382a6c7c4df149a18142794ab591522ad2575c5b1037237aa489cd8512251c6e088810f11e51be60cf8e1704c10a065758af9073e2b9a135c2810df209ac38d428184de0a043f74bcf90060a043964bc381e62bc45e183a3179d359e6b381a51b1d359e2d0859f0b3206ac6b382f28e4b0a143924e4d850a1cb2725c1ad0cf5392613688a49c8f09b444c4e45850a09b438d4e43850a09fc37c4e418bd6188435382d9024a0af42a24e3f8a160fb271ec1c707d938ee0dd84c8851f07e400580491c5e24ea13ecd75060a36ca13bc27d04ee0a3c37f422b806208aa71cc10f1b1538de28583f09c6b0b8c0fb4e33818a16842cf83a118460f7471983950a1a2a542208d070d5d09f6374827d0f99376e0dc83750cf618bc6fb85eb0c42049415e80f31bb538ce1ee8e31809a0e62717c07902c6028a716c28d0fa938ae148870494e300345384e298faa0a3c3824e2584f61d3a2e9c0370ba537ae6ea8deb06e9208e13d82fd104607ac4244e2385fe1d4a710c27b104538563eb8e150fa9385e19680831b0d38561c287da9c2306e433d4e0f851a1d02706c5a10b3e0a9c152832901c606aa705c07b04c1380e224870a9bef04440878843089a21126edcddb089e113442088b510d9376e4228871116a112c43c4dd99aee13226ebc2f50d2a0c4413d88270ea2205408781b90a160dd433d882d0c5e20d4332844d105620c46e9c5371b770e1421b4db385221b2a6cdc27b051a1f326cbc28d0f9d36260ee81eb1bad36160e0867a9af716842cf817319e91aee3a885b50372144c35d83749aeb0a443804cf199e235ce0d280d09a4b35ec69289e28cf716dc33d89e29ae3351402c4d6984f6206a6acc28d0fc5354614887109a9709f440d4d378d2a13ac4154d35905e21dc2908874845705cc11580fe9a5b09ec14886fe9a2705e40504d0f9b9610324fdc9fb099134260f582f099fb03cc3d04cf18b422954068893b01621432676c5350a913366005804b1bb1317e148828d0dd12e566ac84c8972314d4553c5130a921a9c3484a958162098233cc6790d02144a549c0cb155529fe53f8307060a1e3a53fc695061e1dd253ec30f0e9520461438810948f291c429c353068a214a53cc695060a1d8a53bc07b013d0cee2c9833b05ba0a9c009813d03f2097419f414982ea0522428c837068a21422efc5df01ed29c6008806494b31494291888e94ab064c0cf80d09497038c1534a4790760d2c4144923803e0e9401a8a4d1246016251dc0cb146b00b404f4a2b838605ea513c3d91a51285e28d8d6e942304446c54a0d850e1e4a501c0b113ef070c068499b806a18e4320863b0c2e175c2e3899a93eb09f4279433b8b260cec19e825d010608e228ec25d046d131e1be851c83a3074426343b388360eca4f8c1bb1ae910ce089843288bb0aec22e49ed836e36ea4f4c36f1a690806013820091730dac45c49e78156366a4f2c01d1a1d052e015814a8cfb10a4701465f86ee19f20e7c1cf0cbd278e2db8cd893c312fc67641a9835227c22eec0a7037a34e42ee80c293bb2aa410582171565276623383c0820b196c08249d5805e040a4e4c4a113910b6629a82d893a301ec03b8264939712d447383d49393100c09d84769363012c1cb49a5833a06540be499d808e06aa10ac21515512646081817c931f070c05781aa92f3137c0f3496d92da)))) (q (q (ReplayFast.packedGroup 6 0x1d5442a858b097606e443086c30b6a013c2c984ff108220fc08785351cb204a455383430bce17bc271857b0c3e19842e686ab08fa126c25482d90a8a216c3ce8323056e0ebc0988557098e1182420c1b910c216d405881c7009e164c2c5859903d60a242f888590af633ec69b84a90bc21e72411c5b51af213fc2cc88230eae1d8c27585130d22191c353804f075233b43ad82890ea5208e02788230b1606e42da859309fe2104424810f1baa2fd2420c4eb154e33ec289853510861a44224864710820dfc1d548238b16071c2da80b1009e164c0f58b910be316842cf83430df234ec5fa4501821e0e1429b84370cce19ac32b85f10a02062c094464b843a2ff412e823f188118ce60e80cb049a2d72307c4a508ad05561438154879f005409b8990851307ac144821c82ab09ec0aa8e3f103d05562cc858b02aa154417a8311023609ec2da8e3f009e389471c881682ab13fc71f815485133a0c54a415d85ea208c10e41559ad239dc33c8e208237046c285815518be0a2471981c719e213f40458a270c1e09fc729880502ba1e4c1e78811089e11342658807101a0e541bf8497070a32ca1e7c27f0e96233c1e7415d8b26162c254815c879f06e42d8835506ea18bc31986650c9622ac40683cf0892201a455c1111c95183e3f0886710be183c445844f089a21cc1ca887b11561d82307c60f0ec1233e2c5859905ea29f42a8881091570dfc1c2805715b91a4e60e820d15c9183e276805715ca2bbc26583c515e90a2608d815518be02c428585930b3e162c1448a95050e0a3471981c719e213f46f586af0d26183c22684cb1c2a15ec1938d7b12da365a307c2871c5a16d427f8d5909d6144c34c86350c1d1b9608782d88d2733641cc447388f211cc09f840882bb05742bd428982aa317c08d85930b1616643498551050e0a347168e3f038e113c2658cf1051213f43ec857b0e8238bc0ae80311b121e42349c15509fe0a1c14685b51c5a356427585130d3218d433c87df09fa183e70785930b160c3c0dc860e8cf313ac0e08678879f0dfc24b83ce8c4b164c2c5834306aa15ec25486e488670d3c6c243cd86aa1eca12fc5af0c49055608d850b07e2046c111821f03d60f340f6850b073238dc2c5825f03ba0bd42c98e33038e113c22684cb19e213f42bd8d7b1c1a23bc0aa8783119223ec6ed88fc82ab097c2c9858b0af638346bd808b0a1634a412e81dd0b42167c219896d184a05546cf8099012e356c00b86931b9622ac1c289111786245a455c90b121a23e448483fb115505561a1835f119e0d04096810f02a9233e3e283850f8d055607781548867233c46b88db06fe0e142198cb708362eda477c8ef11e222cc4798e65870a25b2725c3850a6610da3dcc77d11ea1ee41aa8e108c4b06ec3124b858b6613225bfc95317091a4e2c9859f0b161664349847b01ca047a1e6c287079925b64b68b7e978712145e14155835e05540924d5b80f202646ad4aa78b5a2a9a71bc2231cca046a6c4c37f092e03c45de46bb83d6211c6c486230bde27b21e6c11b079a38da307cdd506e90f3608d821f03da07ac12e822303f6142c12a80bf079a0a4c433860f0c0e1aec0e38cf110be0e645138317089e1134439887b06fe0e1473c4dd586862e46265857a8d77088c17a86bb043d1a0610f81eb0c570c5c11143cd8236087c0f581dd04460bd428586811c66071c678883f10aa13f42da83cd10c2113c3aa882b089a215c0878b9110b10f3604582f50b26162c3aa8dd50372188c30f864b0c560dd41a1857b08fa126c1e683af10b538ce71f811a9bb7043c5c8cddd01e6188c2f7892c929b0d446c246818236087c0f6850b0732097c0f5822305ea164c2c58e3f038e13f42da86810ea61d5c5c88763089e1d44265844d0eb215ec3ad837f1c1a0e144a68c14972313fc5c846818b6a131417a85930b1613fc0dc83170a8237dc265857b06860dd45fa8dd70c62376c3408513074a0e8c65b4d9b889221d233dc4eb1cd5046e0c4811b051f39146968e6e831306243f78d9b04e6208208dc8510a1a088c10f82f507ce046c1ee84fd050e392433d81f91c8e0a3c1a78e4a851f0a3c678467b85ea164c2c5859906220b8c72e857b068636120d6c3a50746305208dc50d0446087c17a83e70d76046c28683dd09fa088c10f83e70b26162c2cc81ad19e20a3c0fc831105c63974710857b09d62acc7198c1c851f16842c9858b051d06b673b82f50b2613fc0d68193038619e42758e21062207e400882390cf5046e08d88519c9e0cee6b4885e8237046c28683e704460a1c724824b05ea361208dc50d07ce046c6788a5503860cea28ec74f04f61d8219dc21f04460bd435d822305ea0cec1a18d851ced0cee11182f5043e164c19d851d0cf5046e10f822305ea14341f3811b0d7722144288d84823716842c9858b09fa0f74066811b09d6388418881f9051f002c0088049014624ec71781650af5046e05985a10b26162c08d857b051e0d0c17a84ff05ba35ec4a986ba823716842cc811b062207e400580110092028c0b2893a8237116472e811d023607e233dc27b0cf53a4e14387828ed30a1c13687689d2300dc6b88a2e9d1f196c08f4d7b806235ea746c331035519e62d9867909913a2e24788769d1316ac5fa4e878b6e362a2f0c1b901de0d442f081268c9b) (q (ReplayFast.packedGroup 6 0x86410680ea84e3254c075cb7f01d630c20f3c5b31421061e01b8e070c8a01620aac187156904c62b485810a8904ae1218b14823738a4141827481d70af41688bf681d303ac0748155023609fc3a5411b81d205543b040e981d606242858c5f0162055408d804f1af206e4095827f1ca620144678131038e13f4074844f089a201c406837f02220e1416c40e984fe233c0dc881108c220342d8827f037216842cf85990892138c4038e5906ea042431781ab088e17ac0748127081603c409d87928263203c708834f0ff104ae285804f0fc2219c42f812b0262113c226887310f60dfc1c28c15041e32d2098c30b111613b42d8804f0196132c705412b861606e444285b71c223a1c4f88109031a043c088884710f6077c095844b1ccd04ae1fc8885099219cc33086770d4e0d0c42f85930b161664445845b1cba13b42a584030af627ec441888d0b02159423140eb8256055408d858b0b3203ac3b4850b1af204c42a882f504361dd43c1834f050a1b5454a8d850f1a113c2268787184a1a1c1bf8cb10196132c5ab83c9196504c609580eb02aa04c40ae418b8caa0f52098c11b02aa04ac07581310f1e29fc08d80eb02aa04ac3b485b10f06142c6bc81e70efa14d409580eb0ed2142c0aa87850f0613f427f84e304e230943c48113086e199c33586570c6a0f540c5837484e3046c075815502561da4058850b0f0a1e0c0e38d790b26112425b8787033a10f41bf864b04362a5434384cb08f61e2c24283af1971079e05884fd0b62071c031850b0b3207ac1448a95184a1e2434385330996142c3c284bb0b42164c2cf858b09fe15ec37c8d67035611e43c081090f1610dc2ac8584826304c40aec2850da904c63b4850b1af213fc3c187850f1e1e342d881c1099219dc33986650ca604c4612878907aa14cc0c78dba826307042d884c90cee1a9c058806300c216842cc82890efa0bfc6768d85068e0d5412582410f021cfc6f48233038634aa075c12b02aa046c027858b0b320a140dc80eb0aa20c4417a821b02ba113c226871b0252179c32c81e70a1604c439687310e52374c39a41318a1606e4027871b0252179c33086590b42164c2cf858b00c202c40e38a9509fa1a1c06584cb08e615ec2f886f90afa15fc0d5811f01b6269409888fb11fa23fc1fd8434826309c46dd891712221f1c242813108c909c64848d890f89079e095850d07ce39120aec5990b16154417a8311009e38fc1368e491c8e227c1a7810f1cf503ae0dc812b050a055408d804f0b320574722872d04e2142c53f8d790e62118439a83f503ce39640878729089203ac39941e786ae189439c415d8256055408d804f0b26162c26280b102ba071c27e81e714fe0b6c307857a85b7142c0dc834305b62414487891902220e140948bf50bce15fc50c42db868616c472c85f103d61c6a0f3c50b1af2166414484490a26071c2858d790162018c03081b904da07ec02784b70212067408b850117ea3964094857f120a243c47b89150bce17b41bf861f0c9218cc1d382db070e0e240f3860509e1144e18782fd11ed14062c9858b06860d1c1aa857b1a9e12a419e87bc896f16842cf8599088e372c67384b70815138e2c9858b1ba90576262812b02aa046c2858d790162013c2cc845b08b20a240ae891b11ee0bf4263c10f1d0d0576263830f0b26162c47a810f1cb20d0c1ab8355123a05743e544c78b3e0c3c7088e871b9a0d1c08487b911d6070c6de44c58256055428683e71c9209b4453830f1c220d3c72340eb9c8a07ac08e81df0e4a0bcc29180f301d627545e38bc1073e2f4a1d4c0cf127509f60e1893a8257055408d83a90e1e09e4410850b1af21d84285886710be013c2c5859904fa131409585510622113417a88471bee21ec4f683850a6e286a095c50b10ce06f40278599111616c418786bb043a0c5c230812b10f5118608888ab1a2204a2095c44910e6013c08e81df05e620dc07580f30a4627540958bc107570e7c5e3427d90be162c2cc88851bc219dc2f5827d0aa20c4417a89ed108d09f6442888b04fa116a1d4c85f009e162c2cc876103720ea4445855106220bd4423810f0252179c32c8e87110a11341f3887b1ba6219a1d4c761009e16641d4888507ce14346bc84fd07561d840878111108e0a2443d43ab861e164c2c58dd51cb10ea618785b113e209f4733432389260d64692427d861e16c40dc85930b161324708867f068618d441b8dbf0bc222343d3815d895615ea0aac28702aa0624285828d0b6a046c027858b0b3238b40ae855105ea383c0dc827d089e11343ec8e150fb60dfc08882d98c9a0e9a13ec2f50fbe362c4f881111b2e1f6c079844b0fb1057614381550312142c14687d71c5a046c2da804f09fe356433c84eb02ba1f7c28987db0d22191c1d5837f08921f620aec5ad09d6144c31483a882ab046c027858b0b3205540ae82d90a160a1c148870704fa35442a88311089a0bd4721870b1c5614046d9427d82ba046c02785b509fe0a1c71584eb0a261a6431a86910d4e17ac6d9827d1aea06e4093854b059e0dd216cce451a5905760aa811b009e16842c9859f0b16166403081c707ce14346bc80b109fa0a1c2da815d0a821544188844d05ea086c265857b0686383437c85f11bae06ac3aa87570eb6047c06d8e6482bb0a1c6bc815d1046) (ReplayFast.packedGroup 6 0x4fe09f80168d631ac41ba4917828a35f22b2c4130aca0b340da4915810a0f02108c211128513a616884e903b105d60ba8d6a9223006402c490f86da14ec2d1490d810e0f02485c3e9016238c467b49098a72154213ac275049a08fc599490599ba07e247cc8f905a20aec5c748ff989a313c1d18abc870f02441c3457f963a0aec59b41ad91fe06b42bf48ff95662ab41cf8aae91fb0cbc11d48f996fa0af45f948ed8a1233dc47682628afb004405a81f719ed147e28f857c91ef104c60c48f5882e30aa479c2d1046123c620e8423170523be1df8687016a0992476c0b5047523ae10d806a91d315741a048e7836e368a46dcafb057a2c3a46bcb7517bd20260e18a2b0af205f202fc17d00bb022c002400180be000402e45e1860a1782291c52310111ce639c8c86919f22f4133850b072922ee208841d19a9204e00b8d650082099a404c6951012149440948a783fa082c61a48a3992a329c1d28ad4914335d441b47338e660a44142887290bf3934382829110bd1cde39b82851115213e450882f068a213a450c34f068e22ea399c733050e1c2244fc867110720ac1a9886290cf0d3c1ab88cc8e4b0a1c392479b874628c23a5c25d1a651b963a5879a8c0b14ec302430186021b9226cc01d09b111862ad846090b314f4736484d86ba36d2424cb45167e0e7c59e4847801e004c03447938f260a3413988a0908700ac0128afa9083303420b8c128fd71fac1228251165120f63f48b12904700a42118d6d0a5d20860128a16903b09cc14688a2902302c4068474b84e60a3445247438e9609ec3a1480d874600dc3c6480b8e820c3c3f148078fa21f7c3a08dcd0fc50f761ee850c900b015c09447f195160e7c54747ed874a0e8466647eb97ca092458a47e9980e0f1c60547bd883a1044579455784ae1ef2102c2050aae2a8a3e5c7eb04f6201a3e3cb9b174e105c5d047c5803e35ba3dec20912451eee3dd84230832322a3ddcc81083631ea3dcc7b915322a7420b8aa08f731ee4211841915e51ee6573841b15c103e600780f8836b14642964159836a05623cdc80f04f61fb23c9c7e904f6200a3c7c25d04711e3600e8d1903b11e2e3c58355069221323c5c79d068e1eea2f8c5f11c461d8a1c9c30107251e265e5841717791e1e1d08b648c8735743218d468b2b16bc5ca85948d5b0f641dd45478a4236fc35685468f0b019410f478382223a146e844c586a613123c0c42d08b51d9e252857a8c5b127468f41318c5e04c4316476184460b8c10f4759892a0dfc2658cc48bb700b425b40c38bb6030a39fcdf102ad1ce656683a119011b5e39c8305060e1b5a39cc695061e1b3a0dfc02d00c9063e2d780531b1a063c0df405b9a2e016a39ac00b13dd1cc60c0842d02f5096605582588e5b0e7c517471d873e25b238cc3c507962da238ac1411cb51c3e0738ce68e17047418b47078b620dd237fc2dd043d120646688c70902231237cc1951ae51bae088810f11d91b5630e857a8d9b331466b839f19951b0e05983ec8d7701e403b81aa8237046c5e7459f8b42167c11b85851a0d011e02383988bdf01e42f746b781a202c40c446ab810606aa352c15f01451a6613687668d23169c24784b48cdf123c6924473850a11ca335c26d050a1c72313c0110172361a192c03f023d04be0da812f170a189c1924667860206ec2d78661069e18bc4f14661821e14d4720465d82223a1a32bc5b713e119561c284c911ce35fa2c0c1b90b6237bc24a83530c6618b42c0866f1a79194640e82790e1110d621a87128727043c29a83928c9b0c1434a464b939a0d441a2879a8c931244692456b86a615aa323c34b1079191619187988c87050411c40a58b5203bc05241af835e0bca319c30f1b7e148432143f587ea1b2a249c3430ad506be0ce8340814b124c0524157806203fa052c1af096a19dc33a85eb014a055c092462984f61e52312c27b1039187e13d8814886f06dc21b460f99f224b2141c44b050518160f583111cd917c618789d68bdf059405140eb81d605522bfcc23074230722a5c2830ea21d6407a873a8a8f152c2bf85468a9314cc2a44215842a27722e5c26d0b9517b640d82790e090e9e1d3870c8b9b09cc40a45cb850a1c52291c5230a42202a2c2c07f047109de13b826d04fe1fc213bc82504e61f920c5c1bb021e09da089c0ab0226062a2bec5250d2915be1ab8d8482631a9c3378130884b12541bf80f30a4a15bc21286510d6d15be24a85250add15ae1878e1083170e1429b818a8ad309fc13687e88acf1164201c40308b5156608785128aaf083c0fe8ab88a2716a46c54501861e0c1c3a844ff8cde159a271c3590f4903a628a80e8898b169c24781bb0ad6160447444038806077a102c219040a08345ee44bb8c5e197421241318a4204c225bc04100c9128e136871888e709b436644658b6e06e424784b508c719fc31a8dbe88c3128c68f443780a6118221ac27910490fd613c874e874f09e440f4393872615121c4c327046d0e1e047879c84ef35dc6b1412381de06dc1ad82770182048a16dc2db070e09fc13986fe870f0b6c374826d0dd50b6e1458285124d063608e82f2824703bc1ad86a5092619dc33a85eb014a048c0c685ca85b309c44b683a302a90a26089843485070a0c67e8796850703bc078882e84eb2fb41218b2081d7))) (q (ReplayFast.packedGroup 6 0x1e6c26184bf0776290c3cd84c3097e0eec00480030a1e12f41e5896507de02fc065893d074a007c10c84f30d16175402c806d806a00dc036479b878a0f2400484bd098625841f789b7019624dc10c80bf0006143c00e87c713fe36dc4858a41006e1e6a3e3c01d047e342c49685f90f8e01b2509c00b1bf11f1e30b87c691f3146428d8a4512fe284a234c46911f1151e1848546972716a46c642898a6e0a225c8c21d00d52e3e06b841907fd278e015841713c52e360888a5694ff113c081499d8a4229fa02fc1a10332017a025c04b13391fee3fd817c970b021c11c42bd98260af45f84b838176005a599cdc101a11a962b4828501621bc212cc50504b1166603c86a487f716642c58550826704cc1fd4afd95fa0b4459948db91b62c820bcc1a102f1056e016815a946f0d0c51b40a9805602a2150c13d05412dfe01581d696ef14244a2431f83820c7a44ec4bd1139198603d88fc85f30be433046338b5618ca2c0c3090b0102961ad80a4830f0e8c0c34b75861e3962406c21310192bae17e8aea96e7063422c4b6d9c021362474c8e906bd2da60c684568cc7113c18e41338cc604ca5b2cb1304862f8a593c23f049a2c9a2c1c55b0af5129e0e284a702f90f561c286530cb20f542c18dba85430a841a04b4d887222f259bc7f30196340c01f803d01352c9608e853d1cb92c3e5878acf07463262587c3a1073e2b6257ac3a318ed1c763f3871d04e12bce0e1873095972d141cf8b3e95932b241cf8aca95cb0e841d28c8487f714dc1fd4add8b7e154256ac90908a52b362c9857a957b0e946284ab9899219cc32989e68d9b14ec178454589961b3217fc53505fe151255acc7916852ace2c8857a955f330c5ae83c919750e4e0db8392954f2d241e28b4c87f70fec1444aa396b62db420b8b72953b06ec6ec4a8b895610ba53fc1c1060e165253ec3090bd61a9c09282cf0a891a460dd86908ceb02c44a246558a0a19521d9c01b076513fe27f867492bf0fb41fb80b381660f8a0d8c3c71949068e6328b39078e31820bcc1a30b45056e0bc8d148187056c0d880c2845f008c117495392be254a53dc2e503ed15fe2bf8b7294df06740ca817e94cf02f43274a4f992e0f1c6504a4990161df250ec37116211bde14286f6914f0a2c382477785161b6a15ac2b50f2d0ede45e88cb128d0ea64538043143a01ac45e8ceb114e0ea469786ab1c6227144538777117a398467585f51432371408e836f0476033c1db4a3794660b344a94a3394662e1c15b8b7694670ad41678bf8875338c445e8ceb023a229c1b783a9117a33ac6828e31114e17d44238331055128c62d1846d081528ae2ba85710b450ede0d589fd066e0edc3074a1d91960e6250dc3d7077d229e453806a943314f43044a17889a251a4e3c5b90aa1246e29c8608914f246c0c44203914e080c4e349dd8086261a4ebc9dd13ae0f1c4e6ca1703fa273250bcb25041e2c2a48dc3e91af1173613f85cc91f311b421747e791f2246a13dc7f904f61f9a508c18918be282e0748054940b1c0414587ce8df71bec13f871093fb0ba4746480f84fe0a1c4074483890634923bec7df0f220c8c3f247758efa0bf43ba49fb8056360c1c0477585ee1dd239bc737050e35424f7c8cb0d0d22ce1b780b5010a06aa3bec8b3060a1df24f1cd6d0a5927764ee8bd9040e30724eec20f03fa30e24ebc9d7041e07f461d49d79852081c5ed49cd840e2c7a4e3c8a717aa081c60148a7841e229a4dac9d10145269611d823700fe099a02ac0b104cd014602880550dd2015c365405580aa014c3a040518faa1c140288754831b14f40c6491b9236307a1c3c3870e09268e23483c093330f5c71843bd921a17d41de499181020f6c1de498787ae0e624b4c3d10531257e15d82cd05a22e324a9c95305720b2c62e4953976a0acc5cb494583d6099a4a1ccad0846325a4a0c2fd1b4924b61098e72924f0dac4d147c784ae2932355c11d0a7a341417981eb063908d611a807f0d551eee3dd87c6923b3a3c0d5491b91f2318415c8bc0913b0dbc2e085090b45183e29d82ee8a9316c4088860f0a911866669817a852f0db41b78815052e205a113c36b06de18644e989fd044e090440c834510291b4e00a800d01fd1ace26f84f28c3729c41df4619946618644e9822706de27f412189b5149e186c4c382d11029186e1b5836d06de20543598e1e8c330dac4af89a3000913a632d89d4863f06e40de86d282271414089429f938e2924274850f0c32250418f829f0012248c0018e1313c913a630c8941063e13a4015829f097a130c1f980bf041a346a30cc4d5149225a41e3897b14cd13a626084c3006a00dc4a2431f874a002214fc29f047e281214fc29f049a25a214fc07b124e292414f889d14390a7e4968a7b1236247421182d1004e08ec18f829f0c36186430a863f0bfe1a6c1c084e9001124b64938999049a24b226bc4d7036924b64b4807b0062282a493c24b146d246e06b80d51235248e1078008923b146c28c891b943a25fc53741318b560c1c0988d3889a7134c5cb84171725134e211841918cd08be03881d7123617e42698607045d079610989e51b32079248dce0903ad1dde70b80bd1c6119b642681391a8205fc01887768cc719b4331414381e606ec09241078936041a09fc143027d24660a2855f0679) (q (ReplayFast.packedGroup 6 0x8e404186c507d2143c0068b4900fe0054107895b01ea033c35d821b00ea2c8c26f86e1073e2d2c22089468dc300ac279868b0d1a18fc30183811cd2103c0818b010d8f0b445aa46c58496093459382391692020c03f895b1c9e0e7c1d28b4b150e033c25bc7b500e909be125824d164e08e45a48b530b960e945388a86842f363c279826f1ae103d625b8db7096e03d410b869b96262e143f4420b873e1ed460440f5896e36dc10b824d01ea2d24543822316a60e942b440f5896e36dc10b824d0d36082c07a8b530d7608743628e4f0a1e0fa47188b4b145e1a343018b49005608445aa46c5842e1a6c25b823900fe2d4c041895b019e01d45a4839f0f6a2d2a35dc3a90ad22d2c354c39f16911a6e34d822305b51a7e604843f11791a6e25b863794e208e2164c2c9182512de31b8223096e1a6c10b8be30486032c58944b78c6e088c34d821717c6090c589802d0c6e12dc10e469b842e2c9c31b8223043a0104065865b837e2c9a31bc2170c6e2f8c10b824316260b6c6088569180e0e945494637842e08fc59382db189615a462183a501962aea1b8c37d013d085e1b880f581ea092c120824f17c236dc588420b81ea082c10b8c1081eb2fec11f824d187e36dc59d40f18c6e03c436780f50d8d03c607880f30db918de368872301de1b8230fc61f106d044e3a9874f0eaa1d5c089875a8bcb021403a4477827e11da2e4c0830e1d170e071811e8b47009c4d5459b8ee20bf4457458d81c601d2237c46f02f114b619b823a8a5721fc431886b104a044c42544f98d3a347469844f5828204f400b44ef83860a7a15ec953057a2dea274c20d041e2be2134cd6504d11396024804500e9136e2118a3e89ab0e941098726898714645c744c1866201d225fc4230c6e2bdc1c044bd805e06d225cc4b9097a2f3420e8bba897b10442098bc089731e245e84455810601d2215c0cd03cd100603a8cd30369000e00187fa87ff000c59b43f3800622ca1e1c00314610ed60018a2a875f000c4fe439d800624721c6c003107108d60018234870b000c274437d80061aea1bdc00312090de6001890e820b000c08243778006263a1b1c00311710d36001834c856f000c6dc429f800636f20f3c0031a4507360018dca8397000c354409b8006026a0dac00319e906ae001865a8337000c2d14075800606aa039c2f5042901be5768adf07962a32036c0031a1d012e001815f19e90026001804b0731000e03980030012066c26184c100da251c1cf84e512c5000e4b3858d0b36154417a854100e61e6c14f84bd0982114c207842d001213e40018029070218ec2e384ef00da013c03784bd0982230c46381e70ed901ce03a807300de130c46084bf075e231203ac97b148501ce03689c5148201d452888f900de1e6c14f84bd0982130c22c84530a82103c21684271312291406b852b0d36066c2e7896107fe01cc0108385071a1b1425c419b89aa01b2039c07300e20f0a06fc51913c501b603689b7033601b44a8892900de259c2a0800912e6273c1d2897f08461f12036c1b5039a066c036897312c101b60da801d0396066c037879b053e12fc26183bb12c2290c1bd807301be109c52280d7001201b45b640df833603b406f422d9a4a20d20dac937033624841e3897b1279066e037879b053e12f425f81b5125224dc01582b7124a08b45048427129224fc06b83630c0217fc2f18613033603da1b1c1b5126e24a403789231cd108b62118948836b08b4004806d000601bc25e84c1056e26b427c8363039613640da85f90c02180c2e7845306f61e6c14f840f084e294452288f901ae10042e483b50b850d8e037879b053e12f425f89b7074a0d8c20784270cbe273c4e186410c7a25fc06b85e50c2614b44e080f686c701bc3cd829f097a130425f8455095a15042b18823139d0ade3cd8a6b053d08b634f893d148626fc0e6c009036b01bc0368213074a1e3405f806f097a130c001821309b217ec2e3836307e506a62fd85c7145d066e4e081b481bf1e6c0cd829e80eb0ddc1bc8a4080df037c3cd829f14c21f1c0378075139e25d420d89670a8200244db80030f360a7c261829b073e18ec2e3889309dd01d603a82d109f101d6004820f056e002403789a10856355c14d863b0b8e0e7c001899709e901be21584c1098601bc4b8839d138a06a400484f912ba07fc00182d1004e0adc6ab898080df1f1c1be89cf12fe26ec03a8975138a106c06b800912520824036801b00de18e432f89b680df073425c806f0006073430b84db097225e41168255047226a24b8c98d05a229924aec94905a2249215bca5105a2262206fc95d139e28f416582b71446268406f879b053e10b466d897312e125764c589b305a226143cd829f12e605d44ae498b8f360a7c16682cf12ea25cc535895088571e6c14f83f908561f1a4c0c3a51336197a1b3c01504750ade1b382b3056e273a1b3c2951302262c1b345e9801617a24c0c981136527fe21689d493171e6c4c5829e935b26b4014801f124926b64c4801b126d265601780fe9303260451e82b31445260615d82cd141d1f1e25f84c106ce34c43e389948787290c1e189fe92ff146428d89c312fe26b24b2c1b9171924b60888a9c8f8f29cc16889c286cf0d9c4d08975057626021b3c36714460ae44e7479b8f3612f426183ec8f37) (ReplayFast.packedGroup 6 0x3d412a800711962c2c4e6885f09be143c27986850c2e22dc6bc8b16800f035c20d824f163e2c542978b1710be143c13f8a2f0d0a1a2c2e2863f1642155c1e8800709b628b457d455781ae106c127852f10be2c842878b1f162a2c5c13f8a2f0d1618fc5168de715f623c414d452f81ae106c12783a90a53086c50e441b81ae106c07a88cb162609be137876c8837106c06b8c110a5230241cf8c068a53035c60380d70eda27ac60583c71625120600c803700b217443f485c512d21a1a20dc0d7180e035c3b680f504ba096c589824b04de0f8c043890d0122024c1e586df181e12844ec88410e5509be34387e8849727ac3f44201806210ac2cc84e4813701ec04d81690092079a0acc11f00e904b65758728823709fc35240d784de080408d80f501ae35840508a77006233dc0cf88cb1ac213641f740d781ea0dbc137811b0402096c125807b14761e240968c99193605645878c9112161ed45a680a10136228c0a38ba90836035c479415980f628ec567801d0a1e056405f890b1d2232420acc07b14762b3c00e80a114ee051c0188ba905a2168c30085fb0bc6171c67f8a2f192a2d34648412d84de03d4125820100f628ec3c4811b025a2c3c1b9890b02b10dce64f83a515a1056658780a114ee051c0188373074a32bc5d98159193d0dce5878a9715b62b440acc42305a208c45a680d7114504b6297811b09f6092c137820100f61abc12683eb06e604b41988139028a028c01889530902231c0ac87b086e70804066811b01ea0fac27d826f04b61abc1b784e500ea10ac1b983af14950dce125833d12a614a42a988c7119a0dcc2b6452f823613ec13780f504b6092c100807b14761e2435780a11bfa29dc09c803109b212bc5bb822305ea0a9c294c33d12a6157c2408d25118d13660e2897689870a14395421198ea0b445cc4201849609341008b2303fa03d408d88cb04aa2d4c10884c309af1fe454344c38f362d22108c4df0a1e13cc6c78685150e185c45b878c8403046c126824b01ea2d4c100890b1696083c2878b4900560e7c1088a2f16761a3430181d90aae0b7459a4201849609345a9820f04de03d412d811b0a1e2d2426b8b7704022a1c1d2855716aa136439385fb0846105c2e38b01169e28bc33e8b4a840303d408d824b049a2d2426b81ed041e086c59d8211073e2d2c6c889df117a2c045a78431040217e42e784c316a90846015820f0a1e2d542a182111b3213da26bc20f049a092c26b84af074a2a1a26bc20f049a092c1d48b4b16920e7c257c2850de1046e07a811b0162196c294826f0d5e03d408d80b1017e092c1b780cb09fa03343c485630a5e07b4111842b095e32645678c9b17520074168880d192222f421c8c950836135a36ac7b5098112be2b1824b0f1200ac2578b0f0daa0e946578c9f17660b4421184d7117a10e465346d5961e00ac54b8adb15a20b4421184d7117a10e445144af8aba092c25783e70b7a1b52354c28711f514be3e3819d1b020ba46a3452981ea046c058865b049609345a980f5023602fc35481eb0a522a1c2ab8b4916aa203426a8b4b082e22f421c8b4e8a531aa4107824d0496086c59d8b49005613f42b18b55058e150c10889310bfe2d2c30985290a5e14642118b4f0cfa2c02354c24d04961aa45438e530ff30e945a446a9849609341d48b4b0d52394a32dc0e904cd12be0fd84af066201d407181e0895f351c4268953028a1c9c2078e75095e196c65447c780f603d41b7829f00ea028c198803112a61f1614387f88f13083c1068ad8823703d46d7811b04de1abc07a8c5f03d613f40508dfd054e213208dc24d04962d24125824d16a603d43c488cb0236087c42f879b873e1e366bc8b4a8f1309341258b53049a092c3c48b488aaf2d542ab8b348f130934125885f073e0e945a58a87117a28b44ef8d530d8b1ccc22483f682370934125811b073e0e945a583a9150d1a6e21787328cb7108c25c455785a233a4580426f847e092c07a85f5164e09bc3bf8c431a52311c1e28de7189109be07a82411b5a03d2120c0e911c103d634d80f504de36dc362865b017e155c1208beb154a08641d2801f1c9e15a4287821f07d238c47488be68aaf1a6c07a826f1b6e1b1432d80bf18222aac5f187230432007c2ab8e4f17ae143c1f48e310ee33a44604469b84de032c32d426f8cb603d435d87710d36093c5418b1504320e9472785690a1e0fa410f8e3104de2c5a3b8c0f50d36093c3b68239162a00443b883e909f60e6458b839f10cd1dc607a869b049e1db411c8b1513a601fc04180cf00ea393c1cf87b5162d1a6e07a869b0edb2d94120824f1619196e2e580f50cb636dc36286e10e4609045f583a515491c8e60883a515551b865388a3a8cb703d435d865b0dc2093c541870f874a2c52370c0f515560e94603465b81ea196c07a8b13048618dc5f146c5980e09045f246bb9822093c58f465b8482093c31b8b0c842f00d426f8219003e085a137c037003e28bc34585d5050a016207ac23f049603d46db8c4b188609bc0658abb074a083c67780bf1c9e15a428783e9043e38c47488c4484df03d411f824b1b6e312c62185cb073e0e946228abb0086196a07ac26f049609345938239001a2d2400a8b53041e1b1428783e901ea2a1c1d285690dc2087c26e8e31169503d61258b27049a))))) (q (q (q (ReplayFast.packedGroup 6 0x11242b644338f92349220ccb5f0a862d72151c41908462dba131c1cd0811061e0c3841f084232020c3cc7d0846323a090c121177e2a7c1d08bc4824304841d2839f1535048654c83a3176d046e2e4858c8193061c4b640878192046c043821d03da07ac31c84330bb60194090802f04c20edc21c844b0901032631c808701d2000427e8433043a07ac031811b0aee242445e80c902420982064c8e101922744357809b01450986096824d109104b65fe8c03073e2ffa08dc087043a07ac0ee82610e6e04b408d42618002021c07488e10a520874058863903da07ac1b784fd0ae615dc2bc819b019e01d4305806301620dbc11981190ad9021e31c821b08660004131863106221c9427e8579010e00f4021862704c20d7419385e90e39021e39288cb000201940df800f005e35e438e81850546021c193858684c718e410d80e904c600042938327065e099c05c805508660dbc032802f09fa15dc0cd83170e4a286438e463b805a29da305c4430c1518e610f81ed044610cc340836f000218e431d462b8bea38c4315463b89fa15cc25b463984ba142c1cc862b835a08fc10545d78fce05541d282708a4f2694131443390be175c219804f06de00041a180b100c2149c7498631043a03a40f588e10a52032c27e85770af2242437583051cf618ac1f381c7089e23bc1ce86a918f203cc57f46318436282a315c2871201175e42f80e9086601540f5897d0c56149c6728e5f0bae148431880e9000215cc1b785770336238429480b10a7e110c06780748c630a1c483462b819610ca305c36f04b614a411d80750bc7005408f45d7968e093460245d197d6090c58f45cf8b9e09343938b3c8b9f2ff46028b1110422fba093c0f3024d170e2108b5a8b0f08fc1268afc825b00041a18285050e04b2219c43310bd15b603a8457073a047c0e6842e8aaf110c22c44d98886066a08cc36f0476046426c452f856e05ac0b081588a530cb4041823a89b30cb403a443389b2088c17a80b101a2071c293828708662402293c2871191136e0008343050e244a26cc0e910be087c0f5822306de00044708661097d135e2b98577033512fe18b84b78a9a153c0cd44af89ae2d4a256cd0508b112063dd873288bf216422c441b833a1c5411a43fd8a361a221b9cce71bc60222129c22712660e9451c40f7929603da10bc1191361082e47f820b157a2afa105c39f07422b02100c09301221b7a0b7cb0f06e632420aec53b0aa10486143877482370a1c0ae40f583ba224403a811506f5035e13f84ae800f004c4094001800e035c07a8001119637ac5058e55042e027c67b800b043e046c1cc81ac8003001c07a8001147603a44e84001800e035c07a80010a1227440908aab180e3044391801f043205bc04f80a10062082c100424b833e065c0bf420b81ae08640038c0701ea007c0b780a1028e14244e8809f00622dec28b836f0d5e04e460984d908460e0425f83ef0c722fc41e885c506660a6434f819a82df143c05f890b0ee1048600380f5000214244e8851701ae0dbc090809f0142002c018820b035a38c42fa80bd0d5e04e427d824b02de12da125ce310bea22f4284836f04960ccc1fe424b946e092c225843917020d5c46c424b8d5618ac0fb420b84960002100c5f50d6a067c0cb8de702fd048628489d10efe033448586af035a048404d8866824313ec1374001800e022c06b80f506de03a427e89d10ac6085c05f80b111c20804105822516f62aac6038c110e46094c01482191ca6304c305822308460e0431882f50c8218f431d85d70c26171c0008cf302421c1a10bc4fd07ee0fc404f80a1038a12a42fa80bd006229bc14f86ae8417001c07a80e913a213f406b836f0162238406682010d5e026c10b81ad0daa035c143820a87fb10fc0cd43cd8b22161c2a8426f86ae0d543e1416582de059403a424f86c634842564201819a0802105ca330799026e058836f013204e4426829f1b56139408c85c280f701ec04d8d5e810f2e0434d400781ae03d400380871216082c58b86bb162a0e7c589824b89f6219a105c0d7010e001c12783e904dd021e07a80070162035c35d808716262c541058a8301a20e940e18217850e085a105c0d70eda021c58a80f5000e02c435d836f019e082c1cf8b1707520edc22083fd00e9082e07a80d7000e02c432d8087162614a4729408781ae1db407a80070162196c35d80bf049e021c5558219180e1c8c2408c0901ae1db4127824a810f035c1278c07000e033c07a80b10eda0dbc043839f0416302403a83a907fb020c38a823a810f035c3b680f504ba001c067824f01620dbc12583fd07c613f40438d3f121a0514729893b1a8e038c67343fd81ae093c137421786aa1f02003c41b049e035c58f800715061c3c06b841b049e2c5406b841b049e2c7c0038a8307fa2c2c42f850f042d0ff606b841b049e2c7c3b680071506086442f850f16420ff458b84db145d0ff628789eb117a38c458c843107ca2d3458d8519082e197c31c863b0b9e171c5c783fd09ee2bec22f85410f022c7226dc01f0d0a1a2c2e2863f1c0e197c26d8431081e105c57d8d491635001e06b841b049e2c7c07a8007162a0e7c58b8043076e364421c8afb1636106429388cb1af1149e57d8b1f11d62c4416086c50a2e2c844848526800f035c20d824f163e) (q (ReplayFast.packedGroup 6 0x9c44e9832d096d09b6001800906220bd43b480d706ee000414380cf018e3434136800901ae000417a80630006112c26d8423054636a41ae8809046e27541c680e104ea04ac20e841714d90a8e000810106be0a8c1b587150b85108e031836906c236a40be836b07190dde06b80cb06ed106e2a8853b03f109b638d80d7009e000c000834304da39ec45243fd812e369a1c0c115062d0dde0018e4482c7157c71a400980060a3c0018009000213f42bb8e4f0ae60d0406b80cf018e035c03080e9000608740ee889103360ddc1f381f91af20bb403a841b010f058c095839f010d0dde074819b000608740fc82eb09590b9e13a858711b6090c46b4009800213f42b9857701ae03a40018e4f00120c5c1b6819b05ce14f450c82e101ae000438e8459038e031c25e816100e9021e043823f049a2caa1a0c0cb01ad0cbe142826d0e2d04f609e807501c60d020d3c4730926000206bc1a70006035c16d432d8472167c13fc0110bc504ae095823f049a2ca2138c32f046d035e13f84fb00020da41b08003034e172c10f822301ae09fc1c0876106220cb47188b4d07ca0f7c22d829f02d605c421741638ba208fc1268b3081af000c000821f04460774448827101ae0ff40b6816306f509c610f81dd1122000c0d3800106d205b40b185cb04e238c445e8df5023a0f7c03a4217850a128a0d3c27f08460fa40d3819914aa1be41bb8399000627dc0568239042e02d42b442178006108c0d38a5503321be41bb827f07d60fa410f82231c6207e418882e508b2397422d844708520e2a0d3c27f08460fa4000808b012e02640b18173034e001403280030ad2085c13841a78002108c0b180990006025c0e1821f018a03d20ccc199034e0342211c27f000213ec1b443fd9b82000c000821f04460da406b81f8876f10ec690427f84fe000c3f7821f0446035c27e427f800609fc72783810fdd0e2e0e1817c8703000c10f8df5065b06b41268260856f07744488e2f06f509fe00187ef09fa087c1118e4f04fe035e06b800084ff000c6fa8271800606b411f8db70415035e2b9857701ad090670d82a681af077444882e500cf03a40cd4065819a031403a4009850e391a001c0010006035c12080090efe14240038067005a13ec01786b5032e067c2fa806506d1035e004800301ae090600480030482317a06bc77f01ae002431586a2816b02d412682430ba2021c1d18aa4800f0044003426184c21fc41d28786819312cc2588427122d00ce2dc83788013002427d8001001215cc2bb852900060dbc62f80e90162066c133803306be1abc15b89f68067000c62f80b101d2099c00080090ae615dc1b7819b017e0cb42bc8529064e0d7406485410a760c4c6a68ceb03ee08540198dc10bd209c43f38a8102aa1c744b680591a8a3812064c27f0006317c058826706de066c05f832d01920bb403a81c7101e03345068093092215fa064cd4d19d607dc29f8dc10bd210c41388a8101920552196c27f0f890a6e29e8458801309fc00180010a520da41b0832f09fa0e2c1938003053613f4284800106d20dbc19685c1038a227429883e500120e041bc82850dda1b2431986fa8703000c03580d7053600041a18381089e0a142d586ed0d9210943794381862619c429f87390892147c29187f6865b000c37b832d0b7e0e0435582850dda1bd44ce86fa865b000c37b8509065a0de414286d70add0cb600182850ade0cb4364438b8a120dbc05881c31ac201d427281f705da145c0cd4381850a1bb436486fb0cce1bba196c2fd0ddd0ae625b831a856f353406782ed00e90a6e14286fc84c32d5c5ae83a3151108c61718074825704ac5f24087962e090c5f340038006021c00084fb06c1056e20f84b8823312e421187fc816b2a1411f85d11ca22a0a032cde702f9000e04384fb010e019435181190d6a011405a8197033e1dfc2fa836f0002000c1b441198002021c03286a303d61dfc2fa850906de088c18b85bf0a9a12dc690832b0c56379c1f785db089e11342618405023208ac13a8525050a1cba08cc7e7170212e415c84d281a703cc25c4065810e13ec03240078016001a032c00106c20cb4119836901a61724043836f0232232c67b81970172000e0df8065001e379c001411980020d84197832d04660c9c1b480d30b92021c28781fb03d607b44be81bf00ca00bc08c840f02b6150456e891b04c20a6c38e82850d9e0bf438f415b8b9207b40df8065005e129c12d8087000211644e4890d07de1634327411980ca003c0df800106d20dbc08c81c50996000a08cc50906de0d32069c0b1010e00041b485c90386018c1b0823302320edc1f4868706de142440981cd056e034c1978327028e2ddc6b0897d07d6143c0fd834d08b2103c217854102b6098414d871d0b360e041268231160e2c0c1cf8b0487031c741c08c15183e2fcc60e838b07f90e061c0839f163e0f1c614438198420f1c58b429b9bfe09c43f3896d09ee1a2c31f83810536210a130c2610b9e09c43f3896d09ee1a2c31f8381053600ac5bc463195aa116a313c2d5085e10ec22c460b865e0d822c6c50906de0d345a6858d085d176e14287208b93000410f822303d6021c18b850906de13ec1b0832f096d170e21e80748b1b0dbc0b8807507de1ed432742a3970212e412682a30b862d7a240c4d10996) (ReplayFast.packedGroup 6 0x2ac0f782dd05c6086c71881dd1122015c05f845908b609b40ef840f046210a40438336875b0c5c051c00105ea0fac12c8375062202ac05181f886eb0dd442e40a38156012412c80af09de14542df821b07d238c41f581dd11220bd4000816f0a9a028c0e1857e84b313ec02b8001015607741f487d707d61f7c3a082f51c223654339860d0ca609643e680b10fca0c8c1a587910fa6070c14f82e30add09661a1825907a6279c11283ad0fba247c3e9834b06921f94230879086eb218c441866e868b14fc41d40ab81560dd4251821f00ae00041f587df0f9e0bd418e8d850a760d1407483630fa5128e055821f070510ce444827510690e0e02b80010e821f943e783eb08ca1f7a1bac0ab01c3087c18940ab819e358407083e907d6032c06384fb06da013c17a8057000202ac1888117025216c41418835111217841a987a516ea36a40848074850704a42d8811700c601840278dc313e20424076807509de186438a813f066e214c21940ab86da0bd43e687410fca1f5c3ef85a9015614142898e3b0376123c4f88109022219cc4e580750fb6194c1c189e70fba159c09d828284eb06e4098c353026104a634a888f06a6129a08bc7510eca1d7c1a984e281c3038418b41138226043c42286451095044e09485eb0c5e134c74384db06e9038628a8d6107d6031c06583e909f6000417a804f098e35e4070854d066e045c22581131b9e09d208bc45302021c740c282a7022e111a19bc4a3106909d629581130a26136c74440e180020cdc6bc82f5009e131c031806119a6038422587310a56044c1b084ef1b9e0dac5258513073a1c7441a40e18a9a16fc031806108a6038413a842313aa036c27740e1849e0d8430c89ff01b6038422344c78eaa20fc263885c866f013c17a805700021d043e8810f07d63a1c3ef4307835a0484165816e847f145c11f86ae849b13940fa40578a2a015a121c0970132005a039c43110e1015e039805703f60c1a02bc3eb049a07ec6e28073018e033c02b85171a661dfc11d824308b109360fd807307d6093402b432b86560aa2039c4fb00e508c60e18231018a337a118c0d11ab601d2039c33707d60fa402b85bf000214541bc8205079a38c4171858d016213bc11881c300e609dc0d6816f09d20b342be4231816203444e882308b1b000402b83eb066e16fc29d836d040a14541bc83cd05ba01cc0fd81f50016004c05181c301fe09dc2eb85cc814702bc008800b09ca034405184c182761302277c36909de0d8219bc3e900ae07ec6e280cf0196031c11883bf1a66275a118c5bf06da1dfc2848d6106f208ec19b82310799161e417871d10ad015e27d80010ad20fac02b89351ac207ec6a68aa884ef12fc239405784e615a40fd82770b56015a2bfc4ad0afb128c26d4057903e205c3a7881b00ae38e22b7c1c30efe02c46b0857d1b020a7c11d456986160bec3a944e389c6349229fc3590f2d14c63a7875f0eae1d742db81c1157112c6258875e8a470424087829f0c8e212a27bcdcf0249138e247876489b7138c44444d38b6216ac44744c182f204e42b043d582220f52258c1c10b6e1d6c3a784b10ea912fe43183590f3912c632a875687ab04a41ea85e6895b0d4c1a887aa894f361444344a390760c8c3cb44938b56178223dc8e906d1114629e8450861b0c34185876288f31d0417e87d088e7361442e443189163a2a213c4311325108e0c08183005e334a124cb1d04922fa21bbc251048a2cba1b9c34f06ae1eda1b2c34706aa1eba1a0c4691a4d0cbe6248b51048e303a151c55f0545037e5a48b55169e037c589429d81b20a72196c13f122905660e58158860f01cc18e8aa8805300a457d42e786060c3434a42a388f211ec213840884e30dac03a426d964a1162126c31d08bd090e1b6811d0a7a01d411fc337033505561b68154842f1d14183874c82ab04742608d0481af11041f1408792da1f9c0aa82d90ba5002601885988007116442c8ce48003000c00082db0682000400180d70752371411c80870ad1000600080d70dc200220d3ca75078a29a2095ca5b078a294a033c5e91b21002600080030b96035c00080030c6e021c033866b01ae010c001800100120e641f281a7042d019e06b8001000618dc001800101ae04ac043837f0c12112c197400181ae032c03380e901ae002400082430b7615e42b9826d049a274c11f424d87d6031c0cd824d0c4e03744ca426d81d216ec1f580d7018e00042b9857900060d7411b823f033609340b086268487019c07480d70012000c000824304e208e429489d3015a0fac28b824d8336033c2ab8074848700041b480090a2e00240e183e900ce03a406b806300c2000406383eb08b208fc6d48d2b00ea02242ab83bb1a420d82033c00909f6019a11fc24d047e090c1b2424d934e09344aa40678546153400485bf01ae000c000836100ce032c136406786d609c4033426d80120fac06b800100120a8c1b0836b06d2070c1f4832d010e09b409c854d06220bd42df8063009e031c28a84bf053e348419583bb06e606ac08b82e711861974463432d80c20e62151c0090b7e035c0308003050f106c10e426d80061a62004c003051e000c004826d01ae0184000821d09fa15dc20d42759b5205f2136c0030012393c1bb831104da071c1f380d70002000c2268947010e))) (q (ReplayFast.packedGroup 6 0x330c5b883c7199d11d609d847485e7322425382f2895b122c24288de894f060c6a086a0882310742088c2c86e32c041e38bac84e309c415341ed87b607b21b3c16906e10a0614087ed196e0e8c663433386660d9c155445f86de0b6a22acad3074a328a222c4c310ad0ef6386808f0f4901fe00085ec808f01fc22a40038442000c2e083bd008e154429d81cc877b088410b80478006015c1de838707ca088402380d2877b088455b815c84df09bc25f4387877a2b94564420184020e1a201c0c115c50cfe00080a280070884000800300ae034c0d284fb0d9a105455b833e87d70f6c03a43d3821e2e4a17ec73b05fa1e6219fc7d100a21d043ef85590fc9000e0018221156e000402b845f067d0ef663f8af5158d0cfe028880686530c3c3654273810201d20e6c27303990c2e22282628607056c15342fb8f6a0f8a178c05707dd0af6089807484f7024c04886d884871394121427386060c2c17d876a848f039c19f421184222fea118c15b0551080e16f832900e907ce51b82bc82e30674123416782e2059c03a400780d6032c00341d580ae282c0c4418587f623820adc0e303a9034e62f8cf705b501a61718400800f034c017806907a6001a08bc117097210840ad415d80021f52069c185099601ac423827b07520f4c0ae831303e6080c1fd844d1a9a015415384a701a5080e0ae8313030a132c0358dc507ce131a0f9c15d06263534101415d830a133c0358dc504f60ea41e9815d04620c72069c3eb09b61d240f98d5501a507ce26d87491006200451b85b501e625920aec1f302ba115a118c36d018e03a40c484e300aa0b8c19b41f385e234120c2c27b08a60f4c118879307a609cc13d840300d60ea438e82f1062607cc0c28203077a1eea178c36d023a12b40ef423184f6116c035823106260fec178423186de09ec22d82d508a601ac06780c707520f4c08e81df066e08c4682854f1c7e044a13dc4b1089e09ea1dec3050e8509ee423827b07a60ea41de879304e60a9c38e43bd84f612c41de83fb00d60bc66a6805484f70f4c25883bd07da14ec02785510b4a12d410182f111961d0c13d81090dca0c146c544b59a6601ac258853b077a0f4c6e283ed018e0ea41fd83e30782033c4e3826508360b2c0a28919096a0da21decdc50962153c1e983bd0625138e07484b70a5a099226dc8c9051a1fd21dec3ed077a232c0c443bd87520b741de8793094f1c7413943bd8bea299c2538469077909ce139827a896301ac18e8dc509620f9c26584c7842e0efc23ccc79156a11e41e28b40896b12841c544b1863a01ac1e9818901d223845088459019e031c1d483ed083605546a6446f942a083c70e411388de044a256c231066d09c607380e304e20a92139c28d04e50b9e07488e10311001e0748007031109ce1398898850703a41da421785ce0a0c10b44a780821d2c251c37903ed11e663c8b3c804f00ac013443389221f0a215c9191219106e2fa8d3f14cd10562b48478880720743e54029804a00a2013c023004e2c0a1f5c8fb051a1ffa08cc1390231074603881d087d331bc639839f18d90f4e02b806a87630ec41e98c1b07922c521e9c3c5078e2c721d8cb19182e0f2c6134247832a05ea03dc9d300f508be123822e86cb0d9432543af869e12b21b2c34f06c9049e184812684b7096c2c242ff8b620bfa1c1c30f0a910a4e00082928153000405443758372295a1a5c35d0cd90c3602b88a885970db41d742778fb20a2c384425f85960b345d3423d861a202a0e6c1cd0761056e20a815b198108c673a869c845b08b43b982f70ef508b617e8305116107c66ff82f7060a1de20f6c32d00e907560738074828300540a08a5c839b0bdc1828746825306cc094406f879201ba094c5ab0d61046e2d589831a710466041823c822f1ff408c8cbd0971044e0e6840a815716a427f84b48147140453c405789f604a46b08057000202ac05185f103d6202a051c0ab0252358405883eb0efe028c02b8001022607ac3a087e50fc61f543ef877d0d2219bc0e1867706960fa433287d30fae22ac0aa87da822702ac0948d6103ba02c41f580570002116c08d81ed03aa044c08b41d58146088a089c1b909a6013c06780cb00c6044c0f88cd3110e2114398834315d5045e1f58001022d046e3a087e30fbe097c3e840ab815604a42df850901460f341bc80011cfa000473f40ab825216fc1f5850904aa028c02b80010a1e02fc48583cd121218c41bc80ab04ee04b414985f70bf607545bf84ad06d231b2055c1291ac20dbc48580b107d61dfc0518001038615bc0f68223009e032c6d4815901561cc41ce811b11c60d0c38e847d045907c60f88d84825308c41c183e907d6028c000812904460dd2094ce3103ba22440208d3303f204a41418531080612c2094c0c70196033c0948116875b0e7c6464283861e1932094c129050610ca1c1c0a3043a0dd6118805700021d043f287e3037204c43e74337819e031c03a4231870608c42df80a304b207bc20d425983f201041114231814608741c141f18a46362a055c75510c620fc42e85ab05fa38e2051c4fb014602ac12c81ed01621dfc12a821b07d238c41f581dd11220bd402b80010a1e02fc1ba81ad052617dc2fd81d703e2052c21581208147000417a80a304b20eb41f483eb022e04a42198d850686) (q (ReplayFast.packedGroup 6 0x212120c4d109ca08fa11ac8bd07c507be6c2888482bf1be406880b1046902be0578b328017002c0ef80dd02be070c40883110a91057e0ef800b0bd21b4c0f780dd062233a402b84fd0622295410f8d4703f208ec29140dd818a033406e815f0356090c10f41ef8016077c18881ef0482070c2e842418016077c0f7805706be0c4467484fd0ae61b4c52a821f04820ce20f7c17301b9077e02b84fd07020c5c0f7828303bd0b7623582f28507070c286805714aa1be410f818112760b942ba85710a09077e00583170a1a0b740f7805709fa0e0410f800118ae0b94141810100ae140c0d18459085226640ef41ef862e015c27e85730aee143410f81ef01d2175a16ec381038e204402b84fd0b7a0f9c068821f0a92173404082dd0ae615c40d184128baf066c17281f88ba721cc27588748ba320442a44381801600c406280cd01ba012c03a80970701173e07480550825172e58086c7162516d615381f28a2707cc209450b8a9e115a241c0011cee221223fc8c70f62120c462430789d620da120c78f096d039e692885c80170c1c37f8307043e0904005821f060e0c5c02b84fd0b72039c12e854d08fd0c1e00581f3060e015c2868412860f087c00585cb05ea0c5c02b84fd03e60fb42858df5060d142e2dc84850a1622f429c844b076a066c5a6855d0a25002e02b821f09fa173c02b8d0d001629541c5821f0b6a07e400880130472078423d400b8b6a015c06684fd043e002c2e7c2e5056f03a426b400b83f2002c15b45cb8b96173c02b83e7043e38c418345498a92087a2e7c5cb038e02c42868271062e07cc226844f04c614fc16145cd9022015c10f8a550a0a0b941bd45cb80ae0f9c27e85770ae6087c2da85050b930b942a683168b6b015c27e85730a1a0c5c1bac0e9096d0cc62da837485bf0b7c19844d9831a0474198c33100e9124626784d888ab14fc217845484a31244128451f8002147a28ec43d04c5129e00080570a3911560008454860f0004183833a8827000430f4179894e1c64557408587c60214209817885cf015c173451f8c521e9a238c51f14b220ea22ac62510e510c61a28d5d06c90ce623d833880e710c4039441388e20f020e8c4e3095e074456983c7159d074645181d1078e11520e8cc9b08260742281c695106a20ac40a88370a0619e2198c33104610ebe2b2852c860f0c1c30f4345875e0d121b9c34f06a21e721a2c3730689170e1c381ad058e0a022ddc0570b75094612888808b83379411d45bb8d8603422d8c0570d6d16ae42d848710c514c629886928b4b03a44a2828e8b3f07ac465437386aa0dca2ccc0e9051e0dbc0cd456188ea1582164c2c9162516360dc81bd0da1162e6fe8102877b0ef43378712886310c424a88888b13000449c458391de37b41df457f800219421b3c0a100620d9a2bec283022d15be0b080fe8a27045c42785128a6b058c1708d20898f320415d8c548917136c1df41038062040a0ecc1d911aa125447241d98916123c46c418b915a076446a818b0edd12fe26384be8903339423c437186e22ea20c9c5150325012e0d0804a865f16f43b342bf869e214a11fc44f0901026e04b809a8327068411f404b8326012a151c145054509261088ce918a5054e15f8249065d054625c815302a22bfa201c40316b504de26d81370e61130e07e80fb002d091e1538247054912e65cc8c71029e2cea244c7a705221b6a128c4890f49091612887eb048a0f1459644ad8c8608da242c52d1232106a23fc33303350dde139827f07810c0e11b85850606190a073c2a7054a039c6a142cf8b7a126c2c142c98e4e2d22162c00111410b0e000882e858327bc5c24273922a09cc1e041d9895a11fc46a40df876207642ff8613057e037c12884b481bf121406f42bf86ee0cba099c829106220bc4198133104d068e26181a307610846108825f857e097c1648b7a84bf0b0c1608b868423084412f8c05059e2de215fc2c5057e0b1c5da426589722bc2044c137011102764e8826504960272210cb69062d05ae0b58161039510760178a7e870b108420e42bd993a32ac1cf8c96801f003c34b41a7887a10ec15e412b834e0e7c09542b38a6a043c73841a3859a0acc0d1417b870a05ea2acc5591be915a665c8ccf073e33222b3cae915de0e7c56f45598bea15622b2c8cf017202f41cb45599c62398a2a7c44911b9086610c820f1561152652a837a8a7f132c08b45318432083c55643f3877e09fc1f941b18362326a296c5f5121a299a295c21f062237d20abcaf101822a8a06ec1570e7e037406dc0db00c9148e2fa80b10619144e6c288d4883b10745d4441f976a107c64d450d83d6087a040c081077d0cd616f82e1066a05e403a41d1803230dc6218c591926325401a81d0898720f459a84c3078e06c415d8c5a8a0b14340cd4501816e2e0a1eec3dd033513fe2c58acc890b12141e28b670aca2daa235c58915650fae23583ea89df31941e38b38836306c45aa44e9889a0c7226dc00d12550c6e5b4831a8987301c62c82bb19350cd603a8335046112165a48b5f0aca2d62099c48502651046261841109b5138e56b8c97074a32aa263c8bb098d136e47b8c1e898f32fc2098cc6898730bc47a8c1a897f335c661841719a112e63de8ae108262b9a23fc47f11a512d61e483cb192512c64a18bb0894f) (ReplayFast.packedGroup 6 0x29c450d84ee80fb209c415883b106a1c041e9875080f7075400380010fa601ec17a82e70d5e338c2d889f7038e006c3ef83490c9101ee00380010fa60b9c11286af19c6034437c89f7038e006c3ef8349025e361414a84150c1e08f2034c057000203a416d806907ca01ea034c05713a228ec04580d50bea0144034407b80ae0b6c07489d100ae027c0188a3b142600043ea8399050206b409082d10f9d01a602b86e907ca02f446587df00d21abc6fe807b00fa1f643dc8409076e102a03ec0570142284c3ea83e50fbe232c374807d05060ebc1a084a11a42128c313407d88961d0411e818f0fc501a63ea8a8f15120984548837f0aca1f6422587410fc6150c0c7405f80120fda02dc03503fe016a026ce3100050026254800900be13ec034835d00ca013423084d101d2135c03e869d08760e54206806d080a03dc06288e280fb01a407484fb06ba002426884a91516045c22a873311c21abc294817c80d3002426884a9030605fc0cf81a102721abc03480570d6a134411881f30b1101a62548009030613440bf81390d5e04d40d0819f009a11842de84ff00d22384235854f02261152034c3f100cb0f9c1f2804d08c200242548069026a0192034c3e709a205f46fe80658a9e102c08b8732809b002426884a919c205f40bf8d2700fa34a41ae89e114360f941f3869d01ed0026004804d00ca0f9c245406580120134268806501020efc0068011071a3644099822308bd019600483db07ca01a40048ce1009a134403a851d13c2136c1e0404d801212a421489e11a4e06440268d3f02c2113c22484d107761ab44c883e507ce0194034c36f051d01961e080110ada135c13982ed13d20a3a026c4d1095224540c0404b801e2752022c21d000d002606d80450012012c1ae817302c21344074831706da0c74032804d002202b403489a5011101961b6806303bd01361b68115066e077a025c04d0062025c18b836d022a012a026c3e709a212a40c08cdf03960c32004c04509a216f4254844f1c4e01342bd8597001206042118a54809b01141f3844d01b6113c71384d109520d2c26d8173047601340008313072e015c032802f0436031c0d58a95044e04ac19d40658332002a026c311000e16c2022c0db095204cc022804d089e15342c582b71911013602284a901b6013427d8084809b0674254813309a205cc18e831703761d82022c045089e03ec07e84290892134406d811101ba12a4099856309f60fc43508501080201d40088161047613fc1f18609009a0b7418c81fb03460ec40bc869502960194156404581b6389c6c884db0222037409982150d4208ec2c9859109a216f42548573000213ec1f88c5f05de0c4402240658346019406f42ef834605e434a82ad860e20aa10ace271b22136c06e84a9026613442de857b02c208ec03a82ad0d420f8425b8215043e0c6a156c4fb07e108562fa83e10bad04ce1b68891062a0c5c0ee844f1c4e364410f411182e6162c1b38597065d03761b583670321036e27d80db0b7a12a4088813302e615ec23585970aba1a841ff800918a603742078bfb18da2b1426a8c728223036c07685bd09520d0c2bd85970aba1a8415682150002044206ecce5042e0bbc06e8084842b115c0048d05090104ce06d84a90002040e051847881b7036c0b08173089e1344254834b09b608ec713844d08c216f42a88dfb0a760e741cd81a5042a040c05a85c30265040e0f8847881b712a42de846b0aa10026004810301b6162a10ac9d5066e003a092c1fb000e0852088c449089e20ac418869501461d4408883830372049427585e7106e19641f288ab10590bc60d282fa85bf0c2c03a42c586060ad616f84ac8487163c2cb857a839736a400341bb839636440be4143905e1c2400d808f0b95043e19a827081ef217c38e82c481ab0bc41f6401b8e761e5c12187a5003611943d5401b80361e4406a80570eed035600d8791051a1e9a00dc2b50f520e0412187a50b6e050c2078563037636546c286770c421a9c17e87a3061e1e640878dcd05f20bfc1808a9d0036146c06a80f6861f03a429e836506c6122433a851e85fb365433b8d850b6e06ec088853309ce165432e892d14fa0eca15ac381028616e422587a3056a1e6429d83110aa10ad612187a50b6e36546c2892d0cee188415a88b48287050c27d848882871e8412187a500ae1e9c2d98e3b0cee17ac146879104861e9402b80e90a3e01540f5879905fa043c0a1879684f30444473424384861e5428f82790661090e1c0879d061e1b6c12187a305221e9c02981b907ca1e7c05383d4861f015c3d3830f051a1e42272c11110090c3e12187a3022203a402a81eb0f3a07743cc82fd0a6e377431186691b760f9c3cf4243848611343d442438f3a03a412187a70b5a13ac28f8291051a1b6c3c8805503ba07ac341879884870f94265805701421b6c0db854101d2090c18782790f2a23bc23c8797062e04c429e81eb0f560d8c4764381860a1e5a198c0570db507462d785a9111d01960a981d1048a0ec2025c0c5009601920f7c33103dd0dee1f38a16835706ac2b7839c8053009c01442f380ae173a172c02303ad016e00e805a85071594533426f89960bc430e412984de1e740948862848700043bb8790810b06941f884fd09fe0bea022c21f0bea15640fc837b008a)))) (q (q (ReplayFast.packedGroup 6 0x2140bc821900f61f82059c4fd01d2033c04c800700c2018c058836f00aa046416a80cd01aa106c059852d097a08cc0f6849f085e03946734119800e02640588267011207ac06780cb00020dbc02a83b5138e135c00d85f1097a046209bc1370131033621f8564806713f404c8055019a032c057803311960352019c36f0196044c357855d019a02c412e81f70066116418e8154826f0dbc0894099813213f204dc69519ca046439e87ad0f6619ec3d84099826e026c11c8dc50132020c5c286bd002a01540a8821b02b20e244ca8317031a05320acc151013616144e980cf0589054609b809b0472026400a805502a22654108841282a308e40418b850d7a00540088389132a01140fc8d05029b142c22c4137813608e46e282370aba00444e985b906ea0a1a08cc15109722d0c0a68ba2813706244e98112813302642bc836d0136033c11b84ad0b0a0db415a82cb0089026e0898188813308e400a8579054e12b202ac1c309fa01546db8119047208dc404835d1a8210b426d405589fa274c0048055013215c4255809b076a00cc228409b816200240e1825d09b2114a04cc055016213f44e980090386026c2b9852906ba01d4357811d08b200cc0af800706220fea02ac4fd0132015404d835d047600440fb81d4813702c427e81c31b8e13fc357809b04cd015609b81c30d5e026c1ae84ff00a904de05889d3038620446e381cb00c6018403a838b0a5e0e34221844b09ae0c5c12e8044813302c427e89d30012070c2bc84ab0132044c03180611b52114c03a83fd1a5604dc0b8409989fa15e405889d302b21abc04c81650bde292c6a34159800e280a0a4c00104ed025e5c88220806b0f5c137401d806a2e9c074801d02b6056410e815d09fa05a45848097019e05220b4c0cb00c9057601a8159043a2f0400e8bd301d200044cf839f178e22f45a6843f09fa271c1da857d085e174a0acc15b17a605640008bc107520eac3ea415b97a600d40ac800117822a84111815a806b05640008bc1006a001c5508bd302b70e943ea4159970e083c5e9403597822e1c0158001133e07ec0eb85f90b8a185c0ac800b04362f4c5c480cb16120f1c5e489dd178e0e7c01d803482b300740328b09012e00740328b0901d200045e0899f078e0f2c1bf84fd07ee0fc45e48bd10b7a129426683d707b6043c2c3406589fa0fc41fb8065014105265e0899f078e0f2c5e48bd104de0ed41f582ed03e1025e27e83f107ee0194100403589c20e444978034803b2e1c02c801d154101665e08057012e2f1c0218059037e2c2204bcb8717822f4c287805b8056000410781d71b321cb202cc3c703b62f2200ecbd30002143c04b89e5003a2f1c300863f0a2a2f4c4cf8bc10cbe103c4cc8e3117920f7c1f284fb078e0f145848bd109660bc40b2403587a21a1c5c5401d971200045e0820909be00d400e81d70bf2185c0f485fb0b8e18042ea83a5144a0164359805b0b5a0e4a035c2af00d504d61eb8d288267119c4ec8015081504be0978499091e1efa097c4331205017602b84fd01aa015c2ba8571085a017410d88cb025e0dd422c8133087e0f72099c26d062d04be2b8842d00ba086c1b689d3112a112c30482f3048e1c7202ec00b00ba066201fc1bf13e600f401f816481a708043c58b3505910216128801a80f3067c0cb817c80ef04ac097807900ee00441ff808501a6134411f812b06fa0b8c10f866281a7021409780311cae034c22c80a1025605a4385837c810b08ac050812b025e00c472b83ff085a05a41be80850a2e04941118068825f00c404f40d38896113c09583ff00620d9c04f83f701aa069413f850707c61d8445e80d2825705d4493812b0b1e165c2bd84fc8257015c44881dd0256087c50987f2825722440ee8315025301140014121866e0ac40224115857e045441d8347117d04562b18357148d044e00582228223056c154810f09ea364a07ec15b055613d40ac401782b60ba42f2801681f713d46a140f785c20a9a06fc519080d0376000812881b70054006823304d1031608681e8815b10a46a4406b97f202b46198c61015217e430b80c503fa31ac06d8ac3019600b40358a77043a30f41d48257116e318a06dc4df015217ec2e385f90c2e07f400083a5149a27d434740c598c213bc5fc80ad186602a42fc861703fa0b0461e8257116e076c63140ad818a0a4405640c598d62fe41078c6100022dfc2fd85c70e5a318c05680bf018a01ac45e8d051332156431d84ee818b31ac5fc820f18c200045bf85fb0b8e1cb463186010c7e02b405f8ac301820e9432f8b39081e266463283c518d2344c415814903e502b60568ac3008231840628c690796036a062c0ad1586010406280db9a022ce2062cbf9000231ac1078c6116fe17ec2e385f90b8a022c277899904de132c63183d109ba38141cf8427071d02b663580ad1442013c06282230016000438240c5818a02b463540c597f231ac107815c806f00dc1d08910815b0e946304097842627941d181a8810314ec4e3406b812e01ac5fc821b18d60204619868d0c0602a4630409798d6001c10d8c3300c2032c63080e900aa025c1cf8c63130e13ba04bc001103613bc12b8b85187902060408c330113086c003408189be07741078001010213cc28783f10e0a232c6a5408198c20e7c6318043037e) (q (ReplayFast.packedGroup 6 0x1c03180610af2186201fc385083d00c602b8077013e00c404280d7007e132c22684d1089e039c08b8148807f035c042805700ee027c018851514261b840d3809d0b7e0354034803f0a62055405f837f0291035e04280d701aa02f402b82da81af021402b8077013e00c428a8a130dc2069c04e8dfd0142132c226844f049610241958117031203ac161408580ae01dc04f80310a2a284c37081a71bfa0c4410f82a7010a096c2ac80d7099611342278409022e111416c82c281af096c2ac80d5017a0642042c0570dc2087c28a8a13034e0c4403b809f006202746fe80a1023e0f940aa8453010a05444d180d6810b16fc28a80570142284c6fe86e1034e0274188811f07ca01dc04f8031043e0554229854d010a06540b6812b07c505b602b8077013e00c42df8dfd0a2a284c37081a706220a9c050854d043e027408f83e502aa02140b681f3169a064e08b82c282ab0d042258234810b015c6fe8515054e114c0aa811703261104042419380ea111c0c98558823f09bc69480d5089a1344004844f023e0a7c073856080ef015c28a86e10b7e274403b81a9034202640c841a980ae14544e885bf035200fc03441a9942607d20d3c3cd0b7e088c2518002834337f40d08311054d06862a8853b054d01de03b858a821f043c0f9419d90c61c4c02987648337032c370412b8256111a0ccc009020103f6000801901f904ee24e813b038a05f20c8c07f05b216220c4c6f3050a1f620bfc0e902f5054e0e18da90196054a0bdc03311c105160e3849b028a115c6f2843d00e905d600484fc82e700cc2fa41118366006a002c005022105c6002827c802f001400b416b800a05aa0b3c00505bd0596002849080170014005410f800a043a0afc0050405057600285d682b700141264159800a0dda0aac005034d054e002817a82a300140b2414d800a08c209ec00502cd04de00284d6826b001419b4133800a12f2036c00500d904ae00283c2824f00141da4125800a0e7208cc0050699044e00281b4820b00140cd4075800a01d2073c00504c50386145828d0e26015c44640df83722502068c89709e1030618b809d800a12da04dc4cb057901962fa80d480bb36fc35c8126807f07ec0038204806f112c02e403580120352016c037152e2ea401a8bb107960f145808bad005a026c09a8a27019602745d58bb3073e01fa01acb7b006e2a5c5d980350a1e38641078037152e2ea4000837113ba2eac00e839f01a100d65d98ba900b62eac01f803506e100fe01b8a97000a00fa01bc037041a2dea01bcba900022dec5bf86010baa0194580837101820f2c01b8bb1006a2eaa032c00116f62dfc2fc85c500ca2ec41e28bad1a5204d41e88bab05322eca032c04f0002132c06980650a2e01a45d98223074a0bd423940d3800a044c06640d1975227ec1b8840f082e04cc5d740c586e620ac1aa87b0808f001402340a98762054c12280d1154d017621c803509960f344e382d6807717fc30980de8073112c18b40058072022c09580048073274c44881dd06da00ec070805d1122081c0008039134e095c05486850c0e185c0e788b7137a27744dc40a9912200e44d38257009e00ec082805d040e000426f82270b2e163c1b6859d06de0c5c2a08e0509e226e428785110b321d3c40b837b1c72120a01cc03b112200041b6836f062e00e46f9895504ae034c40a40399122017426f8227015217ec2e385f90c2e013c08282070b2e163c2ce836f0a8211bc278850f0a22104c2cc84a700720dec2418e811c72031201cc8911402298c49782cd00722fd201dc10500ba224410381dd043a039c4fc8959135e0ea412b803a820b0bd4082403b845e00ec51441059122077402280e7912207741b7822100060664135405d80ba28e41b585a1112207744d2836f140e000412b8819064237cc50f40d392ae253c15d896e80bb0174113836b079629d42bc836080bb0004448836b06de37cc4b58a1f13b6281c12b82971031015602e84fb01a60c4407384a504a60152073c3110486113c02e805481a7017427d8311089e034c255824300ab01541fb40d3862207ec20785b905ea039c2bd82430aba015415280a101a5017627d805d089e086c2dc82f5020a039e23e800101cd04162bd84ff0aba149c03f405d889e01741fb816903962bca02ec5b9089e112c30483f700ba00042bd82bd0036156c12840fd8182025207cc42b1a7d034625a8a4e819b00cc17340bf8002229c3ea403f819600fa059c033051d02c61b5813c815f0c44003409b94ee00ce02b803280df11f403740998a56088a043c59f062d01fe03f805710a1011e023823880f709ec00d808f0dd101560058312806713f401981c7013202c41b78055017e16f403d800707ce034405784cb03c61a1c35780f903ce157468e854f0af6102c193853f058603ac043407b8132282c019809906de044c03080630162071c02a81dd04ba02240f589b50996078c03d852909ae0cdc12084430616041407e853f010b00042c3407b86de11ac25e8249138e026a019c0b30132000402a801b01d213f41b78137006600446d8823b0aba0ae420a8125010a1f7a019c4fd0166026409b803314aa02c407482670002015400d81f700f6049404087df047a02164a687ce80f70264074800106de015453d8229076a135c6a38d3f0d7a) (ReplayFast.packedGroup 6 0x23c04880a9014e11242a385810ba502a604785330c65029e43d80a589d6151a048c0010ac601640888130811f012c0478090803b152c00e40918002222c39b817f1c41012e05380a50122113c00080a9092a121c2bf873310de113401883050aca0f9409d80af00960a02054c0a701220294227800101520f94008844d072a1514057c5250e12163443688d110c902a605380a5089e1ccc29280f306fe12ec6df40a780ae3672052c465004a00041828dbf0c5e17ac052870d074e09e44f688790c0a2112052c05702fe120a048c0010036024402984928123029c04880010036029438640a78002006c048805702fe120c052c30501490246000801b01de0d6c2b183690be600b2047c05700021c44029808f00360d6c077809107ca21a40328499014e030a048c0010246221a047c00100ae1c442b18059110e07442318dde80b300441f2808100ae000402c87110ec61a544478869037a014c2698353014e0f542128d9b10f90166074801107ca020402b800100b201743a886cb0eca23bc2908353037a046c2a985550c5a1d7202cc057011e20ec389886b033a10dc43f844900da21dc1bf80f315ce012c02c408f80ae09d4380882d086e20c4224806d0eb220ba040c05700021c14431886110561d540db813080f7009418b859f02fe0fba036c4711a6900ee01d85a280cb023c048801a80a3001402840558af201542ba8035099618c424f842d0422031423f4055899613ec074812707ee015422d84590aae127c21f838712be245409a4055899615d41fd89c70102242427d82d5093e01541c388bd043e009202ac91b07ee257c0678158800b001c030803300c6015c27e803500aa001410e806501f602bc0e380c700020534036843100f50196019835f09ea04846d0847a800b0194044800700c6015c27e803500aa02bc0e38033062e00141af85790ae60a8406380b30152063428540af838e031c089400580ae13f402a80050066022454a8512800b001c030803300c616f40e380c7000901b616781c7094a112421780c700d901960198089152a015402b84fd006a02bc22780bf02020d7c152851280ab015c27e80350066001c0668065018e033c09980d1015e112c13880b108620152058c35f0af215cc058816311b9034602b84fd018e033c032803502660224019831701a20d7c2bc85730152189c0d740d1800e018403180fb029a2dca032c033000e018410e80d100ca07e40038459023a034c68240d180ae00cc003806101a1033602b8033000e0184066821d08b60346068818503f1034604084fc819b116c019805709fa00d405780bf054a0d7c0448a950202015c28940bf80ae13f401a8033000e0184031855d028213d4673833901c604d2059c05709fa00d406380b3089205141af82ce8167015c27e8035000e0184031813f00ae13f406381c7006601d408380e5064a0b3c1af847b05d2057c02240ab8036053c01540a982be0532046c10f04210216054810280d70b1c035408385d609c203dc54b005901de10780d080d320d4337883a80bb00041fa402b80560146111802480572e9401580570a1e00945cd8b79043a016c5ce8999173e0f1c3708afe80572e6c27e8169006a2bfc1e383cb173e2e8c4ee8579173a2e641cf80c4803b040400e4025819a01a4012802b029202fc16d844b0aca001c2278c5f0b7e03a400080d50a5a106c2af8379013a10541c3402b98be009401882db01d20004015807707ca02fc1bf84cb000e01445448ae311de01ba015c5b70382132433f8635005600043f287411b7e0004502402b804a00ac00085b70382132414586770bd6017404186cb00a2037a02ec0e918be16fc1bc8553091a000405585251409009603d8001004a1f8c3f2808500ba1d02042c00100a1017602e8a04810700043e8828b0e0501ee0a480830002044400d823d00f61ba438986cb064638f403b862f0bd602fc2728e0280f7000400d823d18be0a2c3f28a4906b20f9403d80510bba1f5a041c001047a052462f80bf00a2009437486c10d7e1f8c3f2874109a6020c03b83e508921f5c21b87da8107051c6c28e8713e2063c1a9810b021a0212012c0bf004a020c0154085804202342ef408389da000414586cb0a8e2812015c00101c1009614586fa803f009400f802b1505004619f805705ea020c0088add0a7214ec111800f1236021415381f10e3a113c26584090325021617a805715ba14ec116831f0a72020c0088035001e246c5388085054e0b540f880d50e3a17d4296859b094217041fc80b30002123c41d40b39ac619dc00086650512209a041c2f50022015c02f401185ea085c0e6853b15b9003611c8011001a00cc538822303ea000c135400d8166020c2bb80e7006608e411b855d002214540ae800c810708e404182370aba0cf40738033047200540f0800c81cf00cc16d400d84720044006878481af07cc03e402f805e36440b580fe81a704d406380cf0e2a0532065c4d10391027e00683ce810b096410e405f843a28b4111403589f600d402f40778e1a0a2c3ef406989f6317a01ac0350196034a01ac1c3001216ec034803502ee12ac00380c702a500d60e1803519be06040e589f6806b01a407680090686058401a8171021205cc0008057094e187c18281ee80d301a41c581cb14a901a60e180090b76))) (q (ReplayFast.packedGroup 6 0x6e00e85a4803300742cc4015803a0a3a009c01d0e65004600e80a0801f00741f8400b803a000c1fb400789fa000e27d800f07ca145c2838007000a004453383e30176000c2c8812903f20de414d4003800e003c0088a670a0e0f8c0cb81a5008e000c00283e515ba116c72e800b06d20212001c00f000a141c003801107c6065c05d819f14ce015c0df80030446056a008c00f0a2e015c0028025044629c41e0805f043a004c00383db07ca141c02b80110c620da40658469011a04142c480830909004e012800f07ca141c00380050446008402b8a7107821b8400b89a3023212841b4834507d1003e010800f000e015c28780050026066c137861b004e006400a817907620044000801b004632cc5ad84dd00ca0ca403b4023800205e4003850f00462d5c26e841900ed008e1e4814f1771006602b826f0c36066c003817900320e7c2b483c716c500660bc83cb078a0e7c5b0400780ae00140038e311722000a003c00f00ae297c1ef81db004622f421f800707ca1ed40218d9109f6001400c8029019204f40088211000216240f5807c8053003c01184fb0086015c6c888bd087e297c00c83e5000a00a4000811506c208440344029804622f421f8005006e0cfa00cc057000a00640008add0145008e007800700ae001404b400f801e0092010c01d10be00940008705037a13ec000882b00fe0204431889f000a08740f5883f05ee37bc239862f089a113c26585eb0eaa13dc0c38856803f015400b401d800a014200bc0250446005623c801d0066033c063800700c2018c196801f07ae17d403f8021167a07ec640821d025a03d40fc8017004600541dc82d31a0a3154206845d01b231ea00fc01d08f2001c0308063065a04d400080cf03b6007c59e80d507760efc003806100c60cb409a81fb018e033c074802908da31ec6408bfd043a008c0eb8583002e17e41698c5500b2185414e4029899e0594082827f05da011200fc3bb0066008403f817b1136164c1f9843d08ed007623c861b08f20f5c00c801d003e008656583cb075a320a00fc85f0033143c23c83d70032007c1e58b11167e016c5a2401f9802320c02d8c8c803311e41f2850f07ae31dc63f84dd0002004c0158b3d004231f423c8a710782006401a8073085e37245fe854100ed007663e8b3d0116006600980010155003e0028222801702ec03c80b709850016007800b006a001402b800100fe1624014804b0869003e005800f000a142401280570032149c133821f01b604e40cb80b91b2228d4137817c8033003c012800504361a0406a80310996003c0028025043638c400580350a1223bc0a381fb0a2e1a0406a8541013a15340e2844f089a13040be809f015a060403788fd003a02d400c401d80ae11141328411097e000404481e50b56332a007c5f5004a232c10d859f000a0f94284800b006a015c17a8517005e00c404e854d00760ccc24280f90aca10e400f801d0476136c007401d806a143c1278d21030603b4000801c803309841058071003209840d682e50c02176404a80fd0ace00f41e38402805f021c012401f8b3e00e42b2401d83f6006404c83b1034609540e981d9003d003e00080d68017001427d800500ae002c00e800f07ca013c1a2836905ea000401782010e0a218c2ee8854805f000400d8d7901360c5c033844f092e01aa007c01d0016001402b836900020bd4007807d132a16d200ec00b000a015c1a2836901421454012821f003a0f94718816f0b0602240d8401d800a145428b802f020a154c02b834506d2028417a801d00da12ba00ec12f01b9002e002802500160f9402b8311068a0da405080010102006c00e804d0892132c0338a711af20af421783bf093213e40d1883a8017001402b802506220d1417a807b1b0a0102002c00500160fda01dc60b018100b61a1808f0af5002e27e8009000a002c2de84cb0af6023c2ae84d1059e028401281fb01221504227844d0622014c02e840502b20a940168065169e0ec40d881a30075024627e8009000a002c2de84cb0af6023c0488101005a00042a5400b81d213f409b800b005f00942e4821e801713f409b8005004a086c2a6800f005e03dc2104005804a0014005402f812602442b984a5001216f401283f1062e0d7c22482a1043e00bc2a782a307b214d2049c02501220024252835f0582087c68e800f005e153a048c32f0aba129427f8025062e0a3c0f58526811f0d942ae8344811705d41fb404d87ca015c0b7808b1c62013410f84e8811709bc271816f03b60e5c25a8735095d01b6032806d01260ef2036c6e30cde1b9a00ec06d003900be007802e81130bd4000808110c620ac292889f10ae113c239406f9a9211d202ec10101e200b402e870106aa1b7202ec351069e006a014c06f00b9009e014802680df05fc253406b8142050a02cc06b098d010600083a6807b022c03740138026001c6c880410439004e0448d91007a17a401a801305ea13f467b808f083a0162047c00101da013c02e8657074d014e2f983f6803f062c2fe81570c220a4a00cc01f02962ab400c8b14804f009c58a802116f9012e047852106121314052808f061214842d3804b0002024438681b700a60acc3c1884510f214f408e83a7004a01ec68440a580ae023c0008091014a15ac44240a5814a023a048c04b0002) (q (ReplayFast.packedGroup 2 0x3c2688075000216f400c80e90036000c0b384430092049429f400f817a003a00ac0210029004e0008012803f00040cc401b84ce0052000c0090022113c00280010146007a001c003003500660018018802b000c00a40138006004a00fc01f000d00862fa800e8037006c012401d807e12c2007c003001d) (ReplayFast.packedGroup 1 0x16001c2658003000216f400480050022007c0168017003a097c16140038ae6004c00a8529001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22673 : (runProg 6 (evenMask 217) (s22673,get4 s22673 0) p22673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h76 h86 h88 h90 h96 h100 h102 h104 h108 h114 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u118 (R u114 (R u113 Z2568 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2572 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2573 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2574 113) 114) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s22673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5271 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z974,Z6314,Z974,Z974⟩,⟨Z2108,(R Z7234 u82 82),Z2108,Z2108⟩,Z3495⟩,⟨⟨(R u65 Z233 65),(R Z5408 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1194 24),Z6713,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2351,(R (R Z7651 u98 98) u122 122),Z2351,Z2351⟩,Z3765⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5783 u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1404,Z6890,Z1404,Z1404⟩,(R u63 Z2814 63),(R (R Z4785 u86 86) u90 90)⟩,⟨⟨Z721,Z6120,Z721,Z721⟩,⟨(R Z1736 u50 50),(R Z7047 u82 82),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u63 Z3237 63),(R Z4999 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5324 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z6446 u122 122),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2155,(R Z7257 u82 82),Z2155,Z2155⟩,Z3575⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5470 u100 100),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1273,(R Z6747 u122 122),Z1273,Z1273⟩,⟨Z2381,Z7708,Z2381,Z2381⟩,Z3849⟩,⟨⟨Z576,Z5956,Z576,Z576⟩,⟨Z1452,(R (R Z6916 u82 82) u122 122),Z1452,Z1452⟩,Z2978,(R (R Z4816 u90 90) u100 100)⟩,⟨⟨(R u79 Z749 79),(R Z6168 u122 122),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,Z7112,Z1822,Z1822⟩,(R u127 Z3261 127),(R Z5081 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5345 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1078 24),(R Z6536 u98 98),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 Z2224 108),(R Z7424 u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3641⟩,⟨⟨(R u24 Z365 24),(R (R Z5543 u90 90) u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1300,(R Z6790 u116 116),Z1300,Z1300⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7758 u98 98) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z4191 u86 86)⟩,⟨⟨(R u79 Z658 79),Z6016,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,Z6974,Z1499,Z1499⟩,Z3071,(R (R Z4921 u76 76) u86 86)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z6210 u82 82),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R Z7136 u98 98) u122 122),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,(R u127 Z3298 127),(R Z5154 u100 100)⟩⟩,⟨⟨⟨Z173,(R (R Z5380 u86 86) u100 100),Z173,Z173⟩,⟨(R Z1176 u88 88),(R Z6592 u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2317,(R (R Z7596 u98 98) u122 122),Z2317,Z2317⟩,Z3716⟩,⟨⟨(R u65 Z441 65),(R Z5579 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R Z6842 u98 98),Z1371,Z1371⟩,(R u49 Z2610 49),Z4761⟩,⟨⟨Z703,(R Z6064 u98 98),Z703,Z703⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z7001,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,(R (R Z3175 u117 117) u121 121),(R (R Z4949 u76 76) u86 86)⟩,⟨⟨Z934,(R Z6256 u98 98),Z934,Z934⟩,⟨(R u104 Z2013 104),(R Z7190 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3417,(R Z5205 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5296,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R Z6346 u122 122),Z980,Z980⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7239 u82 82),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3521⟩,⟨⟨Z244,(R Z5414 u86 86),Z244,Z244⟩,⟨(R u24 Z1198 24),(R Z6721 u98 98),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u38 Z2357 38),Z7663,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3797⟩,⟨⟨Z512,Z5820,Z512,Z512⟩,⟨Z1410,(R Z6900 u122 122),Z1410,Z1410⟩,(R u127 Z2841 127),(R Z4792 u86 86)⟩,⟨⟨(R u15 Z727 15),(R Z6132 u98 98),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1772,(R Z7067 u122 122),Z1772,Z1772⟩,(R u127 Z3249 127),(R Z5044 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5328 u86 86) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,Z6458,Z1037,Z1037⟩,⟨(R u108 Z2166 108),(R (R Z7269 u82 82) u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3613⟩,⟨⟨(R u15 Z314 15),(R Z5509 u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R Z6752 u82 82),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨Z2390,(R Z7722 u122 122),Z2390,Z2390⟩,Z3861⟩,⟨⟨(R Z590 u44 44),(R Z5964 u82 82),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1479,(R Z6936 u98 98),Z1479,Z1479⟩,(R Z2987 u50 50),Z4835⟩,⟨⟨(R u79 Z755 79),(R Z6176 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z7118 u98 98),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R u63 Z3267 63),(R Z5086 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5350 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1084,(R Z6556 u98 98),Z1084,Z1084⟩,⟨(R u108 Z2269 108),Z7440,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3656⟩,⟨⟨Z390,(R (R Z5548 u90 90) u100 100),Z390,Z390⟩,⟨Z1304,Z6820,Z1304,Z1304⟩,⟨(R (R Z2479 u40 40) u44 44),Z7772,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R Z4734 u76 76)⟩,⟨⟨Z677,(R Z6028 u122 122),Z677,Z677⟩,⟨(R u32 Z1503 32),(R Z6982 u98 98),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R Z3096 u44 44),(R (R Z4927 u76 76) u100 100)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z6222 u82 82) u116 116),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1933 38),(R Z7151 u122 122),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3323,Z5186⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5395 u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1181,(R Z6618 u116 116),Z1181,Z1181⟩,⟨Z2329,(R Z7629 u122 122),Z2329,Z2329⟩,Z3722⟩,⟨⟨(R u65 Z450 65),Z5591,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,Z6848,Z1381,Z1381⟩,Z2657,(R Z4768 u86 86)⟩,⟨⟨Z708,Z6088,Z708,Z708⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z7013 u116 116),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,(R Z3199 u54 54),(R Z4963 u76 76)⟩,⟨⟨Z941,Z6272,Z941,Z941⟩,⟨(R u104 Z2066 104),(R Z7198 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z3433,(R Z5212 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5310,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R Z6410 u98 98),Z985,Z985⟩,⟨Z2141,(R (R Z7245 u82 82) u116 116),Z2141,Z2141⟩,Z3546⟩,⟨⟨(R u38 Z263 38),(R Z5418 u90 90),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z6730 u122 122),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u38 Z2363 38),(R Z7688 u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3828⟩,⟨⟨(R u15 Z519 15),Z5840,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1429,(R Z6905 u82 82),Z1429,Z1429⟩,(R u24 Z2877 24),(R Z4797 u86 86)⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z6140,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1788,Z7098,Z1788,Z1788⟩,(R u127 Z3253 127),(R Z5057 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5334 u86 86) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1048,(R Z6490 u122 122),Z1048,Z1048⟩,⟨Z2189,(R (R (R Z7291 u82 82) u116 116) u122 122),Z2189,Z2189⟩,Z3617⟩,⟨⟨(R u79 Z334 79),(R Z5517 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1292,(R Z6760 u82 82),Z1292,Z1292⟩,⟨(R Z2398 u102 102),(R Z7733 u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3868⟩,⟨⟨(R u15 Z622 15),Z5982,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,(R Z6943 u116 116),Z1490,Z1490⟩,Z3018,Z4880⟩,⟨⟨(R u15 Z760 15),(R Z6190 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1874 38),Z7124,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u63 (R u32 Z3271 32) 63),(R (R Z5105 u90 90) u100 100)⟩⟩,⟨⟨⟨Z158,(R Z5360 u86 86),Z158,Z158⟩,⟨Z1093,(R (R Z6568 u98 98) u122 122),Z1093,Z1093⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7458 u116 116),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3677⟩,⟨⟨(R Z400 u88 88),(R Z5564 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1308,Z6830,Z1308,Z1308⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7837 u116 116),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,(R Z4744 u76 76)⟩,⟨⟨Z690,(R Z6036 u82 82),Z690,Z690⟩,⟨(R u32 Z1512 32),Z6988,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R (R Z3119 u116 116) u122 122),(R (R (R Z4938 u76 76) u86 86) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6236,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R Z7169 u122 122),Z1977,Z1977⟩,Z3351,(R Z5195 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5399 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1186 24),(R Z6664 u116 116),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2341,Z7639,Z2341,Z2341⟩,Z3756⟩,⟨⟨Z472,Z5629,Z472,Z472⟩,⟨Z1392,Z6870,Z1392,Z1392⟩,(R Z2669 u50 50),(R Z4774 u100 100)⟩,⟨⟨Z713,(R Z6100 u122 122),Z713,Z713⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z7031 u116 116),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,(R u118 Z3211 118),(R (R Z4973 u76 76) u90 90)⟩,⟨⟨Z960,(R Z6284 u116 116),Z960,Z960⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z7216 u82 82),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,Z3439,Z5221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5315 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z989 24),Z6426,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2145,(R (R Z7251 u82 82) u98 98),Z2145,Z2145⟩,Z3559⟩,⟨⟨Z284,(R Z5428 u90 90),Z284,Z284⟩,⟨Z1247,(R Z6738 u98 98),Z1247,Z1247⟩,⟨(R u38 Z2368 38),(R (R Z7694 u98 98) u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3832⟩,⟨⟨(R u79 Z555 79),Z5860,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6909 u82 82),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u49 Z2920 49),Z4809⟩,⟨⟨(R u79 Z745 79),Z6156,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u115 115),Z7107,(R (R (R Z1814 u97 97) u100 100) u115 115),(R (R (R Z1814 u97 97) u100 100) u115 115)⟩,(R u127 Z3257 127),(R Z5075 u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5338 u86 86) u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R Z6522 u116 116),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨(R u108 Z2217 108),(R (R Z7359 u98 98) u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3632⟩,⟨⟨(R u79 Z343 79),(R (R Z5522 u90 90) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1296,(R Z6776 u116 116),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7744 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3880⟩,⟨⟨(R u79 Z647 79),Z5994,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,(R Z6970 u122 122),Z1494,Z1494⟩,(R u127 Z3050 127),Z4902⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z6198 u82 82),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1912,(R Z7129 u98 98),Z1912,Z1912⟩,(R u127 Z3291 127),Z5124⟩⟩,⟨⟨⟨Z164,(R (R Z5376 u86 86) u100 100),Z164,Z164⟩,⟨(R Z1155 u31 31),Z6580,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7578 u98 98),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3697⟩,⟨⟨(R u1 Z426 1),(R Z5571 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1364 u31 31),(R Z6836 u116 116),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u49 Z2517 49),Z4751⟩,⟨⟨Z695,Z6054,Z695,Z695⟩,⟨(R u32 Z1516 32),(R Z6995 u98 98),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u63 Z3140 63),(R (R Z4945 u76 76) u86 86)⟩,⟨⟨(R Z888 u50 50),Z6248,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u104 Z2006 104),(R (R Z7178 u82 82) u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3378,(R Z5201 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5404 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z6698 u122 122),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2345,(R Z7644 u98 98),Z2345,Z2345⟩,Z3761⟩,⟨⟨Z485,Z5684,Z485,Z485⟩,⟨Z1398,(R (R Z6882 u116 116) u122 122),Z1398,Z1398⟩,(R u49 Z2719 49),Z4781⟩,⟨⟨Z717,Z6108,Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7041 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u118 Z3223 118),(R (R Z4981 u76 76) u100 100)⟩,⟨⟨(R (R Z969 u81 81) u115 115),Z6302,(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨Z2083,(R (R Z7226 u82 82) u122 122),Z2083,Z2083⟩,Z3488,(R Z5232 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5274 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z975 24),Z6316,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2110,(R (R Z7235 u82 82) u116 116),Z2110,Z2110⟩,Z3496⟩,⟨⟨(R u65 Z237 65),(R Z5409 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1195 24),(R Z6714 u82 82),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2352,Z7656,Z2352,Z2352⟩,Z3774⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5785 u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1405 32),(R Z6891 u98 98),(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u63 Z2815 63),(R Z4786 u86 86)⟩,⟨⟨Z722,Z6126,Z722,Z722⟩,⟨Z1765,(R Z7049 u82 82),Z1765,Z1765⟩,(R u63 Z3241 63),(R (R Z5018 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5325 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z6448 u122 122),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2156,(R (R Z7262 u82 82) u116 116),Z2156,Z2156⟩,Z3578⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z5491,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6748 u82 82),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2384,(R Z7709 u116 116),Z2384,Z2384⟩,Z3854⟩,⟨⟨(R Z587 u44 44),Z5958,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1454,Z6921,Z1454,Z1454⟩,Z2981,(R Z4819 u90 90)⟩,⟨⟨(R u79 Z750 79),(R Z6170 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1828,Z7114,Z1828,Z1828⟩,(R u127 Z3263 127),(R Z5082 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5346 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1079 24),(R Z6540 u98 98),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 Z2225 108),(R Z7434 u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3642⟩,⟨⟨(R Z375 u40 40),(R (R Z5545 u90 90) u100 100),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1301,(R Z6817 u122 122),Z1301,Z1301⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7763 u98 98) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R (R Z4273 u86 86) u100 100)⟩,⟨⟨(R u79 Z659 79),(R Z6018 u116 116),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,Z6978,Z1500,Z1500⟩,Z3086,(R Z4922 u76 76)⟩,⟨⟨(R u79 Z786 79),(R Z6212 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1923 u97 97) u117 117),Z7141,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3317,(R Z5156 u100 100)⟩⟩,⟨⟨⟨Z179,(R (R Z5381 u86 86) u100 100),Z179,Z179⟩,⟨(R Z1177 u88 88),(R Z6598 u122 122),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2318,(R Z7604 u122 122),Z2318,Z2318⟩,Z3718⟩,⟨⟨(R u65 Z446 65),(R Z5582 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R Z6844 u98 98),Z1375,Z1375⟩,Z2652,Z4764⟩,⟨⟨Z705,Z6068,Z705,Z705⟩,⟨(R (R Z1549 u90 90) u96 96),Z7005,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z3177,(R (R Z4950 u76 76) u86 86)⟩,⟨⟨Z935,Z6260,Z935,Z935⟩,⟨Z2029,(R Z7191 u82 82),Z2029,Z2029⟩,Z3418,(R Z5206 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5297,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z981 24),Z6402,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7240 u82 82),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3531⟩,⟨⟨Z247,(R Z5415 u86 86),Z247,Z247⟩,⟨(R u32 (R u24 Z1199 24) 32),Z6722,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u38 Z2359 38),(R Z7677 u122 122),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3799⟩,⟨⟨(R u15 Z513 15),Z5825,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1411 32),(R Z6901 u82 82),(R u32 Z1411 32),(R u32 Z1411 32)⟩,(R u127 Z2852 127),(R Z4793 u86 86)⟩,⟨⟨(R u15 Z728 15),Z6134,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1773,(R Z7081 u122 122),Z1773,Z1773⟩,(R u127 Z3250 127),(R Z5048 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5330 u86 86) u90 90) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z6460,Z1038,Z1038⟩,⟨Z2169,(R Z7279 u82 82),Z2169,Z2169⟩,Z3614⟩,⟨⟨(R u15 Z320 15),(R (R Z5511 u90 90) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z6753 u82 82),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2393,(R Z7727 u116 116),Z2393,Z2393⟩,Z3863⟩,⟨⟨(R Z591 u44 44),Z5966,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1480,Z6937,Z1480,Z1480⟩,(R Z2989 u50 50),(R Z4861 u100 100)⟩,⟨⟨(R u79 Z757 79),(R Z6182 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z7119,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R u63 (R u32 Z3268 32) 63),(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5351 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1087 24),(R (R Z6558 u98 98) u116 116),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 Z2271 108),(R Z7441 u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3658⟩,⟨⟨(R u104 Z392 104),(R (R Z5549 u90 90) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1305,(R Z6826 u116 116),Z1305,Z1305⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7793 u122 122),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,(R (R Z4735 u76 76) u86 86)⟩,⟨⟨Z683,Z6030,Z683,Z683⟩,⟨(R u32 Z1504 32),Z6983,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R Z3097 u44 44),(R Z4934 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6224 u82 82) u116 116),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1942 38),Z7159,(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z3324,Z5187⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5396 u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1183 24),(R Z6620 u116 116),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2330,(R (R Z7631 u116 116) u122 122),Z2330,Z2330⟩,Z3724⟩,⟨⟨(R u65 Z452 65),Z5595,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R Z6855 u122 122),Z1382,Z1382⟩,Z2664,Z4769⟩,⟨⟨Z709,(R Z6090 u116 116),Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7015 u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3200,(R (R Z4966 u76 76) u90 90)⟩,⟨⟨Z948,Z6278,Z948,Z948⟩,⟨(R u104 Z2076 104),(R (R Z7199 u82 82) u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3434,Z5215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5312,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R Z6412 u98 98),Z986,Z986⟩,⟨Z2142,(R (R Z7247 u82 82) u122 122),Z2142,Z2142⟩,Z3547⟩,⟨⟨(R u38 Z267 38),(R Z5419 u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u24 Z1205 24),(R Z6731 u82 82),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2364,(R Z7689 u98 98),Z2364,Z2364⟩,Z3829⟩,⟨⟨(R u15 Z531 15),Z5847,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6906 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R (R Z2880 u40 40) u54 54),(R Z4798 u86 86)⟩,⟨⟨(R u79 Z742 79),Z6146,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,Z7101,Z1789,Z1789⟩,(R u127 Z3254 127),Z5070⟩⟩,⟨⟨⟨Z88,(R (R Z5335 u86 86) u90 90),Z88,Z88⟩,⟨Z1063,(R Z6494 u98 98),Z1063,Z1063⟩,⟨(R Z2211 u44 44),(R Z7331 u122 122),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3618⟩,⟨⟨(R u79 Z335 79),(R Z5518 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1293,(R (R Z6761 u82 82) u116 116),Z1293,Z1293⟩,⟨(R Z2400 u102 102),(R Z7737 u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3874⟩,⟨⟨(R u15 Z634 15),Z5986,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,(R Z6945 u122 122),Z1491,Z1491⟩,(R u63 Z3024 63),Z4886⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6192 u82 82),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1880 38),(R Z7125 u116 116),(R u38 Z1880 38),(R u38 Z1880 38)⟩,(R u63 Z3272 63),(R Z5112 u90 90)⟩⟩,⟨⟨⟨Z159,(R Z5362 u86 86),Z159,Z159⟩,⟨(R Z1101 u54 54),Z6570,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7567,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3680⟩,⟨⟨Z406,(R Z5567 u90 90),Z406,Z406⟩,⟨Z1341,Z6831,Z1341,Z1341⟩,⟨(R u49 Z2514 49),(R Z7839 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R Z4747 u76 76)⟩,⟨⟨Z691,Z6040,Z691,Z691⟩,⟨(R u32 Z1513 32),(R Z6989 u116 116),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z3124,(R (R Z4939 u76 76) u86 86)⟩,⟨⟨Z885,Z6242,Z885,Z885⟩,⟨(R Z2001 u40 40),(R (R Z7171 u116 116) u122 122),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3352,(R Z5196 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5400 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z6672 u122 122),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2342,(R Z7640 u116 116),Z2342,Z2342⟩,Z3758⟩,⟨⟨Z475,Z5640,Z475,Z475⟩,⟨Z1393,(R Z6873 u122 122),Z1393,Z1393⟩,(R Z2670 u50 50),Z4777⟩,⟨⟨Z714,(R Z6102 u82 82),Z714,Z714⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z7033 u122 122),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,(R u118 Z3212 118),(R (R Z4975 u76 76) u90 90)⟩,⟨⟨(R Z964 u81 81),(R Z6290 u122 122),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z7217 u82 82) u98 98),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z3452,(R Z5222 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5317 u86 86) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,Z6434,Z1004,Z1004⟩,⟨Z2146,(R (R Z7253 u82 82) u98 98),Z2146,Z2146⟩,Z3560⟩,⟨⟨(R Z294 u86 86),(R Z5429 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1248,Z6739,Z1248,Z1248⟩,⟨Z2377,(R (R Z7696 u98 98) u122 122),Z2377,Z2377⟩,Z3842⟩,⟨⟨(R u79 Z556 79),Z5869,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6911 u82 82),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u49 Z2921 49),Z4810⟩,⟨⟨(R u79 Z746 79),(R Z6158 u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1815 u97 97) u100 100) u115 115),(R Z7108 u98 98),(R (R (R Z1815 u97 97) u100 100) u115 115),(R (R (R Z1815 u97 97) u100 100) u115 115)⟩,(R u127 Z3258 127),(R Z5076 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5339 u86 86) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R Z6530 u122 122),(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,⟨(R u108 Z2218 108),(R Z7374 u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3633⟩,⟨⟨(R u79 Z344 79),(R Z5525 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1297,Z6782,Z1297,Z1297⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7745 u98 98) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3881⟩,⟨⟨(R u79 Z648 79),Z5996,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,Z6971,Z1495,Z1495⟩,(R u127 Z3051 127),(R (R Z4905 u76 76) u86 86)⟩,⟨⟨(R u15 Z765 15),(R Z6200 u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R Z7131 u98 98),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,(R u127 Z3292 127),(R Z5128 u100 100)⟩⟩,⟨⟨⟨Z165,(R (R Z5377 u86 86) u100 100),Z165,Z165⟩,⟨Z1167,Z6586,Z1167,Z1167⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7580,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3703⟩,⟨⟨(R u65 Z434 65),(R Z5574 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1366 u31 31),(R Z6838 u122 122),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R (R u49 Z2524 49) u50 50),(R Z4752 u86 86)⟩,⟨⟨Z696,Z6058,Z696,Z696⟩,⟨Z1519,(R Z6997 u98 98),Z1519,Z1519⟩,(R u127 Z3153 127),(R (R Z4946 u76 76) u86 86)⟩,⟨⟨(R Z889 u50 50),Z6250,(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u104 Z2007 104),(R Z7180 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3395,(R Z5202 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5405 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z6700 u122 122),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2347,(R Z7646 u98 98),Z2347,Z2347⟩,Z3762⟩,⟨⟨Z492,(R Z5771 u100 100),Z492,Z492⟩,⟨(R u32 Z1399 32),(R Z6884 u82 82),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u118 (R u114 Z2790 114) 118),Z4782⟩,⟨⟨Z718,Z6110,Z718,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7042 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z3226 u122 122),(R Z4987 u76 76)⟩,⟨⟨Z970,Z6306,Z970,Z970⟩,⟨Z2084,(R Z7227 u82 82),Z2084,Z2084⟩,Z3489,(R Z5233 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5289,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z976 24),Z6336,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7237 u82 82) u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3498⟩,⟨⟨(R u65 Z238 65),(R Z5412 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z6716,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u38 Z2353 38),(R Z7657 u116 116),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3793⟩,⟨⟨(R Z510 u90 90),(R Z5786 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1406 32),Z6892,(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u63 Z2826 63),(R (R Z4789 u86 86) u100 100)⟩,⟨⟨Z723,Z6128,Z723,Z723⟩,⟨Z1770,(R (R Z7050 u82 82) u116 116),Z1770,Z1770⟩,(R u63 (R Z3247 u31 31) 63),(R Z5033 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5326 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z6450,Z1023,Z1023⟩,⟨(R Z2162 u44 44),(R (R Z7264 u82 82) u122 122),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3579⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5503,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z6749 u82 82),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨Z2386,(R Z7711 u122 122),Z2386,Z2386⟩,Z3858⟩,⟨⟨(R Z588 u44 44),Z5960,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1468 u31 31),(R Z6929 u116 116),(R Z1468 u31 31),(R Z1468 u31 31)⟩,Z2984,(R Z4823 u90 90)⟩,⟨⟨(R u79 Z751 79),(R Z6172 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1834,(R Z7115 u116 116),Z1834,Z1834⟩,Z3264,(R Z5084 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5348 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1081,(R Z6548 u98 98),Z1081,Z1081⟩,⟨Z2231,Z7435,Z2231,Z2231⟩,Z3651⟩,⟨⟨(R u104 Z383 104),(R (R Z5546 u90 90) u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1302,Z6818,Z1302,Z1302⟩,⟨Z2454,(R (R Z7765 u98 98) u122 122),Z2454,Z2454⟩,(R Z4389 u90 90)⟩,⟨⟨(R u79 Z660 79),(R Z6020 u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1501 32),(R Z6979 u116 116),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R Z3094 u44 44),(R (R Z4923 u76 76) u90 90)⟩,⟨⟨(R u79 Z788 79),(R Z6218 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1929 38),(R Z7142 u116 116),(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3318,Z5169⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5390 u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R Z6600 u122 122),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2319,(R Z7611 u122 122),Z2319,Z2319⟩,Z3719⟩,⟨⟨(R u65 Z447 65),(R Z5583 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R Z6845 u98 98) u116 116),Z1376,Z1376⟩,Z2655,Z4765⟩,⟨⟨Z706,Z6072,Z706,Z706⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z7006 u116 116),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,Z3196,(R (R Z4951 u76 76) u86 86)⟩,⟨⟨Z939,Z6264,Z939,Z939⟩,⟨(R u104 Z2064 104),(R (R Z7192 u82 82) u98 98),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3420,(R Z5207 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5300,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z982 24),Z6406,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7242 u82 82),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3536⟩,⟨⟨(R u38 Z251 38),(R Z5416 u86 86),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z6723,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2360,(R Z7682 u116 116),Z2360,Z2360⟩,Z3800⟩,⟨⟨(R u15 Z517 15),Z5829,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1412 32),(R Z6902 u82 82),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R (R Z2855 u115 115) u117 117),(R Z4795 u86 86)⟩,⟨⟨(R u15 Z731 15),Z6136,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1774,Z7096,Z1774,Z1774⟩,(R u127 Z3251 127),(R Z5051 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5332 u86 86) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,Z6478,Z1039,Z1039⟩,⟨(R u108 Z2175 108),(R (R Z7282 u82 82) u122 122),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3615⟩,⟨⟨(R u79 Z328 79),(R Z5514 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1289,(R (R Z6754 u82 82) u98 98),Z1289,Z1289⟩,⟨(R Z2395 u102 102),(R Z7729 u122 122),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3864⟩,⟨⟨Z618,Z5968,Z618,Z618⟩,⟨Z1481,Z6938,Z1481,Z1481⟩,(R Z2990 u50 50),(R Z4865 u100 100)⟩,⟨⟨Z758,(R Z6184 u82 82),Z758,Z758⟩,⟨Z1871,Z7120,Z1871,Z1871⟩,(R u63 Z3269 63),(R Z5102 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5353 u86 86) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1088 24),(R (R Z6560 u98 98) u116 116),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 Z2274 108),(R Z7444 u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3660⟩,⟨⟨(R u104 Z394 104),(R (R Z5550 u90 90) u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1306,(R Z6828 u122 122),Z1306,Z1306⟩,⟨(R u104 Z2495 104),(R (R Z7795 u116 116) u122 122),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R Z4736 u76 76)⟩,⟨⟨Z688,Z6032,Z688,Z688⟩,⟨Z1510,Z6984,Z1510,Z1510⟩,(R u108 Z3107 108),(R Z4935 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6230 u82 82) u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z7162 u122 122),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,Z3325,(R Z5193 u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5397 u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z6658,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2338,(R Z7633 u98 98),Z2338,Z2338⟩,Z3733⟩,⟨⟨Z459,(R Z5611 u100 100),Z459,Z459⟩,⟨Z1387,Z6859,Z1387,Z1387⟩,Z2667,(R Z4770 u90 90)⟩,⟨⟨Z711,(R Z6092 u116 116),Z711,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7023,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z3201 u54 54),(R (R (R Z4969 u76 76) u90 90) u100 100)⟩,⟨⟨Z949,Z6280,Z949,Z949⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z7201 u82 82) u122 122),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,Z3436,Z5218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5313 u86 86) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z987 24),Z6414,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2143,(R (R Z7248 u82 82) u98 98),Z2143,Z2143⟩,Z3553⟩,⟨⟨Z268,(R (R Z5421 u90 90) u100 100),Z268,Z268⟩,⟨Z1235,Z6735,Z1235,Z1235⟩,⟨(R u38 Z2365 38),(R Z7691 u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3830⟩,⟨⟨(R u79 Z550 79),Z5850,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z6907 u82 82) u98 98),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u118 (R u104 Z2888 104) 118),(R Z4803 u100 100)⟩,⟨⟨(R u79 Z743 79),Z6148,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),(R Z7104 u116 116),(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,(R u127 Z3255 127),(R Z5073 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5336 u86 86) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6500,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2212 u44 44),(R Z7340 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3619⟩,⟨⟨(R u79 Z340 79),(R Z5519 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,(R (R Z6763 u82 82) u122 122),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7738 u98 98) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3875⟩,⟨⟨(R u79 Z645 79),(R Z5990 u98 98),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,Z6960,Z1492,Z1492⟩,(R u63 Z3025 63),Z4891⟩,⟨⟨(R u15 Z762 15),(R (R Z6194 u82 82) u98 98),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1891,(R Z7127 u122 122),Z1891,Z1891⟩,(R u63 (R u32 Z3273 32) 63),(R Z5113 u90 90)⟩⟩,⟨⟨⟨Z160,(R (R Z5374 u86 86) u100 100),Z160,Z160⟩,⟨Z1129,Z6572,Z1129,Z1129⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7568 u98 98),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3683⟩,⟨⟨(R u1 Z414 1),(R Z5568 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z6833,Z1343,Z1343⟩,⟨(R u49 Z2515 49),(R (R Z7841 u116 116) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R Z4748 u76 76)⟩,⟨⟨Z692,Z6042,Z692,Z692⟩,⟨(R u32 Z1514 32),(R Z6991 u122 122),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u63 Z3127 63),(R (R (R Z4942 u76 76) u86 86) u100 100)⟩,⟨⟨(R Z886 u50 50),Z6244,(R Z886 u50 50),(R Z886 u50 50)⟩,⟨(R Z2002 u40 40),(R Z7176 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3357,(R (R Z5198 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5401 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1188 24),(R Z6690 u116 116),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2343,(R Z7642 u122 122),Z2343,Z2343⟩,Z3759⟩,⟨⟨Z478,Z5647,Z478,Z478⟩,⟨Z1394,(R Z6878 u116 116),Z1394,Z1394⟩,(R Z2671 u50 50),Z4778⟩,⟨⟨Z715,(R Z6104 u82 82),Z715,Z715⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z7038 u82 82),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u118 Z3217 118),(R (R Z4976 u76 76) u90 90)⟩,⟨⟨(R (R Z966 u81 81) u115 115),(R Z6292 u122 122),(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z7218 u82 82),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z3455,(R (R Z5225 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5320 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z6436,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2153,(R (R (R Z7254 u82 82) u98 98) u116 116),Z2153,Z2153⟩,Z3561⟩,⟨⟨(R Z295 u102 102),Z5436,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1259,Z6742,Z1259,Z1259⟩,⟨Z2378,Z7701,Z2378,Z2378⟩,Z3847⟩,⟨⟨(R u79 Z557 79),Z5870,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6913 u82 82),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u49 Z2932 49),Z4811⟩,⟨⟨(R u79 Z747 79),(R Z6160 u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1817 u97 97) u115 115),Z7109,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u127 Z3259 127),(R (R Z5078 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5340 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1075 u81 81) u117 117),(R Z6532 u122 122),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨(R u108 Z2219 108),(R Z7422 u122 122),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3637⟩,⟨⟨(R u79 Z346 79),(R Z5528 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1298,(R Z6783 u98 98),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7755 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3885⟩,⟨⟨(R u79 Z656 79),Z6000,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,(R Z6972 u98 98),Z1496,Z1496⟩,(R u127 Z3063 127),(R (R Z4907 u76 76) u90 90)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z6202 u82 82),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7133 u98 98),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u127 Z3293 127),Z5135⟩⟩,⟨⟨⟨Z166,(R (R Z5378 u86 86) u100 100),Z166,Z166⟩,⟨Z1168,Z6588,Z1168,Z1168⟩,⟨Z2295,(R Z7587 u122 122),Z2295,Z2295⟩,Z3710⟩,⟨⟨(R u65 Z437 65),(R Z5575 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R Z6839 u98 98),Z1369,Z1369⟩,(R u49 Z2597 49),(R Z4754 u90 90)⟩,⟨⟨Z697,Z6060,Z697,Z697⟩,⟨Z1536,(R (R Z6998 u98 98) u116 116),Z1536,Z1536⟩,(R u127 Z3154 127),(R (R Z4947 u76 76) u86 86)⟩,⟨⟨Z917,Z6252,Z917,Z917⟩,⟨(R u104 Z2009 104),(R (R Z7185 u82 82) u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3397,(R Z5203 u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5406 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1192 24),(R (R Z6706 u116 116) u122 122),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2348,(R Z7648 u98 98),Z2348,Z2348⟩,Z3763⟩,⟨⟨Z503,(R Z5776 u100 100),Z503,Z503⟩,⟨(R u32 Z1400 32),Z6886,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u118 (R (R (R Z2803 u86 86) u102 102) u117 117) 118),Z4783⟩,⟨⟨Z719,Z6112,Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7043 u82 82) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3232 63),(R Z4988 u76 76)⟩,⟨⟨(R u24 Z971 24),(R Z6310 u98 98),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2104,(R (R Z7228 u82 82) u98 98),Z2104,Z2104⟩,Z3491,Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5295,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z977 24),(R Z6338 u116 116),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2131 u97 97),(R (R Z7238 u82 82) u98 98),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3517⟩,⟨⟨(R u65 Z239 65),(R Z5413 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z6720,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u38 Z2356 38),(R Z7659 u122 122),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3794⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5787 u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1407 32),(R Z6898 u116 116),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u127 Z2840 127),(R Z4791 u86 86)⟩,⟨⟨(R u15 Z726 15),(R Z6130 u98 98),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1771,(R (R Z7052 u82 82) u122 122),Z1771,Z1771⟩,(R u127 Z3248 127),(R Z5039 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5327 u86 86) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z6454 u98 98),Z1025,Z1025⟩,⟨(R u108 Z2163 108),(R Z7268 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3596⟩,⟨⟨(R u15 Z309 15),Z5506,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R Z6751 u82 82),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨Z2387,(R Z7720 u116 116),Z2387,Z2387⟩,Z3860⟩,⟨⟨(R Z589 u44 44),(R Z5962 u82 82),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1478,Z6935,Z1478,Z1478⟩,(R Z2986 u50 50),(R Z4824 u90 90)⟩,⟨⟨(R u79 Z754 79),(R Z6174 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z7117 u122 122),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R u63 Z3265 63),(R Z5085 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5349 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1082,(R Z6554 u98 98),Z1082,Z1082⟩,⟨Z2241,Z7436,Z2241,Z2241⟩,Z3654⟩,⟨⟨(R u104 Z386 104),(R (R Z5547 u90 90) u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1303,(R Z6819 u98 98),Z1303,Z1303⟩,⟨(R Z2477 u44 44),(R (R (R Z7767 u98 98) u116 116) u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R Z4733 u76 76)⟩,⟨⟨Z671,(R Z6026 u122 122),Z671,Z671⟩,⟨(R u32 Z1502 32),(R Z6981 u122 122),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R Z3095 u44 44),(R Z4924 u76 76)⟩,⟨⟨(R u79 Z793 79),(R Z6220 u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1931 38),(R Z7144 u122 122),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3320,Z5180⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5394 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1180 u88 88),Z6616,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2326,(R Z7622 u122 122),Z2326,Z2326⟩,Z3721⟩,⟨⟨(R u65 Z449 65),(R Z5584 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,(R (R Z6847 u98 98) u122 122),Z1377,Z1377⟩,Z2656,Z4767⟩,⟨⟨Z707,Z6080,Z707,Z707⟩,⟨(R (R Z1551 u86 86) u90 90),Z7010,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R Z3198 u54 54),(R (R Z4956 u76 76) u100 100)⟩,⟨⟨Z940,Z6270,Z940,Z940⟩,⟨(R u104 Z2065 104),(R Z7193 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z3432,(R Z5208 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5307,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z983 24),Z6408,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2136,(R Z7244 u82 82),Z2136,Z2136⟩,Z3545⟩,⟨⟨(R u38 Z262 38),(R Z5417 u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1201 24),(R Z6728 u116 116),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u38 Z2362 38),(R Z7684 u122 122),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3823⟩,⟨⟨(R u15 Z518 15),Z5835,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1413 32),(R Z6904 u82 82),(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2859,(R Z4796 u86 86)⟩,⟨⟨(R u15 Z735 15),Z6138,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1786,(R Z7097 u98 98),Z1786,Z1786⟩,(R u127 Z3252 127),(R Z5054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5333 u86 86) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R Z6482 u116 116),Z1046,Z1046⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z7289 u82 82) u122 122),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3616⟩,⟨⟨(R u79 Z331 79),(R Z5515 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1290,(R Z6755 u82 82),Z1290,Z1290⟩,⟨(R Z2396 u102 102),(R (R Z7731 u116 116) u122 122),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3866⟩,⟨⟨(R u15 Z621 15),Z5978,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,Z6942,Z1482,Z1482⟩,(R Z2991 u50 50),(R Z4867 u100 100)⟩,⟨⟨(R u15 Z759 15),(R Z6186 u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1873 38),Z7122,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u63 Z3270 63),(R Z5103 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5356 u86 86),Z141,Z141⟩,⟨(R u24 Z1090 24),(R (R Z6566 u98 98) u122 122),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 Z2280 108),(R (R Z7450 u98 98) u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3661⟩,⟨⟨(R u104 Z397 104),(R Z5563 u90 90),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1307,(R Z6829 u98 98),Z1307,Z1307⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z7812 u116 116),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨Z689,(R Z6034 u82 82),Z689,Z689⟩,⟨(R u32 Z1511 32),Z6986,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u108 Z3116 108),(R (R Z4937 u76 76) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6232 u82 82) u122 122),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),(R Z7167 u116 116),(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,Z3327,(R (R Z5194 u86 86) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5398 u86 86),Z194,Z194⟩,⟨(R u24 Z1185 24),Z6660,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2340,Z7634,Z2340,Z2340⟩,Z3735⟩,⟨⟨Z471,(R Z5614 u100 100),Z471,Z471⟩,⟨Z1390,(R Z6860 u116 116),Z1390,Z1390⟩,(R Z2668 u50 50),Z4771⟩,⟨⟨Z712,(R Z6098 u122 122),Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7026 u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z3203 u54 54),(R (R Z4972 u76 76) u90 90)⟩,⟨⟨Z951,(R Z6282 u116 116),Z951,Z951⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z7215 u82 82),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,Z3437,Z5219⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z5314 u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z988 24),Z6416,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2144,(R (R Z7249 u82 82) u98 98),Z2144,Z2144⟩,Z3557⟩,⟨⟨Z275,(R Z5424 u90 90),Z275,Z275⟩,⟨Z1236,Z6737,Z1236,Z1236⟩,⟨(R u38 Z2366 38),(R Z7693 u98 98),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3831⟩,⟨⟨(R u79 Z551 79),Z5854,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6908 u82 82),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u118 (R u104 Z2899 104) 118),Z4806⟩,⟨⟨(R u79 Z744 79),Z6154,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7106 u122 122),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u127 Z3256 127),(R (R Z5074 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5337 u86 86) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),Z6520,(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,⟨(R Z2214 u44 44),(R Z7343 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3620⟩,⟨⟨(R u79 Z341 79),(R Z5520 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,Z6767,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7740 u98 98) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3878⟩,⟨⟨(R u79 Z646 79),(R Z5992 u98 98),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,Z6967,Z1493,Z1493⟩,(R u63 Z3037 63),Z4901⟩,⟨⟨(R u15 Z763 15),(R (R Z6196 u82 82) u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,(R Z7128 u98 98),Z1897,Z1897⟩,(R u63 (R u32 Z3274 32) 63),(R Z5114 u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z5375 u86 86) u100 100),Z161,Z161⟩,⟨(R u24 Z1130 24),Z6578,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7577 u122 122),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3684⟩,⟨⟨(R u1 Z415 1),(R Z5569 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z6835,Z1355,Z1355⟩,⟨(R u49 Z2516 49),(R (R Z7850 u116 116) u122 122),(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R Z4749 u76 76)⟩,⟨⟨Z694,Z6050,Z694,Z694⟩,⟨(R u32 Z1515 32),(R Z6992 u98 98),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u63 Z3138 63),(R (R Z4944 u76 76) u86 86)⟩,⟨⟨(R Z887 u50 50),Z6246,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u104 Z2004 104),(R Z7177 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3359,(R Z5200 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5402 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1189 24),(R Z6692 u116 116),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2344,(R Z7643 u98 98),Z2344,Z2344⟩,Z3760⟩,⟨⟨Z484,Z5650,Z484,Z484⟩,⟨(R u32 Z1395 32),(R Z6880 u122 122),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R Z2673 u50 50),Z4780⟩,⟨⟨Z716,Z6106,Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7040 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u118 Z3218 118),(R (R Z4977 u76 76) u90 90)⟩,⟨⟨(R (R Z967 u81 81) u115 115),Z6298,(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z7224 u82 82) u116 116),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,Z3467,(R Z5228 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5323 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z6438 u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2154,(R (R (R Z7256 u82 82) u98 98) u122 122),Z2154,Z2154⟩,Z3572⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5440,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1260,(R Z6745 u116 116),Z1260,Z1260⟩,⟨Z2380,(R Z7702 u116 116),Z2380,Z2380⟩,Z3848⟩,⟨⟨(R Z562 u76 76),(R Z5951 u122 122),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,(R (R Z6914 u82 82) u116 116),Z1447,Z1447⟩,Z2977,(R Z4813 u90 90)⟩,⟨⟨(R u79 Z748 79),(R Z6166 u122 122),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,Z7110,Z1821,Z1821⟩,(R u127 Z3260 127),(R Z5080 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5342 u86 86) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1077 24),(R Z6534 u98 98),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 Z2223 108),Z7423,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3639⟩,⟨⟨Z353,(R Z5531 u90 90),Z353,Z353⟩,⟨Z1299,Z6784,Z1299,Z1299⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7756 u98 98) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R Z4189 u86 86)⟩,⟨⟨(R u79 Z657 79),Z6008,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,Z6973,Z1497,Z1497⟩,(R (R Z3068 u115 115) u121 121),(R Z4918 u76 76)⟩,⟨⟨(R u15 Z767 15),(R Z6204 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R Z7134 u98 98) u116 116),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,(R u127 Z3295 127),(R Z5153 u100 100)⟩⟩,⟨⟨⟨Z167,(R (R Z5379 u86 86) u100 100),Z167,Z167⟩,⟨Z1174,(R Z6590 u116 116),Z1174,Z1174⟩,⟨Z2300,(R Z7588 u98 98),Z2300,Z2300⟩,Z3713⟩,⟨⟨(R u65 Z440 65),(R Z5577 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z6840 u98 98),Z1370,Z1370⟩,(R u49 Z2598 49),(R Z4758 u100 100)⟩,⟨⟨Z702,(R Z6062 u98 98),Z702,Z702⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z7000 u98 98) u122 122),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,(R u127 Z3166 127),(R (R Z4948 u76 76) u86 86)⟩,⟨⟨Z922,(R Z6254 u98 98),Z922,Z922⟩,⟨(R u104 Z2010 104),(R Z7189 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3412,(R Z5204 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5407 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R Z6708 u116 116) u122 122),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u38 Z2350 38),(R (R Z7649 u98 98) u116 116),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3764⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5780 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1401 32),Z6889,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2806,(R Z4784 u86 86)⟩,⟨⟨Z720,Z6118,Z720,Z720⟩,⟨(R u38 Z1723 38),(R Z7044 u82 82),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u63 Z3233 63),(R Z4989 u76 76)⟩,⟨⟨Z973,(R Z6312 u98 98),Z973,Z973⟩,⟨Z2107,(R Z7229 u82 82),Z2107,Z2107⟩,Z3493,(R Z5270 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22673 ok22673)
